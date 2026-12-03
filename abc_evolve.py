#!/usr/bin/env python3
"""abc_evolve: evolutionary search over Berkeley-ABC recipes that minimises the 6-LUT count of a
combinational circuit.  Every circuit that is *reported* as a result has been proved equivalent to the
input with ABC's `cec` (match by position, `cec -n`), and the final BLIF is re-checked by name after the
original input/output names are restored.

Metric ("LUTs"): number of `.names` nodes with at least one fan-in in the written BLIF
(constants are not counted).  `unary` = how many of those have exactly one fan-in (buffers/inverters).

Search procedure
  * An individual is a short list of ABC command blocks ("genes") plus a final mapping script.
  * A candidate is always computed from the ORIGINAL input, so an unverified candidate can never
    contaminate later candidates.
  * Candidates are scored by LUT count.  Only a candidate that would become the new best is proved
    with `cec -n`; if the proof fails (or times out) the candidate is discarded.
  * Everything (synthesis, mapping, proofs of improving candidates) runs inside one wall-clock budget.
"""
import argparse, json, os, random, re, shutil, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor

GENE_KINDS = ["sat", "dc2", "rw", "rs", "bal", "resub", "ds", "dch", "ifmap", "mfs2", "pack", "sopb", "lutrt", "cleanup"]
FINAL_MAPS = [
    "if -a -K 6 -C 24 -F 4; mfs2 -W 14 -M 4000; lutpack -N 4 -Q 3 -S 2",
    "if -a -K 6; mfs2; lutpack",
    "if -a -K 6 -C 16 -F 3; lutpack -S 1; mfs2 -a; lutpack -S 1",
    "&get; &st; &if -a -K 6 -C 16 -F 3; &satlut -N 96 -C 2000; &put; lutpack -N 4 -Q 3 -S 2",
    "&get; &st; &if -a -K 6 -C 24 -F 4; &satlut -N 64 -C 1000; &put; mfs2 -W 14 -M 4000; lutpack -N 4 -Q 3 -S 2",
]
# the mapping used for all stock baselines (also one of the engine's final maps)
REFERENCE_MAP = "if -a -K 6 -C 16 -F 3; lutpack -S 1; mfs2 -a; lutpack -S 1"
RESYN2 = "balance; rewrite; refactor; balance; rewrite; rewrite -z; balance; refactor -z; rewrite -z; balance"


def gene(r, kind=None):
    kind = kind or r.choice(GENE_KINDS)
    if kind == "ds":
        return ("ds", r.choice([2, 4, 8, 15]), r.randrange(1 << 20))
    if kind == "resub":
        return ("resub", r.choice([8, 10, 12, 14, 16]), r.choice([1, 2, 3]))
    if kind == "ifmap":
        return ("ifmap", r.choice([6, 6, 6, 5]), r.choice([8, 12, 16, 24]), r.choice([2, 3, 4]))
    if kind == "mfs2":
        return ("mfs2", r.choice([6, 8, 10, 12, 14]), r.choice([1000, 2500, 4000]))
    if kind == "pack":
        return ("pack", r.choice([2, 4, 6]), r.choice([2, 3, 4]), r.choice([1, 2, 3]))
    if kind == "lutrt":
        return ("lutrt", r.choice([12, 16, 24]), r.choice([2, 3]), r.choice([10, 12, 14]), r.choice([2500, 4000]))
    return (kind,)


def render(g):
    k = g[0]
    if k == "dc2": return "dc2"
    if k == "rw": return "rewrite -z; refactor -z"
    if k == "rs": return "resub -K 10 -N 2; rewrite -z"
    if k == "bal": return "balance"
    if k == "resub": return "resub -K %d -N %d" % (g[1], g[2])
    if k == "ds": return "&get; &deepsyn -T %d -S %d; &put" % (g[1], g[2])
    if k == "dch": return "dch -f"
    if k == "ifmap": return "if -a -K %d -C %d -F %d; strash" % (g[1], g[2], g[3])
    if k == "mfs2": return "if -a -K 6; mfs2 -W %d -M %d; strash" % (g[1], g[2])
    if k == "pack": return "if -a -K 6; lutpack -N %d -Q 3 -S %d; strash" % (g[1], g[3])
    if k == "sopb": return "if -g; strash"
    if k == "lutrt": return "if -a -K 6 -C %d -F %d; mfs2 -W %d -M %d; lutpack -N 4 -Q 3 -S 2; strash" % (g[1], g[2], g[3], g[4])
    if k == "sat": return "&get; &st; &if -a -K 6 -C 16 -F 3; &satlut -N 64 -C 1000; &put; strash"
    if k == "cleanup": return "sweep; fraig"
    return "balance"


def count_luts(blif):
    luts = unary = 0
    with open(blif) as f:
        for ln in f:
            if ln.startswith(".names"):
                fanin = len(ln.split()) - 2
                if fanin >= 1:
                    luts += 1
                    unary += fanin == 1
    return luts, unary


def abc_run(abc, cmd, timeout):
    try:
        return subprocess.run([abc, "-c", cmd.replace("\\", "/")], capture_output=True, text=True, timeout=max(1.0, timeout)).stdout
    except subprocess.TimeoutExpired:
        return ""


def cec_n(abc, orig, blif, timeout):
    """Return 'EQUIV', 'NOTEQUIV' or 'UNKNOWN' (timeout / solver gave up / error)."""
    out = abc_run(abc, "cec -n %s %s" % (orig, blif), timeout)
    if "Networks are equivalent" in out:
        return "EQUIV"
    if "Networks are NOT EQUIVALENT" in out:
        return "NOTEQUIV"
    return "UNKNOWN"


def run_candidate(args):
    abc, orig, work, jid, genome, final_map, deadline = args
    out = "%s/jobs/j%d.blif" % (work, jid)
    cmd = "read %s; strash; %s; strash; %s; write_blif %s; print_stats" % (
        orig, "; ".join(render(g) for g in genome), final_map, out)
    t0 = time.time()
    txt = abc_run(abc, cmd, deadline - t0)
    m = re.search(r"nd =\s*(\d+).*?lev =\s*(\d+)", txt)
    if not m or not os.path.exists(out):
        return dict(jid=jid, ok=False, genome=genome, final_map=final_map, why="fail", dt=time.time() - t0)
    luts, unary = count_luts(out)
    return dict(jid=jid, ok=True, luts=luts, unary=unary, lev=int(m.group(2)), genome=genome,
                final_map=final_map, path=out, dt=time.time() - t0, done=time.time())


def mutate(r, g):
    g = list(g)
    for _ in range(r.choice([1, 1, 2])):
        op = r.choice(["replace", "insert", "delete", "tweak"])
        if op == "replace" and g: g[r.randrange(len(g))] = gene(r)
        elif op == "insert" and len(g) < 7: g.insert(r.randrange(len(g) + 1), gene(r))
        elif op == "delete" and len(g) > 1: g.pop(r.randrange(len(g)))
        elif g:
            i = r.randrange(len(g)); g[i] = gene(r, g[i][0])
    return g


def io_names(abc, aig, tmp):
    abc_run(abc, "read %s; write_blif %s" % (aig, tmp), 60)
    txt = open(tmp).read().replace("\\\n", " ")
    ins = re.search(r"^\.inputs (.*)$", txt, re.M).group(1).split()
    outs = re.search(r"^\.outputs (.*)$", txt, re.M).group(1).split()
    return ins, outs


def restore_names(abc, orig, blif, out_blif, tmpdir):
    """Rewrite BLIF so its primary inputs/outputs carry the names of the original circuit (positional map)."""
    oi, oo = io_names(abc, orig, os.path.join(tmpdir, "names_orig.blif"))
    txt = open(blif).read().replace("\\\n", " ")
    bi = re.search(r"^\.inputs (.*)$", txt, re.M).group(1).split()
    bo = re.search(r"^\.outputs (.*)$", txt, re.M).group(1).split()
    if len(bi) != len(oi) or len(bo) != len(oo):
        raise RuntimeError("I/O count mismatch")
    mp = dict(zip(bi, oi)); mp.update(dict(zip(bo, oo)))
    taken = set(oi) | set(oo)
    internal = set()
    for ln in txt.split("\n"):
        if ln.startswith(".names"):
            internal.update(ln.split()[1:])
    internal -= set(mp)
    for n in internal:  # never let an internal node collide with an original I/O name
        if n in taken:
            mp[n] = "int_" + n
    lines = []
    for ln in txt.split("\n"):
        if ln.startswith((".inputs", ".outputs", ".names")):
            t = ln.split()
            ln = " ".join([t[0]] + [mp.get(x, x) for x in t[1:]])
        lines.append(ln)
    open(out_blif, "w", newline="\n").write("\n".join(lines))


def evolve(abc, orig, work, seed, workers, seconds, log=print):
    os.makedirs(work + "/jobs", exist_ok=True)
    r = random.Random(seed)
    t_start = time.time(); deadline = t_start + seconds
    seeds = [[("dc2",), ("lutrt", 24, 3, 14, 4000)], [("ds", 8, 1), ("lutrt", 16, 2, 12, 2500)],
             [("rw",), ("dc2",), ("resub", 12, 2), ("dc2",)], [("ds", 15, 2)], [("dch",), ("pack", 4, 3, 2)]]
    pool = []  # (luts, lev, genome, final_map): scored candidates, verified or not
    best = None; n = 0; jid = seed * 1000000; stats = dict(candidates=0, improving=0, proved=0, rejected=0, unknown=0)
    ex = ProcessPoolExecutor(workers); futs = set()

    def submit():
        nonlocal jid
        if pool and r.random() < 0.8:
            pool.sort(key=lambda p: (p[0], p[1])); par = r.choice(pool[:max(3, len(pool) // 4)])
            g = mutate(r, par[2]); fm = par[3] if r.random() < 0.7 else r.choice(FINAL_MAPS)
        else:
            g = mutate(r, r.choice(seeds)); fm = r.choice(FINAL_MAPS)
        jid += 1
        futs.add(ex.submit(run_candidate, (abc, orig, work, jid, g, fm, deadline)))

    for _ in range(workers * 2):
        submit()
    history = []
    while futs and time.time() < deadline:
        for f in list(futs):
            if not f.done():
                continue
            futs.discard(f); res = f.result()
            if res.get("ok") and res["done"] <= deadline:
                stats["candidates"] += 1
                pool.append((res["luts"], res["lev"], res["genome"], res["final_map"])); pool.sort(key=lambda p: (p[0], p[1])); del pool[60:]
                if best is None or (res["luts"], res["lev"]) < (best["luts"], best["lev"]):
                    stats["improving"] += 1
                    verdict = cec_n(abc, orig, res["path"], max(5.0, min(120.0, deadline + 60 - time.time())))
                    if verdict == "EQUIV":
                        stats["proved"] += 1
                        dst = work + "/best_raw.blif"; shutil.copy(res["path"], dst)
                        best = dict(luts=res["luts"], unary=res["unary"], lev=res["lev"], path=dst,
                                    genome=["; ".join([render(x) for x in res["genome"]])], final_map=res["final_map"],
                                    found_at=round(time.time() - t_start, 1), candidates_at=stats["candidates"])
                        history.append((best["found_at"], best["luts"]))
                        log("[%6.1fs] new best %d LUT6 lev=%d (cec -n: equivalent) after %d candidates" % (
                            best["found_at"], best["luts"], best["lev"], stats["candidates"]))
                    elif verdict == "NOTEQUIV":
                        stats["rejected"] += 1
                        open(work + "/rejected.log", "a").write("NOTEQUIV | %s | %s\n" % ("; ".join(render(x) for x in res["genome"]), res["final_map"]))
                    else:
                        stats["unknown"] += 1
            try:
                if res.get("path"): os.remove(res["path"])
            except OSError:
                pass
            if time.time() < deadline:
                submit()
        time.sleep(0.05)
    ex.shutdown(wait=False, cancel_futures=True)
    stats["wall_s"] = round(time.time() - t_start, 1)
    return best, stats, history


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--abc", default=os.environ.get("ABC_BIN", "abc"))
    ap.add_argument("--input", required=True, help="AIGER file of the circuit")
    ap.add_argument("--work", required=True)
    ap.add_argument("--out", required=True, help="where to write the best BLIF (original I/O names)")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--workers", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--seconds", type=int, default=120)
    a = ap.parse_args()
    best, stats, hist = evolve(a.abc, a.input, a.work, a.seed, a.workers, a.seconds)
    if not best:
        print(json.dumps(dict(status="no verified candidate within budget", stats=stats))); return 1
    restore_names(a.abc, a.input, best["path"], a.out, a.work)
    final = cec_n(a.abc, a.input, a.out, 300)
    name_check = "EQUIV" if "Networks are equivalent" in abc_run(a.abc, "cec %s %s" % (a.input, a.out), 300) else "NOT-PROVED"
    print(json.dumps(dict(status="ok", luts=best["luts"], unary=best["unary"], levels=best["lev"], cec_n=final,
                          cec_by_name=name_check, stats=stats, history=hist)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
