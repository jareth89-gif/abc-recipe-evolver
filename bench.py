#!/usr/bin/env python3
"""Reproducible benchmark: evolution engine vs stock `resyn2` loop vs stock `&deepsyn`, same wall-clock
budget and same number of CPU workers per circuit, all scored on 6-LUT count and proved with ABC `cec`.

  resyn2   : the resyn2 script repeated until the budget ends or the AIG stops shrinking (deterministic, so extra
             workers cannot help), then REFERENCE_MAP.
  deepsyn  : `workers` independent `&deepsyn -T <budget> -S <seed>` runs, best of them, then REFERENCE_MAP.
  evolve   : abc_evolve.evolve() with `workers` workers.

Verification of every reported result (outside the budget, for all three methods):
  `cec -n` against the official AIG, then the BLIF is rewritten with the original I/O names and `cec` (by name) is run again.
"""
import argparse, json, os, re, shutil, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor
import abc_evolve as ae

CIRCUITS = ["adder", "bar", "div", "hyp", "log2", "max", "multiplier", "sin", "sqrt", "square",
            "arbiter", "cavlc", "ctrl", "dec", "i2c", "int2float", "mem_ctrl", "priority", "router", "voter"]


def aig_ands(abc, aig):
    m = re.search(r"and =\s*(\d+)", ae.abc_run(abc, "read %s; print_stats" % aig, 60))
    return int(m.group(1)) if m else None


def map_and_count(abc, aig, blif, timeout):
    txt = ae.abc_run(abc, "read %s; strash; %s; write_blif %s; print_stats" % (aig, ae.REFERENCE_MAP, blif), timeout)
    m = re.search(r"nd =\s*(\d+).*?lev =\s*(\d+)", txt)
    if not m or not os.path.exists(blif):
        return None
    luts, unary = ae.count_luts(blif)
    return dict(luts=luts, unary=unary, lev=int(m.group(2)), path=blif)


def run_resyn2(abc, orig, work, seconds):
    os.makedirs(work, exist_ok=True); t0 = time.time(); cur = orig; prev = aig_ands(abc, orig) or 10 ** 9; i = 0
    while time.time() - t0 < seconds - 5:
        nxt = "%s/r2_%d.aig" % (work, i)
        ae.abc_run(abc, "read %s; strash; %s; write_aiger %s" % (cur, ae.RESYN2, nxt), seconds - (time.time() - t0) - 3)
        if not os.path.exists(nxt):
            break
        a = aig_ands(abc, nxt)
        if a is None or a >= prev:
            break
        prev, cur, i = a, nxt, i + 1
    r = map_and_count(abc, cur, work + "/resyn2.blif", max(10, seconds))
    return r, dict(passes=i, wall_s=round(time.time() - t0, 1))


def _ds(args):
    abc, orig, work, seed, T, timeout = args
    out = "%s/ds_%d.blif" % (work, seed)
    txt = ae.abc_run(abc, "read %s; &get; &deepsyn -T %d -S %d; &put; strash; %s; write_blif %s; print_stats" % (
        orig, T, seed, ae.REFERENCE_MAP, out), timeout)
    m = re.search(r"nd =\s*(\d+).*?lev =\s*(\d+)", txt)
    if not m or not os.path.exists(out):
        return None
    luts, unary = ae.count_luts(out)
    return dict(luts=luts, unary=unary, lev=int(m.group(2)), path=out, seed=seed)


def run_deepsyn(abc, orig, work, seconds, workers):
    os.makedirs(work, exist_ok=True); t0 = time.time(); T = max(5, seconds - 15)
    with ProcessPoolExecutor(workers) as ex:
        res = [x for x in ex.map(_ds, [(abc, orig, work, 101 + k, T, seconds + 20) for k in range(workers)]) if x]
    if not res:
        return None, dict(wall_s=round(time.time() - t0, 1))
    res.sort(key=lambda x: (x["luts"], x["lev"]))
    best = res[0]; shutil.copy(best["path"], work + "/deepsyn.blif"); best["path"] = work + "/deepsyn.blif"
    return best, dict(runs=len(res), wall_s=round(time.time() - t0, 1), all_luts=sorted(x["luts"] for x in res))


def verify(abc, orig, res, work, name):
    if not res:
        return dict(status="no result")
    n = ae.cec_n(abc, orig, res["path"], 300)
    out = "%s/%s_final.blif" % (work, name)
    try:
        ae.restore_names(abc, orig, res["path"], out, work)
    except Exception as e:
        return dict(status="rename-failed", cec_n=n, err=str(e))
    by_name = "Networks are equivalent" in ae.abc_run(abc, "cec %s %s" % (orig, out), 300)
    res["path"] = out
    return dict(status="ok", cec_n=n, cec_by_name="EQUIV" if by_name else "NOT-PROVED")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--abc", default=os.environ.get("ABC_BIN", "abc"))
    ap.add_argument("--circuits", nargs="+", default=CIRCUITS)
    ap.add_argument("--aigs", required=True, help="directory with <name>.aig (see fetch_circuits.py)")
    ap.add_argument("--results", required=True)
    ap.add_argument("--budget", type=int, default=150)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--methods", nargs="+", default=["resyn2", "deepsyn", "evolve"])
    a = ap.parse_args()
    pub = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "published_2026_size.json")))["circuits"]
    os.makedirs(a.results + "/blif", exist_ok=True)
    for c in a.circuits:
        orig = os.path.join(a.aigs, c + ".aig")
        for method in a.methods:
            work = "%s/work/%s_%s" % (a.results, c, method); shutil.rmtree(work, ignore_errors=True); os.makedirs(work)
            t0 = time.time()
            if method == "resyn2":
                res, info = run_resyn2(a.abc, orig, work, a.budget)
            elif method == "deepsyn":
                res, info = run_deepsyn(a.abc, orig, work, a.budget, a.workers)
            else:
                res, info, hist = ae.evolve(a.abc, orig, work, a.seed, a.workers, a.budget, log=lambda s: None)
                info = dict(info, history=hist)
            v = verify(a.abc, orig, res, work, method)
            row = dict(circuit=c, method=method, budget_s=a.budget, workers=(1 if method == "resyn2" else a.workers),
                       luts=res["luts"] if res else None, unary=res["unary"] if res else None,
                       levels=res["lev"] if res else None, verification=v, info=info,
                       published_2026=pub.get(c, {}).get("luts"))
            if res and v.get("status") == "ok" and v.get("cec_n") == "EQUIV":
                shutil.copy(res["path"], "%s/blif/%s_%s.blif" % (a.results, c, method))
            open("%s/%s_%s.json" % (a.results, c, method), "w").write(json.dumps(row, indent=1))
            print("%-10s %-8s luts=%-6s cec_n=%-8s published=%s  (%.0fs)" % (
                c, method, row["luts"], v.get("cec_n"), row["published_2026"], time.time() - t0), flush=True)
            shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    main()
