#!/usr/bin/env python3
"""Exact multi-output search for the EPFL `ctrl` circuit (7 inputs, 26 outputs).

Idea: outputs with <= 6 support variables each cost exactly one LUT-6 (they are
distinct functions, so no sharing). Outputs with 7 support variables need helper
LUTs. This script asks a SAT solver: can the 7-variable outputs be built with H
extra helper LUTs, where every new LUT may read the primary inputs, the existing
small-output LUTs, and earlier new LUTs? Total LUTs = (#small outputs) + 3 + H.

Usage: python ctrl_sat.py ref.blif H out.blif
"""
import sys, time
from pysat.solvers import Solver


def parse_blif(path):
    lines = open(path).read().replace("\\\n", " ").splitlines()
    ins = outs = None
    nodes = []
    cur = None
    for l in lines:
        t = l.split()
        if not t:
            continue
        if t[0] == ".inputs":
            ins = t[1:]
        elif t[0] == ".outputs":
            outs = t[1:]
        elif t[0] == ".names":
            cur = (t[1:-1], t[-1], [])
            nodes.append(cur)
        elif cur and not t[0].startswith("."):
            cur[2].append(t)
    return ins, outs, nodes


def truth_tables(ins, outs, nodes):
    n = len(ins)
    N = 1 << n
    mask = (1 << N) - 1
    val = {}
    for i, x in enumerate(ins):
        val[x] = sum(1 << m for m in range(N) if (m >> i) & 1)
    for fi, o, rows in nodes:
        res = 0
        polarity = "1"
        for r in rows:
            cube, out = ("", r[0]) if len(r) == 1 else r
            polarity = out
            t = mask
            for c, x in zip(cube, fi):
                if c == "1":
                    t &= val[x]
                elif c == "0":
                    t &= ~val[x] & mask
            res |= t
        if polarity == "0":  # BLIF off-set cover: function is the complement
            res = mask & ~res
        val[o] = res
    return {o: val[o] for o in outs}, N


def support(tt, n):
    N = 1 << n
    s = []
    for i in range(n):
        for m in range(N):
            if not (m >> i) & 1 and ((tt >> m) & 1) != ((tt >> (m | (1 << i))) & 1):
                s.append(i)
                break
    return s


def main():
    ref, H, outblif = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    ins, outs, nodes = parse_blif(ref)
    n = len(ins)
    tts, N = truth_tables(ins, outs, nodes)
    mask = (1 << N) - 1
    consts, small, hard = {}, [], []
    for o in outs:
        sp = support(tts[o], n)
        if tts[o] in (0, mask):
            consts[o] = tts[o]
        elif len(sp) <= 6:
            small.append(o)
        else:
            hard.append(o)
    print(f"inputs={n} const={len(consts)} small={len(small)} hard={len(hard)} H={H}", flush=True)
    # constant signals: inputs + small outputs
    sig_names = list(ins) + small
    sig_vals = [sum(1 << m for m in range(N) if (m >> i) & 1) for i in range(n)] + [tts[o] for o in small]
    NS = len(sig_names)
    Nn = H + len(hard)
    cnt = [0]

    def new():
        cnt[0] += 1
        return cnt[0]

    clauses = []
    v = [[new() for _ in range(N)] for _ in range(Nn)]
    t = [[new() for _ in range(64)] for _ in range(Nn)]
    s = []  # s[p][k][c]
    for p in range(Nn):
        C = NS + p
        sp_ = []
        for k in range(6):
            row = [new() for _ in range(C)]
            clauses.append(row[:])
            for i in range(C):
                for j in range(i + 1, C):
                    clauses.append([-row[i], -row[j]])
            sp_.append(row)
        s.append(sp_)
        # nondecreasing candidate index across slots
        for k in range(5):
            for c in range(C):
                for c2 in range(c):
                    clauses.append([-s[p][k][c], -s[p][k + 1][c2]])
        a = [[new() for _ in range(N)] for _ in range(6)]
        for k in range(6):
            for m in range(N):
                for c in range(C):
                    sl = s[p][k][c]
                    if c < NS:
                        if (sig_vals[c] >> m) & 1:
                            clauses.append([-sl, a[k][m]])
                        else:
                            clauses.append([-sl, -a[k][m]])
                    else:
                        q = c - NS
                        clauses.append([-sl, -v[q][m], a[k][m]])
                        clauses.append([-sl, v[q][m], -a[k][m]])
        for m in range(N):
            for c in range(64):
                base = [(a[k][m] if ((c >> k) & 1) == 0 else -a[k][m]) for k in range(6)]
                clauses.append(base + [-v[p][m], t[p][c]])
                clauses.append(base + [v[p][m], -t[p][c]])
    # bind hard outputs to nodes
    b = [[new() for _ in range(Nn)] for _ in hard]
    for r, o in enumerate(hard):
        clauses.append(b[r][:])
        for p in range(Nn):
            for p2 in range(p + 1, Nn):
                clauses.append([-b[r][p], -b[r][p2]])
            for m in range(N):
                lit = v[p][m] if (tts[o] >> m) & 1 else -v[p][m]
                clauses.append([-b[r][p], lit])
    for p in range(Nn):
        for r in range(len(hard)):
            for r2 in range(r + 1, len(hard)):
                clauses.append([-b[r][p], -b[r2][p]])
    print(f"vars={cnt[0]} clauses={len(clauses)}", flush=True)
    t0 = time.time()
    sol = Solver(name="cadical153", bootstrap_with=clauses)
    ok = sol.solve()
    print(f"H={H} SAT={ok} time={time.time()-t0:.1f}s", flush=True)
    if not ok:
        return
    model = set(l for l in sol.get_model() if l > 0)
    node_name = []
    bound = {}
    for r, o in enumerate(hard):
        for p in range(Nn):
            if b[r][p] in model:
                bound[p] = o
    for p in range(Nn):
        node_name.append(bound.get(p, f"helper{p}"))
    lines = [".model ctrl_sat", ".inputs " + " ".join(ins), ".outputs " + " ".join(outs)]
    for o in outs:
        if o in consts:
            lines.append(f".names {o}")
            if consts[o]:
                lines.append("1")
    for o in small:
        sp = support(tts[o], n)
        lines.append(".names " + " ".join(ins[i] for i in sp) + f" {o}")
        for mm in range(1 << len(sp)):
            full = sum(((mm >> j) & 1) << sp[j] for j in range(len(sp)))
            if (tts[o] >> full) & 1:
                lines.append("".join(str((mm >> j) & 1) for j in range(len(sp))) + " 1")
    for p in range(Nn):
        C = NS + p
        fan = []
        for k in range(6):
            c = [c for c in range(C) if s[p][k][c] in model][0]
            fan.append(sig_names[c] if c < NS else node_name[c - NS])
        uniq = list(dict.fromkeys(fan))
        lines.append(".names " + " ".join(uniq) + f" {node_name[p]}")
        for mm in range(1 << len(uniq)):
            asg = {u: (mm >> j) & 1 for j, u in enumerate(uniq)}
            idx = sum(asg[fan[k]] << k for k in range(6))
            if t[p][idx] in model:
                lines.append("".join(str(asg[u]) for u in uniq) + " 1")
    lines.append(".end")
    open(outblif, "w").write("\n".join(lines) + "\n")
    print(f"wrote {outblif}; LUTs = {len(small)} + {len(hard)} + {H} = {len(small)+len(hard)+H}", flush=True)


if __name__ == "__main__":
    main()
