#!/usr/bin/env python3
"""Hand-built 6-LUT netlist for the EPFL `dec` benchmark (8 inputs, 256 outputs): 263 LUTs, 2 levels.

usage: python dec_lut6.py dec.aig out.blif

Method.  Every output of `dec` is one minterm of the 8 inputs (all 256 minterms occur once).  So each output
needs its own LUT.  An output LUT sees at most 6 signals, so it needs help for the inputs it cannot read.
Split the inputs into 4 "raw" bits (x0..x3) and 4 "hidden" bits (x4..x7; 16 patterns).  Build 7 shared LUTs
g0..g6, each a function of the hidden bits.  Give every hidden pattern its own pair {i,j} of shared LUTs
(16 distinct pairs out of the 21 possible) and define g_i(h)=1 iff pattern h's pair contains i.  Then
g_i AND g_j is true for exactly one hidden pattern, so output LUT = (4 raw bits match) AND g_i AND g_j,
a 6-input LUT.  Total = 256 + 7 = 263 LUTs.   (The published 2026 table lists 264; an open pull request on
lsils/benchmarks lists 258 with a machine-checked proof that 257 is impossible, so this is NOT a record.)
"""
import itertools, re, sys


def read_aig(path):
    b = open(path, "rb").read()
    nl = b.index(b"\n")
    M, I, L, O, A = map(int, b[:nl].split()[1:6])
    pos = nl + 1
    outs = []
    for _ in range(O):
        e = b.index(b"\n", pos); outs.append(int(b[pos:e])); pos = e + 1

    def rd(p):
        x = s = 0
        while True:
            c = b[p]; p += 1; x |= (c & 0x7F) << s; s += 7
            if not c & 0x80:
                return x, p
    ands = []
    for k in range(A):
        lhs = 2 * (I + L + k + 1); a, pos = rd(pos); c, pos = rd(pos); r0 = lhs - a; ands.append((lhs, r0, r0 - c))
    inn, onn = {}, {}
    for s in b[pos:].split(b"\n"):
        m = re.match(rb"([io])(\d+) (.+)", s)
        if m:
            (inn if m.group(1) == b"i" else onn)[int(m.group(2))] = m.group(3).decode()
    return I, outs, ands, [inn[i] for i in range(I)], [onn[i] for i in range(O)]


def eval_aig(I, outs, ands, m):
    val = {0: 0}
    for i in range(I):
        val[2 * (i + 1)] = (m >> i) & 1
    lit = lambda l: val[l & ~1] ^ (l & 1)
    for lhs, r0, r1 in ands:
        val[lhs] = lit(r0) & lit(r1)
    return [lit(l) for l in outs]


def main(aig, out):
    I, outs, ands, innames, outnames = read_aig(aig)
    assert I == 8 and len(outs) == 256
    minterm = {}
    for m in range(256):
        for k, v in enumerate(eval_aig(I, outs, ands, m)):
            if v:
                assert k not in minterm, "output %d is not one-hot" % k
                minterm[k] = m
    assert len(minterm) == 256
    pairs = list(itertools.combinations(range(7), 2))[:16]
    x = innames
    L = [".model dec_lut6_263", ".inputs " + " ".join(x), ".outputs " + " ".join(outnames)]
    for i in range(7):
        L.append(".names %s g%d" % (" ".join(x[4:8]), i))
        for h in range(16):
            if i in pairs[h]:
                L.append("".join(str((h >> b) & 1) for b in range(4)) + " 1")
    for k, name in enumerate(outnames):
        v = minterm[k]; h, lo = v >> 4, v & 15; a, b = pairs[h]
        L.append(".names %s g%d g%d %s" % (" ".join(x[0:4]), a, b, name))
        L.append("".join(str((lo >> i) & 1) for i in range(4)) + "11 1")
    L.append(".end")
    open(out, "w", newline="\n").write("\n".join(L) + "\n")
    verify(aig, out)


def verify(aig, blif):
    """Exhaustive check: all 256 input patterns, AIG vs BLIF, independent of ABC."""
    I, outs, ands, innames, outnames = read_aig(aig)
    txt = open(blif).read().split("\n"); gates = []; cur = None
    for ln in txt:
        if ln.startswith(".names"):
            cur = {"io": ln.split()[1:], "cubes": []}; gates.append(cur)
        elif cur is not None and ln and ln[0] not in ".#":
            cur["cubes"].append(ln.split())
    assert all(len(g["io"]) - 1 <= 6 for g in gates), "a node has more than 6 inputs"
    bad = 0
    for m in range(256):
        ref = dict(zip(outnames, eval_aig(I, outs, ands, m)))
        env = {n: (m >> i) & 1 for i, n in enumerate(innames)}
        for g in gates:
            r = 0
            for pat, o in g["cubes"]:
                if all(p == "-" or int(p) == env[f] for p, f in zip(pat, g["io"][:-1])):
                    r = int(o)
            env[g["io"][-1]] = r
        bad += sum(env[n] != ref[n] for n in outnames)
    print("LUTs: %d  max fan-in: %d  patterns: 256  mismatches: %d" % (
        len(gates), max(len(g["io"]) - 1 for g in gates), bad))
    assert bad == 0


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
