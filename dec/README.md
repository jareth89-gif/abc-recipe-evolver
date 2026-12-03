# Hand-Built 263-LUT6 Netlist for EPFL `dec`

A deterministic, constructive 6-LUT netlist for the EPFL `dec` benchmark (8 inputs, 256 outputs, 2 levels) using **263 6-LUTs** — 1 LUT below the 2026 published table entry (264 LUTs, L. Machado and J. Cortadella, 2018).

> **Not a record claim:** An open 2027-cycle pull request on `lsils/benchmarks` ([PR #42](https://github.com/lsils/benchmarks/pull/42) by `@TearHappy`) submits a **258-LUT, 2-level** netlist found via exact SAT synthesis, together with a machine-checked proof that 257 LUTs is impossible. This 263-LUT construction is documented as a simple, closed-form alternative to heuristic synthesis rather than a frontier result.

## Construction

Every output of `dec` is a single minterm of the 8 inputs (`count[0..7]`), and all 256 minterms appear once. Each output therefore requires its own LUT (256 output LUTs minimum). Because a 6-LUT can read at most 6 signals, each output LUT needs shared predecode logic to cover the remaining inputs:

1. Split the 8 inputs into 4 **raw** bits (`count[0..3]`) and 4 **hidden** bits (`count[4..7]`, 16 patterns).
2. Assign each of the 16 hidden patterns a distinct unordered pair `{i, j}` from `{0, 1, 2, 3, 4, 5, 6}` (there are $\binom{7}{2} = 21 \ge 16$ pairs).
3. Build **7 shared 4-input LUTs** `g0..g6` over `count[4..7]`, where `g_i(h) = 1` iff `i` belongs to pattern `h`'s pair.
4. For any hidden pattern `h` with pair `{a, b}`, the conjunction `g_a AND g_b` is `1` **only** on pattern `h` (every other pattern has a different pair, so at least one of `a, b` is absent).
5. Each of the 256 output LUTs reads 6 signals — the 4 raw bits plus `g_a` and `g_b` — and outputs `1` iff the 4 raw bits match its minterm and `g_a = g_b = 1`.

**Total:** `256 + 7 = 263` LUTs, max fan-in 6, depth 2. (The published 2018 264-LUT netlist uses 8 shared 2-input predecode LUTs instead of 7 shared 4-input LUTs.)

## Reproduce & Verify

```bash
python fetch_circuits.py circuits
python dec/dec_lut6.py circuits/dec.aig dec/dec_lut6_263.blif
```

The generator script (`dec_lut6.py`) runs an **independent exhaustive check** over all $2^8 = 256$ input patterns comparing the official AIGER file against the generated BLIF without calling ABC:

```text
LUTs: 263  max fan-in: 6  patterns: 256  mismatches: 0
```

It also passes ABC combinational equivalence checking directly by name:

```text
abc -c "read dec/dec_lut6_263.blif; print_stats; cec circuits/dec.aig dec/dec_lut6_263.blif"
# nd = 263, lev = 2
# Networks are equivalent.  Time = 0.01 sec
```
