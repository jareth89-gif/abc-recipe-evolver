# abc-recipe-evolver

[![CI](https://github.com/jareth89-gif/abc-recipe-evolver/actions/workflows/ci.yml/badge.svg)](https://github.com/jareth89-gif/abc-recipe-evolver/actions/workflows/ci.yml)

An evolutionary search tool over [Berkeley ABC](https://github.com/berkeley-abc/abc) synthesis recipes that minimizes 6-input LUT count (`LUT-6`) on combinational circuits, with combinational equivalence checking (`cec`) on every reported result.

Includes:
- **`abc_evolve.py`**: evolutionary recipe search with positional `cec -n` verification and automatic I/O name restoration.
- **`bench.py`**: equal-budget benchmark harness comparing `abc_evolve` against stock `resyn2` and multi-seed stock `&deepsyn` on the [EPFL Combinational Benchmark Suite](https://github.com/lsils/benchmarks).
- **`dec/dec_lut6.py`**: a hand-built, exhaustively verified **263-LUT** netlist for EPFL `dec` ([write-up](dec/README.md)).

> **No world-record claims.** None of the results below beat the 2027 EPFL open-PR frontier, which uses exact SAT synthesis and custom formal proofs. This repository is a reproducible engineering benchmark of automated ABC recipe search against stock ABC scripts under equal wall-clock and CPU budgets.

---

## Equal-Budget EPFL Benchmark (150 s, 12 CPU workers)

Each circuit was run from the official AIGER file at pinned commit `82d8cc6910419298e713a46644ed59fd3df53038` of `lsils/benchmarks`. All three methods share the same 150 s wall-clock budget and the same 6-LUT mapping baseline (`if -a -K 6 -C 16 -F 3; lutpack -S 1; mfs2 -a; lutpack -S 1`). `&deepsyn` and `abc_evolve` both use **12 parallel CPU workers**; `resyn2` is deterministic and runs on 1 worker until convergence or budget expiry.

**Metric:** real 6-LUT count (`.names` nodes with $\ge 1$ fan-in; constant-0/1 output drivers are excluded). Every non-timeout entry below passed ABC `cec -n` (`Networks are equivalent`).

### Verified Circuits (14 / 20)

![abc_evolve vs 12x &deepsyn 6-LUT reduction across 14 verified EPFL circuits](assets/benchmark_150s.svg)

| Circuit | `resyn2` (1Ã—) | `&deepsyn` (12Ã—) | **`abc_evolve` (12Ã—)** | `evolve` vs `&deepsyn` | Published 2026 | `cec -n` |
|---|---:|---:|---:|---:|---:|:---:|
| `sqrt` | 5,113 | 3,878 | **3,049** | **-21.4%** | 2,958 | `EQUIV` |
| `multiplier` | 5,688 | 5,683 | **4,580** | **-19.4%** | 4,282 | `EQUIV` |
| `adder` | 243 | 236 | **192** | **-18.6%** | 129 | `EQUIV` |
| `square` | 3,897 | 3,896 | **3,223** | **-17.3%** | 2,894 | `EQUIV` |
| `log2` | 7,679 | 7,518 | **6,400** | **-14.9%** | 5,986 | `EQUIV` |
| `sin` | 1,464 | 1,426 | **1,229** | **-13.8%** | 994 | `EQUIV` |
| `router` | 42 | 31 | **27** | **-12.9%** | 18 | `EQUIV` |
| `div` | 8,184 | 4,059 | **3,602** | **-11.3%** | 3,082 | `EQUIV` |
| `cavlc` | 112 | 105 | **95** | **-9.5%** | 46 | `EQUIV` |
| `max` | 738 | 602 | **565** | **-6.1%** | 511 | `EQUIV` |
| `priority` | 153 | 119 | **112** | **-5.9%** | 86 | `EQUIV` |
| `i2c` | 277 | 223 | **213** | **-4.5%** | 173 | `EQUIV` |
| `int2float` | 43 | **28** | 29 | +3.6% | 17 | `EQUIV` |
| `mem_ctrl` | 10,170 | **3,379** | 7,126 | +110.9% | 1,669 | `EQUIV` |

**Unverified / Timed Out (1 / 20):** `hyp` (214k ANDs) produced 47,389 LUTs under `resyn2`, but `cec -n` timed out at 300 s (`UNKNOWN`), and neither `&deepsyn` nor `abc_evolve` completed a verified candidate within 150 s. It is excluded from the 14 verified circuits above.

### GitHub Actions CI Runs (5 / 20, 4 workers, shared free Linux runner)

`arbiter`, `bar`, `ctrl`, `dec`, and `voter` were run later via [`bench-remaining.yml`](.github/workflows/bench-remaining.yml) on a free GitHub `ubuntu-latest` runner with **4 workers** (not 12) for `&deepsyn` and `abc_evolve`, and the same 150 s budget. These rows are **not comparable** to the 12-worker table above. Every row below passed `cec -n` = `EQUIV` (and name-matched `cec` = `EQUIV`). Raw data: [`data/github_ci_150s_results.json`](data/github_ci_150s_results.json).

| Circuit | `resyn2` | 4x `&deepsyn` | 4x `abc_evolve` | Winner |
|---|---:|---:|---:|---|
| `arbiter` | 2,594 | **1,126** | 2,588 | `&deepsyn` (evolve ~= resyn2) |
| `bar` | 512 | 512 | 512 | tie |
| `ctrl` | 27 | 26 | 26 | tie (evolve/deepsyn) |
| `dec` | 287 | 287 | **264** | `abc_evolve` (hand-built [`dec/`](dec/) netlist: 263) |
| `voter` | 1,908 | 1,817 | 1,817 | tie (evolve/deepsyn) |

`abc_evolve` clearly won only on `dec`, and lost badly on `arbiter`, where a long uninterrupted `&deepsyn` run found a much smaller cover. With these five, 19 of 20 circuits are verified; `hyp` remains unverified.

### AWS EC2 Rerun (5 / 20, 8 workers, c7i.2xlarge)

The same five circuits were rerun on a dedicated 8-vCPU on-demand cloud instance (Ubuntu, Berkeley ABC built from current `master`), 150 s budget, **8 workers** for `&deepsyn` and `abc_evolve`. Still not comparable to the 12-worker table. All 15 results passed `cec -n` = `EQUIV`. Raw data: [`data/ec2_8worker_150s_results.json`](data/ec2_8worker_150s_results.json).

| Circuit | `resyn2` | 8x `&deepsyn` | 8x `abc_evolve` | Winner |
|---|---:|---:|---:|---|
| `arbiter` | 2,594 | **983** | 2,590 | `&deepsyn` |
| `bar` | 512 | 512 | 512 | tie |
| `ctrl` | 27 | 26 | 26 | tie (evolve/deepsyn) |
| `dec` | 287 | 287 | **264** | `abc_evolve` |
| `voter` | 1,908 | **1,735** | 1,817 | `&deepsyn` |

The CI and EC2 reruns agree on `dec` (`abc_evolve` wins), `arbiter` (`&deepsyn` wins by a wide margin) and `bar`/`ctrl` (ties). On `voter` the two machines gave different winners (tie on CI, `&deepsyn` on EC2), so that circuit is within run-to-run noise.

### `sqrt`: long single-circuit run (stopped at ~3 h)

A longer `abc_evolve` run on `sqrt` (8 workers on a c7i.2xlarge, seed 11) was stopped after ~3 hours once improvement stalled. Final verified best: **3,004 LUT-6**, `cec -n` = `EQUIV` against the official AIG (independent check, 79 s). That is 45 fewer than the 150 s result (3,049) and still 46 (1.6%) above the published 2,958, so it is **not a record**. Netlist: [`data/sqrt_3004lut.blif`](data/sqrt_3004lut.blif) (supersedes the earlier 1 h snapshot [`data/sqrt_3007lut_snapshot.blif`](data/sqrt_3007lut_snapshot.blif)).

### `ctrl`: exact multi-output search (25 LUTs, provably minimal)

`ctrl` has 26 outputs: 1 constant and 25 pairwise-distinct, non-trivial functions (none equals an input or its complement). Each distinct output needs its own LUT, so **25 is a lower bound**. [`ctrl_sat.py`](ctrl_sat.py) (CaDiCaL via `python-sat`) found a 25-LUT netlist in under a second: 22 outputs with 6 or fewer support variables as one LUT each, plus the three 7-variable outputs built from existing outputs with no helper LUTs. ABC `cec -n` against the official AIG: equivalent. Netlist: [`data/ctrl_25lut.blif`](data/ctrl_25lut.blif). This **ties** the published 25 and cannot be beaten, so it is not a record. It improves our own earlier 26 (`abc_evolve`).

---

## Key Engineering Findings

1. **Recipe evolution beats multi-seed `&deepsyn` on 12 of 14 verified circuits** under an identical 150 s / 12-worker budget, especially on arithmetic circuits (`sqrt` -21.4%, `multiplier` -19.4%, `adder` -18.6%, `square` -17.3%, `log2` -14.9%, `sin` -13.8%, `div` -11.3%). Combining LUT-space round-trips (`if -a -K 6; mfs2; lutpack; strash`) and SAT-based remapping (`&satlut`) with short `&deepsyn` passes finds smaller 6-LUT covers than running `&deepsyn` alone followed by a single final map.
2. **Long uninterrupted `&deepsyn` dominates on `mem_ctrl`.** Because `abc_evolve` caps individual `&deepsyn` genes at 15 s, it scored 7,126 LUTs on `mem_ctrl` while 12-worker `&deepsyn` (135 s per run) reached 3,379 LUTs. In a separate **1-hour AIG AND-count baseline** on `mem_ctrl` (original 46,836 ANDs), a single-process stock `&deepsyn -T 3600 -S 1` run reached **6,995 ANDs** (lev 46, `cec` equivalent in 9.63 s), beating our earlier multi-pod evolutionary braid's **7,244 ANDs** by 249 ANDs.
3. **ABC `&get`/`&put` I/O name-dropping pitfall.** Running `&deepsyn` via `&get; &deepsyn ...; &put` strips original primary I/O names and replaces them with `pi00`/`po00`. Default name-matched `abc cec` then aborts with a false mismatch (`Primary input #0 is different`) without checking the logicâ€”which silently discarded ~11% of valid candidates during early `router` runs. Using `cec -n` (positional matching) during search and restoring original I/O names before a final name-matched `cec` eliminated the false failures (0 `cec` failures across 7,595 subsequent `router` candidates, reaching 25 LUT-6 on whole `router`).
4. **Hand-built 263-LUT `dec` construction.** See [`dec/README.md`](dec/README.md) for a closed-form 263-LUT6 netlist (1 LUT below the 2026 published 264, exhaustively verified on all 256 input patterns in Python and by ABC `cec`), along with why it is not a record claim (open PR #42 at 258 LUTs is proven optimal).

---

## Reproducing the Benchmark

Requirements: Python 3.10+ and a compiled Berkeley ABC binary (`ABC_BIN`).

```bash
# 1. Fetch the 20 EPFL benchmark AIGs from the pinned lsils/benchmarks commit
python fetch_circuits.py circuits

# 2. Run the equal-budget benchmark (e.g. 150s, 12 workers)
ABC_BIN=/path/to/abc python bench.py \
  --aigs circuits \
  --results results \
  --budget 150 \
  --workers 12

# 3. Or evolve recipes for a single circuit
ABC_BIN=/path/to/abc python abc_evolve.py \
  --input circuits/sqrt.aig \
  --work work_sqrt \
  --out sqrt_best.blif \
  --seconds 150 \
  --workers 12

# 4. Build and exhaustively verify the 263-LUT dec netlist (no ABC required)
python dec/dec_lut6.py circuits/dec.aig dec/dec_lut6_263.blif
```

---

## Limitations & Caveats

- **Verification engine:** All `bench.py` and `abc_evolve.py` equivalence proofs use Berkeley ABC's own `cec` engine (`cec -n` + name-restored `cec`). Only `dec` has an independent exhaustive checker.
- **CPU sharing & cluster conditions:** The 150 s equal-budget benchmark ran after the `router` and 1-hour `&deepsyn` jobs had finished, so pods were dedicated to `bench.py`; however, Pod 3 (27.2 vCPU cgroup) ran two 12-worker queues concurrently (`q3` and `q4`, 24 workers total), and the earlier 1-hour `mem_ctrl` `&deepsyn` baseline shared CPU with the live braid for its first ~17 minutes before the braid worker on Pod 2 was stopped.
- **No GPU acceleration:** ABC runs strictly on CPU.
- **Not competitive with exact SAT synthesis:** The 2027 EPFL open-PR frontier uses exact SAT synthesis of subcircuits and custom formal proof checkers (e.g., `mem_ctrl` 1,587 LUTs, `dec` 258 LUTs). Heuristic ABC recipe search closes a large fraction of the gap from stock ABC scripts, not the gap to exact synthesis.
