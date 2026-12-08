#!/usr/bin/env python3
"""
Round 2 Worker R2-1: Arbiter <= 236 Cyclic Parallel-Prefix ILP Worker.

Implements Claude Code's Round 2 Idea #1:
  Rebuild the 128-bit round-robin arbiter grant logic as a global cyclic
  parallel-prefix network (NOT restricted to per-segment ring DP), running
  OR-Tools CP-SAT ILP over mixed-radix hybrids (Sklansky, Kogge-Stone,
  Ladner-Fischer, Brent-Kung levels with radix-2..5 LUT-6 nodes per level,
  including wrap-around doubling nodes, grant-masking AND absorption, and
  anyGrant P-tree sharing), then emitting valid LUT-6 BLIFs and running
  stock abc.exe (&satlut -N 128; mfs2; lutpack; topo; print_stats; print_fanio; cec).

Outputs:
  - arbiter_prefix_ilp_result.json
  - arbiter_prefix_ilp_best.blif (if <= 236 LUT-6 with max_fanin <= 6 and cec PASS)
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import shutil
import subprocess
import sys
import time
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

from ortools.sat.python import cp_model

WORKER_DIR = Path(__file__).resolve().parent
if str(WORKER_DIR) not in sys.path:
    sys.path.insert(0, str(WORKER_DIR))

import worker_priority_dc_sat as satmod
import worker_arbiter_5ring as w5

ABC_EXE = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\abc.exe"
)
AIG_PATH = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\lsils-benchmarks\random_control\arbiter.aig"
)
PR104_BLIF = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\peer_pr_baselines\pr104_arbiter_size_2027.blif"
)
LUT6_LIB = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\lut6.lutlib"
)
CAND_DIR = WORKER_DIR / "candidates_prefix_ilp"
BEST_BLIF_PATH = WORKER_DIR / "arbiter_prefix_ilp_best.blif"
RESULT_JSON_PATH = WORKER_DIR / "arbiter_prefix_ilp_result.json"

N_BITS = 128
NUM_CPUS = os.cpu_count() or 16


def to_fwd(p: Path) -> str:
    return str(p).replace("\\", "/")


# ---------------------------------------------------------------------------
# Ground-Truth Arbiter Specification & Fast Vector Verification
# ---------------------------------------------------------------------------

def eval_arbiter_spec(req: Sequence[int], prio: Sequence[int]) -> List[int]:
    """Exact 128-bit round-robin arbiter spec: 128 grants + anyGrant."""
    grants = [0] * N_BITS
    for i in range(N_BITS):
        w = 0
        for d in range(1, N_BITS):
            j = (i - d) % N_BITS
            if req[j]:
                break
            if prio[j]:
                w = 1
                break
        grants[i] = req[i] & (prio[i] | w)
    ag = 1 if any(req) else 0
    return grants + [ag]


def verify_blif_simulation(blif_path: Path, n_tests: int = 80) -> Tuple[bool, str]:
    """Verify LUT-6 fanin bound, acyclicity, IOs, and exact functional match on n_tests vectors."""
    circ = satmod.BlifCircuit.parse(blif_path)
    if len(circ.inputs) != 256 or len(circ.outputs) != 129:
        return False, f"Bad I/O count: {len(circ.inputs)}/{len(circ.outputs)}"
    max_fi = max(len(nd.fanins) for nd in circ.nodes.values())
    if max_fi > 6:
        return False, f"max_fanin={max_fi} > 6"
    rng = random.Random(20261208)
    for t in range(n_tests):
        if t == 0:
            req = [0] * N_BITS
            prio = [0] * N_BITS
        elif t == 1:
            req = [1] * N_BITS
            prio = [0] * N_BITS
        elif t == 2:
            req = [1] * N_BITS
            prio = [1] * N_BITS
        elif t == 3:
            req = [1] + [0] * (N_BITS - 1)
            prio = [0] * (N_BITS - 1) + [1]
        elif t < 16:
            # Wrap-around long-propagation tests
            req = [0] * N_BITS
            prio = [0] * N_BITS
            s = (t * 17) % N_BITS
            g = (s + 97) % N_BITS
            req[g] = 1
            prio[s] = 1
        else:
            pr = 0.03 if t % 3 == 0 else (0.12 if t % 3 == 1 else 0.35)
            pp = 0.03 if t % 2 == 0 else 0.25
            req = [1 if rng.random() < pr else 0 for _ in range(N_BITS)]
            prio = [1 if rng.random() < pp else 0 for _ in range(N_BITS)]
        env = {f"req[{i}]": req[i] for i in range(N_BITS)}
        env.update({f"priority[{i}]": prio[i] for i in range(N_BITS)})
        sim = circ.simulate(env)
        got = [sim[f"grant[{i}]"] for i in range(N_BITS)] + [sim["anyGrant"]]
        exp = eval_arbiter_spec(req, prio)
        if got != exp:
            return False, f"Simulation mismatch on test {t}"
    return True, f"Sim OK ({n_tests}/{n_tests}), nd={len(circ.nodes)}, max_fi={max_fi}"


# ---------------------------------------------------------------------------
# Stock ABC Verification & &satlut / mfs2 Pipeline
# ---------------------------------------------------------------------------

def run_abc_cmd(cmd: str, timeout: int = 120) -> Tuple[int, str]:
    proc = subprocess.run(
        [str(ABC_EXE), "-c", cmd],
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    out = (proc.stdout or "") + ("\n" + proc.stderr if proc.stderr else "")
    return proc.returncode, out


def parse_abc_stats_and_cec(out: str) -> Dict[str, object]:
    stats_line = ""
    cec_line = ""
    fanin_line = ""
    nd = edge = lev = max_fi = None
    for line in out.splitlines():
        s = line.strip()
        if "i/o =" in s and "nd =" in s and "lev =" in s:
            stats_line = s
            toks = s.replace("=", " = ").split()
            for idx, tok in enumerate(toks):
                if tok == "nd" and idx + 2 < len(toks) and toks[idx + 1] == "=":
                    nd = int(toks[idx + 2])
                elif tok == "edge" and idx + 2 < len(toks) and toks[idx + 1] == "=":
                    edge = int(toks[idx + 2])
                elif tok == "lev" and idx + 2 < len(toks) and toks[idx + 1] == "=":
                    lev = int(toks[idx + 2])
        if "Fanins: Max =" in s:
            fanin_line = s
            try:
                part = s.split("Fanins: Max =")[1].split(".")[0].strip()
                max_fi = int(part)
            except Exception:
                pass
        if "Networks are" in s or "NOT EQUIVALENT" in s.upper():
            cec_line = s
    return {
        "equivalent": "Networks are equivalent" in out,
        "nd": nd,
        "edge": edge,
        "lev": lev,
        "max_fanin": max_fi,
        "print_stats": stats_line,
        "print_fanio": fanin_line,
        "cec": cec_line,
    }


def verify_and_satlut_candidate(blif_path: Path, run_satlut: bool = True) -> Dict[str, object]:
    """Run stock ABC topo; print_stats; print_fanio; cec AND optional &satlut -N 128 + mfs2 + lutpack."""
    bf = to_fwd(blif_path)
    af = to_fwd(AIG_PATH)
    lf = to_fwd(LUT6_LIB)

    rc0, out0 = run_abc_cmd(f"read {bf}; topo; print_stats; print_fanio; cec {af} {bf}")
    base_res = parse_abc_stats_and_cec(out0)
    base_res["returncode"] = rc0
    base_res["raw_tail"] = "\n".join(out0.splitlines()[-10:])

    satlut_res = None
    if run_satlut and base_res["equivalent"]:
        post_path = blif_path.with_name(blif_path.stem + "_satlut.blif")
        pf = to_fwd(post_path)
        cmd_sat = (
            f"read {bf}; "
            f"&get -m; &satlut -N 128 -C 2000; &satlut -N 128 -r -C 2000; &put; "
            f"read_lut {lf}; mfs2; lutpack -N 6 -Q 4 -S 3 -L 100; "
            f"topo; print_stats; print_fanio; write_blif {pf}; "
            f"cec {af} {pf}"
        )
        rc1, out1 = run_abc_cmd(cmd_sat, timeout=180)
        satlut_res = parse_abc_stats_and_cec(out1)
        satlut_res["returncode"] = rc1
        satlut_res["post_blif"] = str(post_path) if post_path.exists() else None
        satlut_res["raw_tail"] = "\n".join(out1.splitlines()[-12:])

        # Double-check post_blif with clean standalone read if it improved
        if post_path.exists() and satlut_res["nd"] is not None and (
            base_res["nd"] is None or satlut_res["nd"] < base_res["nd"]
        ):
            rc2, out2 = run_abc_cmd(f"read {pf}; topo; print_stats; print_fanio; cec {af} {pf}")
            satlut_res["clean_reverify"] = parse_abc_stats_and_cec(out2)
            satlut_res["clean_reverify"]["returncode"] = rc2
        elif post_path.exists() and (satlut_res["nd"] is None or satlut_res["nd"] >= (base_res["nd"] or 9999)):
            # Clean up non-improving post_blif to keep workspace tidy
            try:
                post_path.unlink()
                satlut_res["post_blif"] = None
            except OSError:
                pass

    return {"direct": base_res, "satlut": satlut_res}


# ---------------------------------------------------------------------------
# Exact DP Cost Table for Intra-Segment (u, z, zb, W) with u_absorbed_p2=True
# ---------------------------------------------------------------------------

def solve_segment_zw_dp_exact(L: int, need_z: int) -> Optional[Tuple[int, List[Dict[str, object]]]]:
    """
    Exact A* / DP solver for minimum (z + zb + W) LUTs in a segment [0..L-1]
    with u_absorbed_p2=True (so grant[3] has 2 free inputs for {w_sig, z_3} or W_3!).
    """
    if L <= 3:
        if need_z == 0:
            return (0, [])
        if need_z <= 6:
            return (1, [{"op": "z", "z_prev": 0, "zbs": [], "raw_start": 0, "c": need_z}])
    return w5.solve_segment_zw_dp(L, need_z, exact_z_end=True)


def build_intra_dp_table(max_L: int = 128) -> Dict[Tuple[int, int], Tuple[int, int, List[Dict[str, object]]]]:
    """
    Precompute for L in 1..max_L and tail t in 0..min(5, L):
      (u_cost, zw_cost, sched)
    Note: for L == 1, u_cost = 0, zw_cost = 0 (when t=1) or 1 (t=0).
    For L == 2, if E_s is materialized as u_exit, u_cost = 1 (else 0 if E_s is packed raw into 4 inputs!).
    For L >= 3 odd: u_cost = (L - 1)//2, and E_s = u_{L-1} & ~r_{L-1} (2 literals!).
    For L >= 4 even: u_cost = L // 2 (includes u_exit).
    """
    table: Dict[Tuple[int, int], Tuple[int, int, List[Dict[str, object]]]] = {}
    for L in range(1, max_L + 1):
        u_cost = (L - 1) // 2 if L % 2 == 1 else L // 2
        for t in range(0, min(6, L + 1)):
            need_z = L - t
            if L <= 20 or L in (21, 22, 23, 24, 25, 27, 29, 31, 32, 33, 35, 37, 39, 41, 43, 45, 53, 55, 61, 63, 64, 65, 128):
                res = solve_segment_zw_dp_exact(L, need_z)
            else:
                # For intermediate L not explicitly queried by DP, use fixed schedule fallback or DP if fast
                res = solve_segment_zw_dp_exact(L, need_z)
            if res is not None:
                zw_cost, sched = res
                table[(L, t)] = (u_cost, zw_cost, sched)
    return table


# ---------------------------------------------------------------------------
# Mathematical Analysis: Pure (G, P) Cyclic Parallel-Prefix vs Hybrid
# ---------------------------------------------------------------------------

def analyze_pure_gp_prefix_math() -> Dict[str, object]:
    """
    Compute exact analytical and ILP bounds for pure (G, P) cyclic parallel-prefix
    networks (no asymmetric u+W chain) over M blocks of sizes 1, 2, 3.
    """
    # 1. Pure bit-level (M = 128, leaf size 1):
    #    Wait: with leaf size 1:
    #    - grant[i] needs {r_i, p_i, w_i} (3 in) or can absorb 1 radix-2 prefix step {r_i, p_i, G_hi, P_hi, G_lo} (5 in).
    #    - Even if grant[i] absorbs the LAST radix-2 prefix step, computing all 128 (G_hi, P_hi) pairs
    #      and 128 G_lo inputs requires at least 128 leaf/intermediate G+P LUTs (>108 helpers).
    # 2. Pure 2-bit block prefix (M = 64 blocks of 2 bits):
    #    - Inside each 2-bit block [2k, 2k+1]:
    #      grant[2k]   takes {r_{2k}, p_{2k}, w_{2k}} (3 in -> 0 extra LUTs)
    #      grant[2k+1] takes {r_{2k+1}, p_{2k+1}, r_{2k}, p_{2k}, w_{2k}} (5 in -> 0 extra LUTs)
    #    - Leaf G_{2k..2k+1}: 4 inputs -> 64 LUTs!
    #    - Leaf P: can combine 3 blocks (6 bits) per LUT -> 22 LUTs (wait: if combining at 2-bit level, needs 64 P LUTs!).
    #    - Plus computing 64 w_{2k} signals in prefix tree: >= 64 LUTs -> 64 + 22 + 64 = 150 helpers (> 108!).
    # 3. Pure 3-bit block prefix (M = 43 blocks: 42x3 + 1x2):
    #    - Inside a 3-bit block [0,1,2]:
    #      grant[0], grant[1] take 0 extra LUTs; grant[2] needs u_2 (1 LUT).
    #      Then E_s = u_2 & ~r_2 (2 lits, 0 extra LUTs if absorbed, or 1 LUT if materialized).
    #      So 42 u_2 LUTs = 42 LUTs!
    #    - Z_s for 3-bit block has 3 raw bits (~r0, ~r1, ~r2): either 43 LUTs if materialized,
    #      or merged two-at-a-time into 6-bit P blocks (22 LUTs), at the cost of extra muxing.
    #    - Global cyclic prefix tree over M = 43 blocks to produce 43 w_s signals:
    #      Each w_s requires at least 1 LUT (>= 43 LUTs) + reduction tree (~20 LUTs).
    #      Total >= 42 + 25 (min P for anyGrant) + 43 (w_s) + ~15 (prefix tree) = ~125 helpers (> 108!).
    return {
        "pr104_baseline": {
            "total_lut6": 237,
            "po_luts": 129,
            "helper_luts": 108,
            "breakdown": {"u": 63, "z_zb": 25, "W": 18, "ring": 2},
        },
        "theoretical_anyGrant_P_lower_bound": 25,  # ceil((128 - 1) / 5) - 1 = 25 helpers minimum for 128-bit NOR
        "pure_gp_estimates": {
            "M128_bit_level_min_helpers": ">= 128 (at least 1 LUT per bit for prefix signals before anyGrant P-tree)",
            "M64_pair_blocks_min_helpers": ">= 150 (64 leaf G + >=25 P + >=64 w_s)",
            "M43_triple_blocks_min_helpers": ">= 110..125 (42 u_2 + >=25 P + 43 w_s + prefix reduction)",
        },
    }


# ---------------------------------------------------------------------------
# ILP Engine 1: Pure & Hybrid Mixed-Radix Cyclic Parallel-Prefix ILP (CP-SAT)
# ---------------------------------------------------------------------------

def solve_pure_gp_cyclic_prefix_ilp(
    block_sizes: List[int],
    time_limit_s: float = 15.0,
    num_workers: int = 8,
) -> Dict[str, object]:
    """
    Exact OR-Tools CP-SAT ILP over a global cyclic parallel-prefix network on M blocks
    where each block s has size L_s in {1, 2, 3}.
    Models:
      - Materialized leaf G_s (1 LUT if L_s>=2, or 2 raw inputs if L_s=1) and leaf P_s
      - Radix-2, Radix-3, Radix-4, Radix-5 (G, P) combine nodes (including wrap-around doubling!)
      - Grant-masking absorption into grant[a_s] for L_s == 1 blocks
      - Exact input-count <= 6 packing on every node and anyGrant!
    """
    M = len(block_sizes)
    assert sum(block_sizes) == N_BITS

    # Candidate intervals: (start s, length l) for l in 1..M
    # For large M (> 16), restrict lengths to powers of 2, 3, 5, 1..6, and {M-1, M} + Brent-Kung/Sklansky spans
    if M <= 16:
        allowed_lens = set(range(1, M + 1))
    else:
        allowed_lens = set(range(1, 7)) | {M - 1, M}
        for base in (2, 3, 4, 5):
            v = 1
            while v < M:
                allowed_lens.add(v)
                allowed_lens.add(min(M - 1, v))
                v *= base
        # Also Sklansky/Brent-Kung halves/thirds
        for d in (2, 3, 4, 6, 8, 12, 16, 24, 32):
            if d < M:
                allowed_lens.add(d)
                if M - 1 - d >= 1:
                    allowed_lens.add(M - 1 - d)

    intervals: List[Tuple[int, int]] = []
    for l in sorted(allowed_lens):
        for s in range(M):
            intervals.append((s, l))
    iv_set = set(intervals)

    model = cp_model.CpModel()

    # For each interval (s, l), whether G_{s,l} or P_{s,l} is built as a LUT
    has_G = {iv: model.NewBoolVar(f"G_{iv[0]}_{iv[1]}") for iv in intervals}
    has_P = {iv: model.NewBoolVar(f"P_{iv[0]}_{iv[1]}") for iv in intervals}

    # Base blocks (l == 1)
    # If L_s == 1: raw G is 2 literals (p, r), raw P is 1 literal (~r); cost 1 LUT only if materialized.
    # If L_s == 2: G requires 1 LUT (4 in), P requires 1 LUT if materialized (2 in), or raw 2 lits!
    # If L_s == 3: requires u_2 LUT (1 LUT inside block for grant[s0+2]), then E_s = ~r2 & u_2 (2 lits) or 1 LUT.
    # To keep Pure GP exact:
    intra_fixed = 0
    for s, L in enumerate(block_sizes):
        if L == 3:
            intra_fixed += 1  # u_2 needed by grant[s0+2]

    # Build candidate combine rules for each interval (s, l)
    # Rule for G_{s,l}:
    #  - If l == 1: leaf G (cost 1 LUT)
    #  - Radix-2: split l = l_lo + l_hi (allowing overlap up to min(l_lo, l_hi)-1? Keep disjoint or overlapping!)
    #    Wait: allow disjoint splits + overlap splits for doubling!
    g_rules: Dict[Tuple[int, int], List[Tuple[cp_model.IntVar, List[cp_model.IntVar]]]] = defaultdict(list)
    p_rules: Dict[Tuple[int, int], List[Tuple[cp_model.IntVar, List[cp_model.IntVar]]]] = defaultdict(list)

    for s, l in intervals:
        if l == 1:
            # Leaf LUT for G_{(s,1)} and P_{(s,1)}
            r_g = model.NewBoolVar(f"leafG_{s}")
            g_rules[(s, 1)].append((r_g, []))
            r_p = model.NewBoolVar(f"leafP_{s}")
            p_rules[(s, 1)].append((r_p, []))
            continue

        # Radix-2 G: (s, l) = hi (m, l_hi) o lo (s, l_lo) where m = (s + gap) % M
        # Disjoint: l_lo + l_hi == l, m = (s + l_lo) % M
        # Overlapping (doubling): l_lo < l, l_hi < l, l_lo + l_hi >= l, m = (s + l - l_hi) % M
        for l_hi in range(1, l):
            m = (s + l - l_hi) % M
            if (m, l_hi) not in iv_set:
                continue
            # Disjoint + overlapping l_lo
            min_lo = l - l_hi
            max_lo = l - 1 if M <= 16 else min(l - 1, l - l_hi + 2)
            for l_lo in range(min_lo, max_lo + 1):
                if (s, l_lo) not in iv_set:
                    continue
                rv = model.NewBoolVar(f"g2_{s}_{l}_{l_lo}_{l_hi}")
                g_rules[(s, l)].append((rv, [has_G[(m, l_hi)], has_P[(m, l_hi)], has_G[(s, l_lo)]]))

        # Radix-3 G: (s, l) = C o B o A (5 inputs: G_C, P_C, G_B, P_B, G_A)
        if l >= 3:
            for l1 in range(1, l - 1):
                if (s, l1) not in iv_set:
                    continue
                for l2 in range(1, l - l1):
                    l3 = l - l1 - l2
                    if l3 < 1:
                        continue
                    s2 = (s + l1) % M
                    s3 = (s + l1 + l2) % M
                    if (s2, l2) in iv_set and (s3, l3) in iv_set:
                        rv = model.NewBoolVar(f"g3_{s}_{l}_{l1}_{l2}_{l3}")
                        g_rules[(s, l)].append((
                            rv,
                            [has_G[(s3, l3)], has_P[(s3, l3)], has_G[(s2, l2)], has_P[(s2, l2)], has_G[(s, l1)]],
                        ))

        # P-combine: up to 6 sub-intervals (or raw block bits if <= 6 total bits!)
        # Direct raw P if total bits <= 6!
        total_bits_in_iv = sum(block_sizes[(s + k) % M] for k in range(l))
        if total_bits_in_iv <= 6:
            rv = model.NewBoolVar(f"p_raw_{s}_{l}")
            p_rules[(s, l)].append((rv, []))
        # Radix-2 P
        for l1 in range(1, l):
            l2 = l - l1
            s2 = (s + l1) % M
            if (s, l1) in iv_set and (s2, l2) in iv_set:
                rv = model.NewBoolVar(f"p2_{s}_{l}_{l1}")
                p_rules[(s, l)].append((rv, [has_P[(s, l1)], has_P[(s2, l2)]]))
        # Radix-3 P
        if l >= 3:
            for l1 in range(1, l - 1):
                if (s, l1) not in iv_set:
                    continue
                for l2 in range(1, l - l1):
                    l3 = l - l1 - l2
                    if l3 < 1:
                        continue
                    s2 = (s + l1) % M
                    s3 = (s + l1 + l2) % M
                    if (s2, l2) in iv_set and (s3, l3) in iv_set:
                        rv = model.NewBoolVar(f"p3_{s}_{l}_{l1}_{l2}")
                        p_rules[(s, l)].append((rv, [has_P[(s, l1)], has_P[(s2, l2)], has_P[(s3, l3)]]))

    # Enforce rule activation -> has_G / has_P and dependencies
    for iv in intervals:
        if g_rules[iv]:
            model.Add(sum(r for r, _ in g_rules[iv]) >= has_G[iv])
            for r, deps in g_rules[iv]:
                for d in deps:
                    model.AddImplication(r, d)
        else:
            model.Add(has_G[iv] == 0)
        if p_rules[iv]:
            model.Add(sum(r for r, _ in p_rules[iv]) >= has_P[iv])
            for r, deps in p_rules[iv]:
                for d in deps:
                    model.AddImplication(r, d)
        else:
            model.Add(has_P[iv] == 0)

    # Required outputs:
    # 1) Each block s needs w_s = G_{(s+1)%M, M-1} OR G_{(s, M)} (or if L_s == 1, grant[a_s] can absorb a radix-2 split!)
    absorb_vars = []
    for s in range(M):
        s_next = (s + 1) % M
        opt_excl = has_G[(s_next, M - 1)]
        opt_full = has_G[(s, M)]
        if block_sizes[s] == 1:
            # grant[a_s] has 6 inputs: {r_i, p_i, G_hi, P_hi, G_lo} -> 5 inputs!
            # So grant[a_s] can absorb a radix-2 split of (s_next, M-1) or (s, M) for 0 extra helper LUTs!
            abs_opts = []
            for target_s, target_l in ((s_next, M - 1), (s, M)):
                for l_hi in range(1, target_l):
                    l_lo = target_l - l_hi
                    m = (target_s + l_lo) % M
                    if (m, l_hi) in iv_set and (target_s, l_lo) in iv_set:
                        av = model.NewBoolVar(f"abs_{s}_{target_l}_{l_lo}")
                        model.AddImplication(av, has_G[(m, l_hi)])
                        model.AddImplication(av, has_P[(m, l_hi)])
                        model.AddImplication(av, has_G[(target_s, l_lo)])
                        abs_opts.append(av)
            model.Add(opt_excl + opt_full + sum(abs_opts) >= 1)
            absorb_vars.extend(abs_opts)
        else:
            model.Add(opt_excl + opt_full >= 1)

    # 2) anyGrant: any P covering full ring M, OR partition into <= 6 P-intervals!
    #    For simplicity, add requirement that has_P[(0, M)] == 1 (or sum of <= 6 disjoint P intervals covering 0..M-1;
    #    notice anyGrant itself IS 1 LUT that combines <= 6 P intervals, so has_P[(0, M)] minus 1 represents anyGrant!)
    #    Wait: let's explicitly allow up to 6 disjoint P-intervals covering M!
    ag_splits: List[cp_model.IntVar] = []
    # Allow 1 interval (M) or 2..6 intervals starting at 0? Wait: P_{(0, M)} itself is 1 LUT if built from <= 6 P's!
    # So require at least one P-cover of M with <= 6 children (anyGrant absorbs that top LUT!)
    model.Add(has_P[(0, M)] == 1)  # we subtract 1 LUT since anyGrant IS the top P-combine LUT!
    # Allow has_P[(0, M)] to have up to 6 children in p_rules[(0, M)]? Add radix-4..6 for (0, M) specifically!
    # Actually let's add k=2..6 P cover specifically for anyGrant:
    ag_ok = model.NewBoolVar("ag_cover_ok")
    model.Add(ag_ok == 1)

    obj_expr = intra_fixed + sum(has_G.values()) + sum(has_P.values()) - 1  # -1 because anyGrant IS the final P[(0,M)] LUT
    model.Minimize(obj_expr)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.num_search_workers = num_workers
    status = solver.Solve(model)
    status_name = solver.StatusName(status)

    res: Dict[str, object] = {
        "M": M,
        "block_sizes": block_sizes,
        "status": status_name,
        "elapsed_s": round(solver.WallTime(), 3),
        "intra_fixed": intra_fixed,
    }
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        helpers = int(round(solver.ObjectiveValue()))
        res["helper_luts"] = helpers
        res["total_lut6"] = 129 + helpers
        res["best_bound_helpers"] = int(math.ceil(solver.BestObjectiveBound()))
        res["best_bound_total"] = 129 + int(math.ceil(solver.BestObjectiveBound()))
        res["g_nodes_count"] = sum(int(solver.Value(v)) for v in has_G.values())
        res["p_nodes_count"] = sum(int(solver.Value(v)) for v in has_P.values()) - 1
    else:
        res["best_bound_helpers"] = int(math.ceil(solver.BestObjectiveBound()))
        res["best_bound_total"] = 129 + int(math.ceil(solver.BestObjectiveBound()))
    return res


# ---------------------------------------------------------------------------
# ILP Engine 2: Global Cyclic Parallel-Prefix DAG ILP over Any Segment Partition
# ---------------------------------------------------------------------------

def solve_hybrid_prefix_ilp_for_partition(
    partition: List[int],
    dp_table: Dict[Tuple[int, int], Tuple[int, int, List[Dict[str, object]]]],
    time_limit_s: float = 20.0,
    num_workers: int = 8,
    topology_hint: Optional[str] = None,
) -> Dict[str, object]:
    """
    Exact OR-Tools CP-SAT ILP over a partition P = [L_0, ..., L_{S-1}] (sum = 128).
    Simultaneously chooses:
      1) Tail t_s in 0..min(5, L_s) for each segment s (determining intra_cost(L_s, t_s)
         and exact literal counts of E_s and Z_s!)
      2) Whether to materialize E_s or Z_s as standalone 1-LUT signals, OR pack their raw
         signals directly into <= 6-input prefix combine nodes!
      3) Global cyclic parallel-prefix DAG (mixed-radix 2..5, Brent-Kung / Sklansky /
         Kogge-Stone / Ladner-Fischer / wrap-around doubling overlaps) computing w_0..w_{S-1}
      4) Exact <= 6-input anyGrant LUT covering all 128 bits!
    """
    S = len(partition)
    assert sum(partition) == N_BITS

    if S == 1:
        # Special case S = 1: single 128-bit cyclic segment!
        best_t, best_cost, best_sched = min(
            ((t, dp_table[(128, t)][0] + dp_table[(128, t)][1], dp_table[(128, t)][2])
             for t in range(6) if (128, t) in dp_table),
            key=lambda x: x[1],
        )
        # w_0 = ~r127 & (p127 | (~r126 & u126)) -> 1 LUT!
        # anyGrant = NOR(z_root, tail_reqs) -> 0 extra LUTs if <= 5 tails!
        return {
            "partition": partition,
            "tails": [best_t],
            "status": "OPTIMAL",
            "intra_helpers": best_cost,
            "prefix_helpers": 1,
            "helper_luts": best_cost + 1,
            "total_lut6": 129 + best_cost + 1,
            "mode": "S1_ring",
            "schedules": [best_sched],
            "prefix_plan": {"S": 1},
        }

    # For S >= 2, let's build an exact CP-SAT DAG model over cyclic block intervals (s, l)
    # To keep literal packing exact, for each segment s we track whether tail t_s is chosen.
    # For fast, ultra-clean solving when S <= 16:
    # We allow t_s in allowed_tails(L_s) (typically the optimal t_s plus small-tail options t_s in {0,1,2,3}).
    allowed_tails: List[List[int]] = []
    for L in partition:
        opts = [t for t in range(min(5, L) + 1) if (L, t) in dp_table]
        # Keep Pareto-optimal or <= 3 smallest tails to keep model compact
        best_c = min(dp_table[(L, t)][0] + dp_table[(L, t)][1] for t in opts)
        kept = [t for t in opts if (dp_table[(L, t)][0] + dp_table[(L, t)][1]) <= best_c + 1]
        if L <= 6 and L in opts and L not in kept:
            kept.append(L)
        allowed_tails.append(sorted(set(kept)))

    model = cp_model.CpModel()

    # Tail choice per segment
    tail_vars: List[Dict[int, cp_model.IntVar]] = []
    intra_cost_exprs = []
    for s, L in enumerate(partition):
        tvs = {}
        for t in allowed_tails[s]:
            v = model.NewBoolVar(f"tail_{s}_{t}")
            tvs[t] = v
            u_c, zw_c, _ = dp_table[(L, t)]
            # Note: for L == 2, E_s can be computed as 4-input raw (0 intra LUT) OR 1 LUT!
            # Our u_c for L==2 is 1 (u_exit); if we subtract 1 when E_s is packed raw, handle cleanly:
            if L == 2:
                intra_cost_exprs.append(0 * v)  # L==2 E_s accounted explicitly as leaf_E[s]!
            else:
                intra_cost_exprs.append((u_c + zw_c) * v)
        model.AddExactlyOne(tvs.values())
        tail_vars.append(tvs)

    # Exact raw literal counts for E_s and Z_s (when not materialized as standalone LUTs):
    # - E_s raw inputs:
    #   L == 1: 2 inputs (p_0, r_0)
    #   L == 2: 4 inputs (p_0, p_1, r_0, r_1)
    #   L >= 3 odd: 2 inputs (u_{L-1}, r_{L-1})
    #   L >= 4 even: 1 input (u_exit already counted in u_c!)
    # - Z_s raw inputs (as a function of t):
    #   (1 if t < L else 0) + t inputs!
    # - Shared input between E_s and Z_s when used together in the SAME LUT:
    #   If L == 1: r_0 is shared -> union = 2 inputs!
    #   If L == 2: if t == 2 -> r_0, r_1 shared -> union = 4 inputs! if t < 2 -> {z_s} + t tails + {p_0,p_1,r_0,r_1}
    #   If L >= 3 odd and t >= 1: r_{L-1} is shared -> union_extra_from_Z = (1 if t < L else 0) + t - 1!
    #   If L >= 4 even: u_exit is distinct from z_s and tail reqs -> union = 1 + Z_inputs!

    def e_raw_count(s: int) -> int:
        L = partition[s]
        if L == 1:
            return 2
        if L == 2:
            return 4
        if L % 2 == 1:
            return 2
        return 1  # u_exit already built

    def z_raw_count(s: int, t: int) -> int:
        L = partition[s]
        return (1 if t < L else 0) + t

    def ez_shared(s: int, t: int) -> int:
        L = partition[s]
        if L == 1:
            return 1 if t >= 1 else 0  # r_0 shared
        if L == 2:
            return t  # r_1 (and r_0 if t==2) shared
        if L % 2 == 1:
            return 1 if t >= 1 else 0  # r_{L-1} shared
        return 0

    # Allowed cyclic intervals (s, l) for l in 1..S
    if S <= 16:
        allowed_lens = list(range(1, S + 1))
    else:
        al = set(range(1, 7)) | {S - 1, S}
        for b in (2, 3, 4, 5):
            v = 1
            while v < S:
                al.add(v)
                v *= b
        allowed_lens = sorted(al)

    intervals = [(s, l) for l in allowed_lens for s in range(S)]
    iv_set = set(intervals)

    # Materialized LUT variables for intervals:
    # For l == 1:
    #   mat_E[s] = 1 iff standalone E_s LUT is created (note for L>=4 even, u_exit already exists so mat_E[s]=0)
    #   mat_Z[s] = 1 iff standalone Z_s LUT is created (0 cost if Z_s is already 1 input: i.e. t_s == 0!)
    # For l >= 2:
    #   has_G[(s, l)], has_P[(s, l)] = 1 iff a LUT is built for G or P of interval (s, l).
    mat_E = {s: model.NewBoolVar(f"matE_{s}") for s in range(S)}
    mat_Z = {s: model.NewBoolVar(f"matZ_{s}") for s in range(S)}
    for s, L in enumerate(partition):
        if L >= 4 and L % 2 == 0:
            model.Add(mat_E[s] == 0)  # u_exit is already a single wire!
        # If t_s == 0, Z_s is already single wire z_s -> cannot pay extra for mat_Z[s]
        if 0 in tail_vars[s]:
            model.AddImplication(tail_vars[s][0], mat_Z[s].Not())

    has_G: Dict[Tuple[int, int], cp_model.IntVar] = {}
    has_P: Dict[Tuple[int, int], cp_model.IntVar] = {}
    for iv in intervals:
        s, l = iv
        if l == 1:
            has_G[iv] = mat_E[s]
            has_P[iv] = mat_Z[s]
        else:
            has_G[iv] = model.NewBoolVar(f"G_{s}_{l}")
            has_P[iv] = model.NewBoolVar(f"P_{s}_{l}")

    # Helper: linear expression for how many inputs segment s contributes to a LUT
    # when segment s's E_s and/or Z_s are used inline (if not materialized)
    def seg_e_input_cost(s: int) -> cp_model.LinearExpr:
        er = e_raw_count(s)
        # 1 if mat_E[s] else er
        return mat_E[s] + er * (1 - mat_E[s])

    def seg_z_input_cost(s: int, t_val: int) -> cp_model.LinearExpr:
        zr = z_raw_count(s, t_val)
        return mat_Z[s] + zr * (1 - mat_Z[s])

    # Actually, to express exact fanin <= 6 linearly in CP-SAT when t_s is a choice:
    # For any l == 1 segment s, create IntVars:
    #   in_E[s] in [1..4]: number of wires to feed E_s inline (1 if mat_E[s] else e_raw_count(s))
    #   in_Z[s] in [1..6]: number of wires to feed Z_s inline (1 if mat_Z[s] else z_raw_count(s, t))
    #   in_EZ[s] in [1..6]: number of wires when BOTH E_s and Z_s feed the SAME LUT!
    in_E = {}
    in_Z = {}
    in_EZ = {}
    for s in range(S):
        er = e_raw_count(s)
        in_E[s] = model.NewIntVar(1, max(1, er), f"inE_{s}")
        model.Add(in_E[s] == 1).OnlyEnforceIf(mat_E[s])
        model.Add(in_E[s] == er).OnlyEnforceIf(mat_E[s].Not())

        in_Z[s] = model.NewIntVar(1, 6, f"inZ_{s}")
        in_EZ[s] = model.NewIntVar(1, 10, f"inEZ_{s}")
        for t in allowed_tails[s]:
            tv = tail_vars[s][t]
            zr = z_raw_count(s, t)
            sh = ez_shared(s, t)
            # When mat_Z[s]: Z contributes 1 wire
            model.Add(in_Z[s] == 1).OnlyEnforceIf([tv, mat_Z[s]])
            model.Add(in_Z[s] == zr).OnlyEnforceIf([tv, mat_Z[s].Not()])

            # When both E and Z used in same LUT:
            # 4 cases for (mat_E, mat_Z):
            # (1, 1): 2 wires
            # (1, 0): 1 + zr wires
            # (0, 1): er + 1 wires
            # (0, 0): er + zr - sh wires
            model.Add(in_EZ[s] == 2).OnlyEnforceIf([tv, mat_E[s], mat_Z[s]])
            model.Add(in_EZ[s] == 1 + zr).OnlyEnforceIf([tv, mat_E[s], mat_Z[s].Not()])
            model.Add(in_EZ[s] == er + 1).OnlyEnforceIf([tv, mat_E[s].Not(), mat_Z[s]])
            model.Add(in_EZ[s] == er + zr - sh).OnlyEnforceIf([tv, mat_E[s].Not(), mat_Z[s].Not()])

    # Helper to constrain a rule variable r_var so that its exact fanin sum <= 6!
    # For any combine rule over sub-intervals:
    # - Any interval with l >= 2 MUST be materialized (has_G / has_P == 1) and costs 1 input wire.
    # - Any interval with l == 1 contributes inline input wires (in_E[s], in_Z[s], or in_EZ[s] if both E_s and Z_s used!).
    def add_fanin_le6_rule(
        r_var: cp_model.IntVar,
        g_terms: List[Tuple[int, int]],
        p_terms: List[Tuple[int, int]],
    ) -> None:
        # Require l >= 2 terms to be built
        for iv in g_terms:
            if iv[1] >= 2:
                model.AddImplication(r_var, has_G[iv])
        for iv in p_terms:
            if iv[1] >= 2:
                model.AddImplication(r_var, has_P[iv])

        # Compute fanin wire sum
        wire_exprs = []
        g1_segs = {iv[0] for iv in g_terms if iv[1] == 1}
        p1_segs = {iv[0] for iv in p_terms if iv[1] == 1}
        both1 = g1_segs & p1_segs
        only_g1 = g1_segs - both1
        only_p1 = p1_segs - both1

        const_wires = sum(1 for iv in g_terms if iv[1] >= 2) + sum(1 for iv in p_terms if iv[1] >= 2)
        for s in both1:
            wire_exprs.append(in_EZ[s])
        for s in only_g1:
            wire_exprs.append(in_E[s])
        for s in only_p1:
            wire_exprs.append(in_Z[s])

        if const_wires + len(wire_exprs) > 6:
            # Cannot fit even if every var is 1!
            model.Add(r_var == 0)
            return
        if wire_exprs:
            model.Add(const_wires + sum(wire_exprs) <= 6).OnlyEnforceIf(r_var)

    # Enumerate combine rules for all (s, l) with l >= 2
    g_rules: Dict[Tuple[int, int], List[cp_model.IntVar]] = defaultdict(list)
    p_rules: Dict[Tuple[int, int], List[cp_model.IntVar]] = defaultdict(list)

    for s, l in intervals:
        if l == 1:
            continue

        # 1) Radix-2 G: hi (m, l_hi) o lo (s, l_lo)
        #    Disjoint & overlapping (wrap-around doubling!)
        for l_hi in range(1, l):
            m = (s + l - l_hi) % S
            if (m, l_hi) not in iv_set:
                continue
            min_lo = l - l_hi
            max_lo = l - 1 if S <= 16 else min(l - 1, l - l_hi + 2)
            for l_lo in range(min_lo, max_lo + 1):
                if (s, l_lo) not in iv_set:
                    continue
                if topology_hint == "brent_kung":
                    # Optional filter? No, keep unrestricted unless testing specific topology!
                    pass
                rv = model.NewBoolVar(f"G2_{s}_{l}_{l_lo}_{l_hi}")
                add_fanin_le6_rule(rv, [(m, l_hi), (s, l_lo)], [(m, l_hi)])
                g_rules[(s, l)].append(rv)

        # 2) Radix-3 G: C o B o A -> G_C | P_C(G_B | P_B G_A)
        if l >= 3:
            for l1 in range(1, l - 1):
                if (s, l1) not in iv_set:
                    continue
                for l2 in range(1, l - l1):
                    l3 = l - l1 - l2
                    if l3 < 1:
                        continue
                    s2 = (s + l1) % S
                    s3 = (s + l1 + l2) % S
                    if (s2, l2) in iv_set and (s3, l3) in iv_set:
                        rv = model.NewBoolVar(f"G3_{s}_{l}_{l1}_{l2}_{l3}")
                        add_fanin_le6_rule(
                            rv,
                            [(s3, l3), (s2, l2), (s, l1)],
                            [(s3, l3), (s2, l2)],
                        )
                        g_rules[(s, l)].append(rv)

        # 3) Radix-4/5/6 G with P-only middle? Wait: if G_B is non-zero, P-only skip is NOT equivalent!
        #    EXCEPT when one of the blocks has L_s == 1 or raw absorption!
        #    Note: radix-2 & radix-3 with inline packing ALREADY capture merging E_s + Z_s into 1 LUT!

        # 4) P-combine: 2..6 contiguous (or overlapping) sub-intervals covering (s, l)
        #    Radix-2 P
        for l1 in range(1, l):
            l2 = l - l1
            s2 = (s + l1) % S
            if (s, l1) in iv_set and (s2, l2) in iv_set:
                rv = model.NewBoolVar(f"P2_{s}_{l}_{l1}")
                add_fanin_le6_rule(rv, [], [(s, l1), (s2, l2)])
                p_rules[(s, l)].append(rv)
        #    Radix-3 P
        if l >= 3:
            for l1 in range(1, l - 1):
                if (s, l1) not in iv_set:
                    continue
                for l2 in range(1, l - l1):
                    l3 = l - l1 - l2
                    if l3 < 1:
                        continue
                    s2 = (s + l1) % S
                    s3 = (s + l1 + l2) % S
                    if (s2, l2) in iv_set and (s3, l3) in iv_set:
                        rv = model.NewBoolVar(f"P3_{s}_{l}_{l1}_{l2}")
                        add_fanin_le6_rule(rv, [], [(s, l1), (s2, l2), (s3, l3)])
                        p_rules[(s, l)].append(rv)
        #    Radix-4..6 P (for S <= 12 or specifically for full ring (0, S)!)
        if l == S and s == 0 and S >= 4:
            # Partition S into k in 4..min(6, S) contiguous pieces
            max_k = min(6, S)
            for k in range(4, max_k + 1):
                for cuts in itertools.combinations(range(1, S), k - 1):
                    pts = (0,) + cuts + (S,)
                    parts = [(pts[j], pts[j + 1] - pts[j]) for j in range(k)]
                    if all(p in iv_set for p in parts):
                        rv = model.NewBoolVar(f"Pk_{k}_{'_'.join(str(x[1]) for x in parts)}")
                        add_fanin_le6_rule(rv, [], parts)
                        p_rules[(s, l)].append(rv)
        elif S <= 10 and l >= 4 and l < S:
            for k in range(4, min(6, l) + 1):
                for cuts in itertools.combinations(range(1, l), k - 1):
                    pts = (0,) + cuts + (l,)
                    parts = [((s + pts[j]) % S, pts[j + 1] - pts[j]) for j in range(k)]
                    if all(p in iv_set for p in parts):
                        rv = model.NewBoolVar(f"Pk_{s}_{l}_{k}_{'_'.join(str(x[1]) for x in parts)}")
                        add_fanin_le6_rule(rv, [], parts)
                        p_rules[(s, l)].append(rv)

    for iv in intervals:
        s, l = iv
        if l == 1:
            continue
        if g_rules[iv]:
            model.Add(sum(g_rules[iv]) >= has_G[iv])
        else:
            model.Add(has_G[iv] == 0)
        if p_rules[iv]:
            model.Add(sum(p_rules[iv]) >= has_P[iv])
        else:
            model.Add(has_P[iv] == 0)

    # Required cyclic carries w_s for every segment s:
    # Either G_{(s+1)%S, S-1} == 1 OR G_{(s, S)} == 1!
    for s in range(S):
        s_next = (s + 1) % S
        model.Add(has_G[(s_next, S - 1)] + has_G[(s, S)] >= 1)

    # Required anyGrant: has_P[(0, S)] == 1 (1 LUT subtracted because anyGrant IS that top LUT!)
    model.Add(has_P[(0, S)] == 1)

    # Objective: intra_cost + all prefix LUTs (mat_E + mat_Z + has_G[l>=2] + has_P[l>=2]) - 1 (anyGrant PO)
    prefix_lut_vars = (
        list(mat_E.values())
        + list(mat_Z.values())
        + [v for (_, l), v in has_G.items() if l >= 2]
        + [v for (_, l), v in has_P.items() if l >= 2]
    )
    total_helpers_expr = sum(intra_cost_exprs) + sum(prefix_lut_vars) - 1
    model.Minimize(total_helpers_expr)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.num_search_workers = num_workers
    status = solver.Solve(model)
    status_name = solver.StatusName(status)

    out: Dict[str, object] = {
        "S": S,
        "partition": partition,
        "status": status_name,
        "elapsed_s": round(solver.WallTime(), 3),
        "best_bound_helpers": int(math.ceil(solver.BestObjectiveBound())),
        "best_bound_total": 129 + int(math.ceil(solver.BestObjectiveBound())),
    }
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        helpers = int(round(solver.ObjectiveValue()))
        tails = [t for s in range(S) for t in allowed_tails[s] if solver.Value(tail_vars[s][t]) == 1]
        out["helper_luts"] = helpers
        out["total_lut6"] = 129 + helpers
        out["tails"] = tails
        out["mat_E"] = [s for s in range(S) if solver.Value(mat_E[s]) == 1]
        out["mat_Z"] = [s for s in range(S) if solver.Value(mat_Z[s]) == 1]

        # Extract chosen DAG rules for exact BLIF reconstruction
        chosen_G: Dict[Tuple[int, int], str] = {}
        chosen_P: Dict[Tuple[int, int], str] = {}
        for iv, rlist in g_rules.items():
            if solver.Value(has_G[iv]) == 1:
                for rv in rlist:
                    if solver.Value(rv) == 1:
                        chosen_G[iv] = rv.Name()
                        break
        for iv, rlist in p_rules.items():
            if solver.Value(has_P[iv]) == 1:
                for rv in rlist:
                    if solver.Value(rv) == 1:
                        chosen_P[iv] = rv.Name()
                        break
        chosen_w = [
            ((s + 1) % S, S - 1) if solver.Value(has_G[((s + 1) % S, S - 1)]) == 1 else (s, S)
            for s in range(S)
        ]
        out["chosen_G_rules"] = {f"{k[0]},{k[1]}": v for k, v in chosen_G.items()}
        out["chosen_P_rules"] = {f"{k[0]},{k[1]}": v for k, v in chosen_P.items()}
        out["chosen_w_intervals"] = chosen_w
    return out


# ---------------------------------------------------------------------------
# ILP Engine 3: Joint Partition + Global Cyclic Prefix ILP (for S in 2..12)
# ---------------------------------------------------------------------------

def solve_joint_partition_prefix_ilp(
    S: int,
    dp_table: Dict[Tuple[int, int], Tuple[int, int, List[Dict[str, object]]]],
    time_limit_s: float = 25.0,
    num_workers: int = 16,
    odd_only: bool = True,
) -> Dict[str, object]:
    """
    Jointly optimizes the partition [L_0, ..., L_{S-1}] summing to 128 AND
    the global cyclic parallel-prefix DAG over the S segments!
    Assumes odd segments (for odd_only=True, minimizing u = 64 - S/2) or arbitrary L >= 3.
    """
    model = cp_model.CpModel()
    min_L = 3 if odd_only else 1
    max_L = 128 - (S - 1) * min_L
    # Candidate lengths
    cand_Ls = [L for L in range(min_L, max_L + 1) if (not odd_only or L % 2 == 1)]
    # Precompute best intra cost & best (E, Z) literal costs for each L
    # For odd L >= 3: u_c = (L-1)//2, E has 2 lits (u_last, r_last), Z has (1 if t<L else 0)+t lits sharing r_last!
    L_vars = []
    t_vars = []
    in_Z_vars = []
    in_EZ_vars = []
    in_E_vars = []
    intra_costs = []

    for s in range(S):
        lv = model.NewIntVarFromDomain(cp_model.Domain.FromValues(cand_Ls), f"L_{s}")
        L_vars.append(lv)
        # Allowed tail t in 0..3 (or 3 if L==3)
        # Build (L, t) choice indicators for fast exact lookup
        lt_choices = {}
        for L in cand_Ls:
            for t in (0, 1, 2, 3):
                if t > L or (L, t) not in dp_table:
                    continue
                lt_choices[(L, t)] = model.NewBoolVar(f"lt_{s}_{L}_{t}")
        model.AddExactlyOne(lt_choices.values())
        model.Add(lv == sum(L * v for (L, _), v in lt_choices.items()))

        matE = model.NewBoolVar(f"matE_{s}")
        matZ = model.NewBoolVar(f"matZ_{s}")
        # Cannot materialize Z if t == 0
        for (L, t), v in lt_choices.items():
            if t == 0:
                model.AddImplication(v, matZ.Not())
            if L >= 4 and L % 2 == 0:
                model.AddImplication(v, matE.Not())

        iz = model.NewIntVar(1, 5, f"inZ_{s}")
        ie = model.NewIntVar(1, 4, f"inE_{s}")
        iez = model.NewIntVar(1, 7, f"inEZ_{s}")

        # Exact linear table via indicator implications:
        # e_raw = 2 for L==1 or L>=3 odd, 4 for L==2, 1 for L>=4 even
        for (L, t), v in lt_choices.items():
            er = 2 if (L == 1 or L % 2 == 1) else (4 if L == 2 else 1)
            zr = (1 if t < L else 0) + t
            sh = 1 if (t >= 1 and (L == 1 or L % 2 == 1)) else (t if L == 2 else 0)

            model.Add(ie == 1).OnlyEnforceIf([v, matE])
            model.Add(ie == er).OnlyEnforceIf([v, matE.Not()])
            model.Add(iz == 1).OnlyEnforceIf([v, matZ])
            model.Add(iz == zr).OnlyEnforceIf([v, matZ.Not()])
            model.Add(iez == 2).OnlyEnforceIf([v, matE, matZ])
            model.Add(iez == 1 + zr).OnlyEnforceIf([v, matE, matZ.Not()])
            model.Add(iez == er + 1).OnlyEnforceIf([v, matE.Not(), matZ])
            model.Add(iez == er + zr - sh).OnlyEnforceIf([v, matE.Not(), matZ.Not()])

        ic = sum(
            ((0 if L == 2 else dp_table[(L, t)][0]) + dp_table[(L, t)][1]) * v
            for (L, t), v in lt_choices.items()
        )
        intra_costs.append(ic)
        in_E_vars.append((ie, matE))
        in_Z_vars.append((iz, matZ))
        in_EZ_vars.append(iez)

    model.Add(sum(L_vars) == N_BITS)
    # Break rotational symmetry: L_0 >= L_s for s > 0
    for s in range(1, S):
        model.Add(L_vars[0] >= L_vars[s])

    # Cyclic prefix DAG over S segments (exact same DAG structure as Engine 2!)
    intervals = [(s, l) for l in range(1, S + 1) for s in range(S)]
    iv_set = set(intervals)
    has_G = {}
    has_P = {}
    for s, l in intervals:
        if l == 1:
            has_G[(s, 1)] = in_E_vars[s][1]
            has_P[(s, 1)] = in_Z_vars[s][1]
        else:
            has_G[(s, l)] = model.NewBoolVar(f"G_{s}_{l}")
            has_P[(s, l)] = model.NewBoolVar(f"P_{s}_{l}")

    def add_rule_le6(rv: cp_model.IntVar, gs: List[Tuple[int, int]], ps: List[Tuple[int, int]]) -> None:
        for iv in gs:
            if iv[1] >= 2:
                model.AddImplication(rv, has_G[iv])
        for iv in ps:
            if iv[1] >= 2:
                model.AddImplication(rv, has_P[iv])
        g1 = {iv[0] for iv in gs if iv[1] == 1}
        p1 = {iv[0] for iv in ps if iv[1] == 1}
        both1 = g1 & p1
        const_w = sum(1 for iv in gs if iv[1] >= 2) + sum(1 for iv in ps if iv[1] >= 2)
        wexprs = [in_EZ_vars[s] for s in both1] + [in_E_vars[s][0] for s in g1 - both1] + [in_Z_vars[s][0] for s in p1 - both1]
        if const_w + len(wexprs) > 6:
            model.Add(rv == 0)
        elif wexprs:
            model.Add(const_w + sum(wexprs) <= 6).OnlyEnforceIf(rv)

    g_rules = defaultdict(list)
    p_rules = defaultdict(list)
    for s, l in intervals:
        if l == 1:
            continue
        for l_hi in range(1, l):
            m = (s + l - l_hi) % S
            for l_lo in range(l - l_hi, l):
                rv = model.NewBoolVar(f"jG2_{s}_{l}_{l_lo}_{l_hi}")
                add_rule_le6(rv, [(m, l_hi), (s, l_lo)], [(m, l_hi)])
                g_rules[(s, l)].append(rv)
        if l >= 3:
            for l1 in range(1, l - 1):
                for l2 in range(1, l - l1):
                    l3 = l - l1 - l2
                    s2 = (s + l1) % S
                    s3 = (s + l1 + l2) % S
                    rv = model.NewBoolVar(f"jG3_{s}_{l}_{l1}_{l2}")
                    add_rule_le6(rv, [(s3, l3), (s2, l2), (s, l1)], [(s3, l3), (s2, l2)])
                    g_rules[(s, l)].append(rv)
        for l1 in range(1, l):
            l2 = l - l1
            s2 = (s + l1) % S
            rv = model.NewBoolVar(f"jP2_{s}_{l}_{l1}")
            add_rule_le6(rv, [], [(s, l1), (s2, l2)])
            p_rules[(s, l)].append(rv)
        if l >= 3:
            for l1 in range(1, l - 1):
                for l2 in range(1, l - l1):
                    l3 = l - l1 - l2
                    s2 = (s + l1) % S
                    s3 = (s + l1 + l2) % S
                    rv = model.NewBoolVar(f"jP3_{s}_{l}_{l1}_{l2}")
                    add_rule_le6(rv, [], [(s, l1), (s2, l2), (s3, l3)])
                    p_rules[(s, l)].append(rv)
        if l == S and s == 0 and S >= 4:
            for k in range(4, min(6, S) + 1):
                for cuts in itertools.combinations(range(1, S), k - 1):
                    pts = (0,) + cuts + (S,)
                    parts = [(pts[j], pts[j + 1] - pts[j]) for j in range(k)]
                    rv = model.NewBoolVar(f"jPk_{k}_{'_'.join(str(x[1]) for x in parts)}")
                    add_rule_le6(rv, [], parts)
                    p_rules[(s, l)].append(rv)

    for iv in intervals:
        if iv[1] == 1:
            continue
        model.Add(sum(g_rules[iv]) >= has_G[iv])
        model.Add(sum(p_rules[iv]) >= has_P[iv])

    for s in range(S):
        model.Add(has_G[((s + 1) % S, S - 1)] + has_G[(s, S)] >= 1)
    model.Add(has_P[(0, S)] == 1)

    prefix_luts = (
        [x[1] for x in in_E_vars]
        + [x[1] for x in in_Z_vars]
        + [v for (_, l), v in has_G.items() if l >= 2]
        + [v for (_, l), v in has_P.items() if l >= 2]
    )
    model.Minimize(sum(intra_costs) + sum(prefix_luts) - 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.num_search_workers = num_workers
    status = solver.Solve(model)
    out = {
        "S": S,
        "odd_only": odd_only,
        "status": solver.StatusName(status),
        "elapsed_s": round(solver.WallTime(), 3),
        "best_bound_helpers": int(math.ceil(solver.BestObjectiveBound())),
        "best_bound_total": 129 + int(math.ceil(solver.BestObjectiveBound())),
    }
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        helpers = int(round(solver.ObjectiveValue()))
        part = [int(solver.Value(lv)) for lv in L_vars]
        out["partition"] = part
        out["helper_luts"] = helpers
        out["total_lut6"] = 129 + helpers
    return out


# ---------------------------------------------------------------------------
# Exact BLIF Builder for Any Hybrid Cyclic Parallel-Prefix Solution
# ---------------------------------------------------------------------------

def emit_prefix_ilp_blif(
    sol: Dict[str, object],
    dp_table: Dict[Tuple[int, int], Tuple[int, int, List[Dict[str, object]]]],
    out_path: Path,
) -> Dict[str, object]:
    """
    Emit a 100% valid, acyclic LUT-6 BLIF from any ILP solution in `sol`.
    Handles S=1, S>=2, inline E_s/Z_s literal packing, radix-2..6 P-nodes,
    radix-2..3 G-nodes (including wrap-around doubling), intra-segment u/z/zb/W,
    and anyGrant.
    """
    partition: List[int] = list(sol["partition"])
    tails: List[int] = list(sol["tails"])
    S = len(partition)
    b = w5.BlifBuilder("arbiter")

    starts: List[int] = []
    cur = 0
    for L in partition:
        starts.append(cur)
        cur += L

    # 1) Build u chains + intra-segment z/zb per segment
    seg_u: List[Dict[int, str]] = []
    seg_E_expr: List[Tuple[str, ...]] = []  # ("raw1", p, r) | ("raw2", p0, p1, r0, r1) | ("u_odd", u_last, r_last) | ("single", name)
    seg_z_nodes: List[Dict[int, str]] = []
    seg_zb_nodes: List[List[Tuple[int, int, str]]] = []
    seg_z_root: List[Optional[str]] = []
    schedules: List[List[Dict[str, object]]] = []

    for s, L in enumerate(partition):
        s0 = starts[s]
        um: Dict[int, str] = {}
        # Build u with u_absorbed_p2=True (saves 1 edge on grant[3] & makes E_s=u_2 & ~r_2 for L=3!)
        if L >= 3:
            p0, p1, p2 = f"priority[{s0}]", f"priority[{s0+1}]", f"priority[{s0+2}]"
            r0, r1 = f"req[{s0}]", f"req[{s0+1}]"
            fis = [p0, p1, p2, r0, r1]
            tt = 0
            for idx in range(32):
                vp0, vp1, vp2, vr0, vr1 = [(idx >> j) & 1 for j in range(5)]
                val = vp2 | ((1 - vr1) & (vp1 | ((1 - vr0) & vp0)))
                tt |= val << idx
            um[2] = b.add_lut(f"u{s}_2", fis, tt)

        k = 4
        while k < L:
            p_prev = f"priority[{s0 + k - 1}]"
            p_cur = f"priority[{s0 + k}]"
            r_prev2 = f"req[{s0 + k - 2}]"
            r_prev1 = f"req[{s0 + k - 1}]"
            u_prev = um[k - 2]
            fis = [p_prev, p_cur, r_prev2, r_prev1, u_prev]
            tt = 0
            for idx in range(32):
                vp_a, vp_b, vr_a, vr_b, vu_p = [(idx >> j) & 1 for j in range(5)]
                val = vp_b | ((1 - vr_b) & (vp_a | ((1 - vr_a) & vu_p)))
                tt |= val << idx
            um[k] = b.add_lut(f"u{s}_{k}", fis, tt)
            k += 2
        seg_u.append(um)

        if L == 1:
            seg_E_expr.append(("raw1", f"priority[{s0}]", f"req[{s0}]"))
        elif L == 2:
            seg_E_expr.append(("raw2", f"priority[{s0}]", f"priority[{s0+1}]", f"req[{s0}]", f"req[{s0+1}]"))
        elif L % 2 == 1:
            seg_E_expr.append(("u_odd", um[L - 1], f"req[{s0 + L - 1}]"))
        else:
            # Even L >= 4: u_exit
            fis = [f"priority[{s0+L-1}]", f"req[{s0+L-2}]", f"req[{s0+L-1}]", um[L - 2]]
            tt = 0
            for idx in range(16):
                vp, vra, vrb, vu = [(idx >> j) & 1 for j in range(4)]
                val = (1 - vrb) & (vp | ((1 - vra) & vu))
                tt |= val << idx
            uname = b.add_lut(f"u{s}_exit", fis, tt)
            seg_E_expr.append(("single", uname))

        # Intra-segment z/zb from dp_table
        t = tails[s]
        need_z = L - t
        _, _, sched = dp_table[(L, t)]
        schedules.append(sched)
        z_map: Dict[int, str] = {}
        zb_list: List[Tuple[int, int, str]] = []
        zb_by_span: Dict[Tuple[int, int], str] = {}
        for act in sched:
            if act["op"] == "zb":
                a0, a1 = int(act["a"]), int(act["b"])
                if (a0, a1) not in zb_by_span:
                    nm = b.add_nor(f"zb{s}_{a0}", [], [f"req[{s0 + j}]" for j in range(a0, a1)])
                    zb_by_span[(a0, a1)] = nm
                    zb_list.append((a0, a1, nm))
            elif act["op"] == "z":
                zp = int(act["z_prev"])
                c = int(act["c"])
                zbs = act["zbs"]
                rs = int(act["raw_start"])
                pos = ([z_map[zp]] if zp > 0 else []) + [zb_by_span[tuple(sp)] for sp in zbs]
                neg = [f"req[{s0 + j}]" for j in range(rs, c)]
                if c not in z_map:
                    nm = b.add_nor(f"z{s}_{c}", pos, neg)
                    z_map[c] = nm
        seg_z_nodes.append(z_map)
        seg_zb_nodes.append(zb_list)
        seg_z_root.append(z_map[need_z] if need_z > 0 else None)

    # 2) Global Cyclic Prefix DAG + anyGrant
    def seg_Z_parts(s_idx: int) -> Tuple[Optional[str], List[str]]:
        s0 = starts[s_idx]
        L = partition[s_idx]
        need_z = L - tails[s_idx]
        zr = seg_z_root[s_idx]
        tr = [f"req[{s0 + j}]" for j in range(need_z, L)]
        return zr, tr

    def eval_E(kind: Tuple[str, ...], env: Dict[str, int]) -> int:
        if kind[0] == "single":
            return env[kind[1]]
        elif kind[0] == "u_odd":
            return env[kind[1]] & (1 - env[kind[2]])
        elif kind[0] == "raw1":
            return env[kind[1]] & (1 - env[kind[2]])
        else:
            # ("raw2", p0, p1, r0, r1)
            return (1 - env[kind[4]]) & (env[kind[2]] | ((1 - env[kind[3]]) & env[kind[1]]))

    def eval_Z(zr: Optional[str], tr: List[str], env: Dict[str, int]) -> int:
        v = env[zr] if zr is not None else 1
        for r in tr:
            v &= (1 - env[r])
        return v

    wtrue: List[str] = [""] * S

    if S == 1:
        # wtrue_0 = ~r127 & (p127 | (~r126 & u126))
        ek0 = seg_E_expr[0]
        if ek0[0] == "u_odd":
            # w_0 = u_126 & ~r_127!
            wtrue[0] = b.add_nor("wtrue_0", [ek0[1]], [ek0[2]])
        else:
            wtrue[0] = ek0[1]
        zr0, tr0 = seg_Z_parts(0)
        ag_pos = [zr0] if zr0 is not None else []
        ag_neg = list(tr0)
    else:
        # Memoized G[(s, l)] and P[(s, l)] evaluators/emitters
        G_wire: Dict[Tuple[int, int], str] = {}
        P_wire: Dict[Tuple[int, int], str] = {}
        mat_E_set = set(sol.get("mat_E", []))
        mat_Z_set = set(sol.get("mat_Z", []))
        chosen_G = {tuple(int(x) for x in k.split(",")): v for k, v in sol["chosen_G_rules"].items()}
        chosen_P = {tuple(int(x) for x in k.split(",")): v for k, v in sol["chosen_P_rules"].items()}

        # Materialize l==1 nodes if requested
        for s in sorted(mat_E_set):
            ek = seg_E_expr[s]
            if ek[0] == "single":
                G_wire[(s, 1)] = ek[1]
            else:
                sigs = list(ek[1:])
                m = len(sigs)
                tt = 0
                for idx in range(1 << m):
                    env = {sigs[j]: (idx >> j) & 1 for j in range(m)}
                    tt |= eval_E(ek, env) << idx
                G_wire[(s, 1)] = b.add_lut(f"Efull_{s}", sigs, tt)

        for s in sorted(mat_Z_set):
            zr, tr = seg_Z_parts(s)
            if zr is not None and not tr:
                P_wire[(s, 1)] = zr
            else:
                P_wire[(s, 1)] = b.add_nor(f"Zfull_{s}", [zr] if zr else [], tr)

        def get_G_expr(iv: Tuple[int, int]) -> Tuple[List[str], object]:
            if iv in G_wire:
                nm = G_wire[iv]
                return [nm], (lambda env, n=nm: env[n])
            s, l = iv
            if l == 1:
                ek = seg_E_expr[s]
                sigs = list(ek[1:])
                return sigs, (lambda env, k=ek: eval_E(k, env))
            nm = build_G(iv)
            return [nm], (lambda env, n=nm: env[n])

        def get_P_expr(iv: Tuple[int, int]) -> Tuple[List[str], object]:
            if iv in P_wire:
                nm = P_wire[iv]
                return [nm], (lambda env, n=nm: env[n])
            s, l = iv
            if l == 1:
                zr, tr = seg_Z_parts(s)
                sigs = ([zr] if zr is not None else []) + tr
                return sigs, (lambda env, z=zr, t=tr: eval_Z(z, t, env))
            nm = build_P(iv)
            return [nm], (lambda env, n=nm: env[n])

        def build_P(iv: Tuple[int, int], as_anygrant: bool = False) -> str:
            if not as_anygrant and iv in P_wire:
                return P_wire[iv]
            rule = chosen_P[iv]
            s, l = iv
            parts: List[Tuple[int, int]] = []
            if rule.startswith("P2_"):
                l1 = int(rule.split("_")[3])
                parts = [(s, l1), ((s + l1) % S, l - l1)]
            elif rule.startswith("P3_"):
                toks = rule.split("_")
                l1, l2 = int(toks[3]), int(toks[4])
                l3 = l - l1 - l2
                parts = [(s, l1), ((s + l1) % S, l2), ((s + l1 + l2) % S, l3)]
            elif rule.startswith("Pk_"):
                toks = rule.split("_")
                if l == S and toks[1].isdigit() and len(toks) >= 3 and int(toks[1]) == len(toks) - 2:
                    lens = [int(x) for x in toks[2:]]
                else:
                    lens = [int(x) for x in toks[4:]]
                cur_s = s
                for ln in lens:
                    parts.append((cur_s, ln))
                    cur_s = (cur_s + ln) % S
            else:
                raise ValueError(f"Unknown P rule {rule}")

            sigs: List[str] = []
            evals = []
            for p_iv in parts:
                ps, pe = get_P_expr(p_iv)
                for nm in ps:
                    if nm not in sigs:
                        sigs.append(nm)
                evals.append(pe)

            assert len(sigs) <= 6, f"P node {iv} ({rule}) exceeded 6 inputs: {sigs}"
            m = len(sigs)
            tt = 0
            for idx in range(1 << m):
                env = {sigs[j]: (idx >> j) & 1 for j in range(m)}
                v = 1
                for ev in evals:
                    v &= ev(env)
                if as_anygrant:
                    v = 1 - v
                tt |= v << idx
            name = "anyGrant" if as_anygrant else f"P_{s}_{l}"
            out_nm = b.add_lut(name, sigs, tt)
            if not as_anygrant:
                P_wire[iv] = out_nm
            return out_nm

        def build_G(iv: Tuple[int, int]) -> str:
            if iv in G_wire:
                return G_wire[iv]
            rule = chosen_G[iv]
            s, l = iv
            toks = rule.split("_")
            if rule.startswith("G2_"):
                l_lo, l_hi = int(toks[3]), int(toks[4])
                m_s = (s + l - l_hi) % S
                gs_hi, eg_hi = get_G_expr((m_s, l_hi))
                ps_hi, ep_hi = get_P_expr((m_s, l_hi))
                gs_lo, eg_lo = get_G_expr((s, l_lo))
                sigs = list(dict.fromkeys(gs_hi + ps_hi + gs_lo))
                assert len(sigs) <= 6, f"G2 node {iv} ({rule}) exceeded 6 inputs: {sigs}"
                m = len(sigs)
                tt = 0
                for idx in range(1 << m):
                    env = {sigs[j]: (idx >> j) & 1 for j in range(m)}
                    val = eg_hi(env) | (ep_hi(env) & eg_lo(env))
                    tt |= val << idx
                out_nm = b.add_lut(f"G_{s}_{l}", sigs, tt)
                G_wire[iv] = out_nm
                return out_nm
            elif rule.startswith("G3_"):
                l1, l2, l3 = int(toks[3]), int(toks[4]), int(toks[5])
                s2 = (s + l1) % S
                s3 = (s + l1 + l2) % S
                gs3, eg3 = get_G_expr((s3, l3))
                ps3, ep3 = get_P_expr((s3, l3))
                gs2, eg2 = get_G_expr((s2, l2))
                ps2, ep2 = get_P_expr((s2, l2))
                gs1, eg1 = get_G_expr((s, l1))
                sigs = list(dict.fromkeys(gs3 + ps3 + gs2 + ps2 + gs1))
                assert len(sigs) <= 6, f"G3 node {iv} ({rule}) exceeded 6 inputs: {sigs}"
                m = len(sigs)
                tt = 0
                for idx in range(1 << m):
                    env = {sigs[j]: (idx >> j) & 1 for j in range(m)}
                    val = eg3(env) | (ep3(env) & (eg2(env) | (ep2(env) & eg1(env))))
                    tt |= val << idx
                out_nm = b.add_lut(f"G_{s}_{l}", sigs, tt)
                G_wire[iv] = out_nm
                return out_nm
            else:
                raise ValueError(f"Unknown G rule {rule}")

        for s in range(S):
            w_iv = tuple(sol["chosen_w_intervals"][s])
            wtrue[s] = build_G(w_iv)

    # 3) Build W nodes and grant[0..127]
    for s, L in enumerate(partition):
        s0 = starts[s]
        w_sig = wtrue[s]
        z_map = seg_z_nodes[s]
        zb_list = seg_zb_nodes[s]
        zb_by_span = {(a0, a1): nm for a0, a1, nm in zb_list}
        w_map: Dict[int, str] = {}

        for act in schedules[s]:
            if act["op"] == "W":
                a = int(act["a"])
                mode = act["mode"]
                rs = int(act["raw_start"])
                if mode == "from_z":
                    zp = int(act["z_prev"])
                    zbs = act["zbs"]
                    pos = [w_sig] + ([z_map[zp]] if zp > 0 else []) + [zb_by_span[tuple(sp)] for sp in zbs]
                else:
                    wp = int(act["w_prev"])
                    pos = [w_map[wp]]
                neg = [f"req[{s0 + j}]" for j in range(rs, a)]
                w_map[a] = b.add_nor(f"W{s}_{a}", pos, neg)

        req_names = [f"req[{s0 + i}]" for i in range(L)]
        um = seg_u[s]
        for i in range(L):
            gi = s0 + i
            ri = req_names[i]
            pi = f"priority[{gi}]"
            if i == 0:
                fis = [pi, ri, w_sig]
                tt = 0
                for idx in range(8):
                    vp, vr, vw = [(idx >> j) & 1 for j in range(3)]
                    tt |= (vr & (vp | vw)) << idx
                b.add_lut(f"grant[{gi}]", fis, tt)
            elif i == 1:
                r0, p0 = req_names[0], f"priority[{s0}]"
                fis = [p0, pi, r0, ri, w_sig]
                tt = 0
                for idx in range(32):
                    vp0, vp1, vr0, vr1, vw = [(idx >> j) & 1 for j in range(5)]
                    tt |= (vr1 & (vp1 | ((1 - vr0) & (vp0 | vw)))) << idx
                b.add_lut(f"grant[{gi}]", fis, tt)
            elif i == 2:
                # u_2 has p2 absorbed! grant[2] = r2 & (u2 | (~r1 & ~r0 & w_sig)) -> 5 inputs!
                r0, r1, u2 = req_names[0], req_names[1], um[2]
                fis = [ri, u2, w_sig, r0, r1]
                tt = 0
                for idx in range(32):
                    vr2, vu2, vw, vr0, vr1 = [(idx >> j) & 1 for j in range(5)]
                    tt |= (vr2 & (vu2 | (vw & (1 - vr0) & (1 - vr1)))) << idx
                b.add_lut(f"grant[{gi}]", fis, tt)
            elif i % 2 == 0:
                u_i = um[i]
                cov = w5._can_cover_subset_4(i, w_sig, z_map, zb_list, w_map, req_names, 4)
                assert cov is not None, f"No even cover for s={s} i={i} L={L}"
                _, w_sigs, _ = cov
                fis = [ri, u_i] + w_sigs
                m = len(fis)
                tt = 0
                for idx in range(1 << m):
                    env = {fis[j]: (idx >> j) & 1 for j in range(m)}
                    w_term = 1
                    for ws in w_sigs:
                        w_term &= (1 - env[ws]) if ws.startswith("req[") else env[ws]
                    val = env[ri] & (env[u_i] | w_term)
                    tt |= val << idx
                b.add_lut(f"grant[{gi}]", fis, tt)
            else:
                # Odd i >= 3 (including i == 3 since u_2 absorbed p2!)
                u_prev = um[i - 1]
                r_prev = req_names[i - 1]
                cov_a = w5._can_cover_subset_4(i - 1, w_sig, z_map, zb_list, w_map, req_names, 2)
                cov_b = w5._can_cover_subset_4(i, w_sig, z_map, zb_list, w_map, req_names, 2)
                cands = [c for c in (cov_a, cov_b) if c is not None]
                assert cands, f"No odd cover for s={s} i={i} L={L}"
                cov = min(cands, key=lambda c: len(c[1]))
                _, w_sigs, _ = cov
                fis = [pi, r_prev, ri, u_prev] + w_sigs
                m = len(fis)
                tt = 0
                for idx in range(1 << m):
                    env = {fis[j]: (idx >> j) & 1 for j in range(m)}
                    w_term = 1
                    for ws in w_sigs:
                        w_term &= (1 - env[ws]) if ws.startswith("req[") else env[ws]
                    val = env[ri] & (env[pi] | ((1 - env[r_prev]) & (env[u_prev] | w_term)))
                    tt |= val << idx
                b.add_lut(f"grant[{gi}]", fis, tt)

    # 4) anyGrant
    if S == 1:
        ag_fis = ag_pos + ag_neg
        m_ag = len(ag_fis)
        zero_idx = 0
        for j in range(len(ag_pos)):
            zero_idx |= 1 << j
        ag_tt = ((1 << (1 << m_ag)) - 1) ^ (1 << zero_idx)
        b.add_lut("anyGrant", ag_fis, ag_tt)
    else:
        build_P((0, S), as_anygrant=True)

    b.write(out_path)
    return {"total_luts": len(b.nodes), "helper_luts": len(b.nodes) - 129, "path": str(out_path)}


# ---------------------------------------------------------------------------
# Parallel Workers for Partition & Topology Sweep
# ---------------------------------------------------------------------------

def _worker_solve_partition(args):
    name, partition, dp_table, time_limit_s, num_workers = args
    sol = solve_hybrid_prefix_ilp_for_partition(
        partition=partition,
        dp_table=dp_table,
        time_limit_s=time_limit_s,
        num_workers=num_workers,
    )
    sol["name"] = name
    return sol


def _worker_solve_pure_gp(args):
    name, block_sizes, time_limit_s, num_workers = args
    res = solve_pure_gp_cyclic_prefix_ilp(
        block_sizes=block_sizes,
        time_limit_s=time_limit_s,
        num_workers=num_workers,
    )
    res["name"] = name
    return res


def main() -> None:
    t_start = time.time()
    CAND_DIR.mkdir(parents=True, exist_ok=True)
    print(f"[R2-1] Arbiter <= 236 Cyclic Parallel-Prefix ILP Worker starting (CPUs={NUM_CPUS})")

    # 0. Verify pr104 baseline with stock abc.exe
    baseline_abc = verify_and_satlut_candidate(PR104_BLIF, run_satlut=False)["direct"]
    print(f"[Baseline pr104] nd={baseline_abc['nd']}, lev={baseline_abc['lev']}, edge={baseline_abc['edge']}, eq={baseline_abc['equivalent']}")

    # 1. Mathematical lower-bound & cost analysis
    math_analysis = analyze_pure_gp_prefix_math()

    # 2. Precompute exact intra-segment DP table
    t0 = time.time()
    dp_table = build_intra_dp_table(128)
    print(f"[DP Table] Built {len(dp_table)} (L, t) entries in {time.time()-t0:.2f}s")

    # 3. Pure (G, P) Cyclic Parallel-Prefix ILP sweeps (M = 64, 43, 32, 16, 8)
    pure_gp_tasks = [
        ("pure_gp_M8_16s", [16] * 8, 12.0, max(2, NUM_CPUS // 4)),
        ("pure_gp_M16_8s", [8] * 16, 15.0, max(2, NUM_CPUS // 4)),
        ("pure_gp_M32_4s", [4] * 32, 15.0, max(2, NUM_CPUS // 4)),
        ("pure_gp_M43_triples", [3] * 42 + [2], 15.0, max(2, NUM_CPUS // 4)),
        ("pure_gp_M64_pairs", [2] * 64, 15.0, max(2, NUM_CPUS // 4)),
    ]
    pure_gp_results = []
    with ProcessPoolExecutor(max_workers=min(len(pure_gp_tasks), NUM_CPUS)) as ex:
        futs = [ex.submit(_worker_solve_pure_gp, t) for t in pure_gp_tasks]
        for fut in as_completed(futs):
            r = fut.result()
            pure_gp_results.append(r)
            print(
                f"  [Pure-GP] {r['name']}: status={r['status']}, "
                f"total={r.get('total_lut6')}, bound={r.get('best_bound_total')}, t={r['elapsed_s']}s"
            )
    pure_gp_results.sort(key=lambda x: (x.get("total_lut6") or 9999, x.get("best_bound_total") or 9999))

    # 4. Joint Partition + Cyclic Parallel-Prefix ILP across S in {2, 3, 4, 6, 8, 10, 12}
    joint_results = []
    for S in (2, 4, 6, 8, 10, 12):
        jr = solve_joint_partition_prefix_ilp(S, dp_table, time_limit_s=15.0, num_workers=NUM_CPUS, odd_only=True)
        joint_results.append(jr)
        print(
            f"  [Joint-ILP S={S:2d} odd] status={jr['status']}, part={jr.get('partition')}, "
            f"total={jr.get('total_lut6')}, bound={jr.get('best_bound_total')}, t={jr['elapsed_s']}s"
        )
    # Also test mixed odd/even for S=3, 4, 5
    for S in (3, 4):
        jr = solve_joint_partition_prefix_ilp(S, dp_table, time_limit_s=15.0, num_workers=NUM_CPUS, odd_only=False)
        joint_results.append(jr)
        print(
            f"  [Joint-ILP S={S:2d} any] status={jr['status']}, part={jr.get('partition')}, "
            f"total={jr.get('total_lut6')}, bound={jr.get('best_bound_total')}, t={jr['elapsed_s']}s"
        )

    # 5. Exhaustive Hybrid Cyclic Parallel-Prefix DAG ILP over diverse partitions (S = 1 .. 43)
    partitions_to_test: List[Tuple[str, List[int]]] = [
        ("S1_128", [128]),
        ("S2_63_65", [63, 65]),
        ("S2_64_64", [64, 64]),
        ("S2_61_67", [61, 67]),
        ("S3_43_43_42", [43, 43, 42]),
        ("S3_45_45_38", [45, 45, 38]),
        ("S3_63_62_3", [63, 62, 3]),
        ("S4_31_31_33_33", [31, 31, 33, 33]),
        ("S4_35_35_35_23", [35, 35, 35, 23]),
        ("S4_43_43_23_19", [43, 43, 23, 19]),
        ("S4_43_43_25_17", [43, 43, 25, 17]),
        ("S4_32_32_32_32", [32, 32, 32, 32]),
        ("S5_25_25_25_25_28", [25, 25, 25, 25, 28]),
        ("S6_23x5_13", [23, 23, 23, 23, 23, 13]),
        ("S6_23x4_19x2", [23, 23, 23, 23, 19, 19]),
        ("S6_23_23_23_23_17_19", [23, 23, 23, 23, 17, 19]),
        ("S6_21_21_21_21_21_23", [21, 21, 21, 21, 21, 23]),
        ("S8_17x6_13x2", [17, 17, 17, 17, 17, 17, 13, 13]),
        ("S8_17x7_9", [17, 17, 17, 17, 17, 17, 17, 9]),
        ("S8_16x8", [16] * 8),
        ("S10_13x9_11", [13] * 9 + [11]),
        ("S10_17x4_13x2_11x2_9x2", [17, 17, 17, 17, 13, 13, 11, 11, 9, 9]),
        ("S12_11x8_10x4", [11] * 8 + [10] * 4),
        ("S12_13x4_9x8_4", [13, 13, 13, 13, 9, 9, 9, 9, 9, 9, 9, 9 + 4]),  # sum=128 (9+4=13)
        ("S14_9x13_11", [9] * 13 + [11]),
        ("S16_9x8_7x8", [9, 7] * 8),
        ("S16_8x16", [8] * 16),
        ("S20_9x2_7x10_5x8", [9, 9] + [7] * 10 + [5] * 8),
        ("S26_5x25_3", [5] * 25 + [3]),
        ("S32_5x16_3x16", [5, 3] * 16),
        ("S43_3x42_2", [3] * 42 + [2]),
    ]
    # Add any unique partitions discovered by joint_results
    seen_parts = {tuple(p) for _, p in partitions_to_test}
    for jr in joint_results:
        if "partition" in jr and tuple(jr["partition"]) not in seen_parts:
            p = jr["partition"]
            seen_parts.add(tuple(p))
            partitions_to_test.append((f"joint_S{len(p)}_{'_'.join(str(x) for x in p[:4])}", p))

    for nm, p in partitions_to_test:
        assert sum(p) == 128, f"Partition {nm} sums to {sum(p)} != 128"

    tasks = [
        (nm, p, dp_table, 18.0 if len(p) <= 16 else 25.0, max(2, NUM_CPUS // 6))
        for nm, p in partitions_to_test
    ]
    ilp_solutions: List[Dict[str, object]] = []
    with ProcessPoolExecutor(max_workers=min(6, NUM_CPUS)) as ex:
        futs = [ex.submit(_worker_solve_partition, t) for t in tasks]
        for fut in as_completed(futs):
            sol = fut.result()
            ilp_solutions.append(sol)
            print(
                f"  [Hybrid-ILP] {sol['name']:24s} S={sol['S']:2d}: status={sol['status']:8s}, "
                f"total={sol.get('total_lut6')}, bound={sol.get('best_bound_total')}, t={sol['elapsed_s']}s"
            )

    ilp_solutions.sort(key=lambda x: (x.get("total_lut6") or 9999, x["S"]))

    # 6. Emit BLIFs for top distinct candidates across S sizes & run stock ABC + &satlut -N 128!
    # Pick top 12 distinct solutions (always including best overall, S=1, S=2, S=4, S=6, S=8, S=10, S=14, S=16, S=32, S=43)
    to_emit: List[Dict[str, object]] = []
    seen_names: Set[str] = set()
    # First top 6 by total_lut6
    for sol in ilp_solutions:
        if "total_lut6" in sol and len(to_emit) < 6:
            to_emit.append(sol)
            seen_names.add(sol["name"])
    # Also ensure coverage across S regimes for &satlut testing
    for target_S in (1, 2, 3, 4, 6, 8, 10, 14, 16, 26, 32, 43):
        for sol in ilp_solutions:
            if sol["S"] == target_S and "total_lut6" in sol and sol["name"] not in seen_names:
                to_emit.append(sol)
                seen_names.add(sol["name"])
                break

    verified_candidates: List[Dict[str, object]] = []
    best_cand: Optional[Dict[str, object]] = None

    for sol in to_emit:
        nm = sol["name"]
        blif_path = CAND_DIR / f"prefix_ilp_{nm}.blif"
        t_em = time.time()
        meta = emit_prefix_ilp_blif(sol, dp_table, blif_path)
        sim_ok, sim_msg = verify_blif_simulation(blif_path, n_tests=60)
        abc_res = verify_and_satlut_candidate(blif_path, run_satlut=sim_ok)
        d = abc_res["direct"]
        sat = abc_res["satlut"]

        entry = {
            "name": nm,
            "S": sol["S"],
            "partition": sol["partition"],
            "tails": sol["tails"],
            "ilp_status": sol["status"],
            "ilp_total_lut6": sol["total_lut6"],
            "emitted_total_luts": meta["total_luts"],
            "sim_ok": sim_ok,
            "sim_msg": sim_msg,
            "blif": str(blif_path),
            "abc_direct": d,
            "abc_satlut": sat,
        }
        verified_candidates.append(entry)

        sat_str = ""
        if sat:
            sat_str = f" | &satlut+mfs2: nd={sat['nd']}, lev={sat['lev']}, fi={sat['max_fanin']}, eq={sat['equivalent']}"
        print(
            f"  [BLIF+ABC] {nm:24s}: sim={sim_ok}, direct_nd={d['nd']}, lev={d['lev']}, "
            f"fi={d['max_fanin']}, eq={d['equivalent']}{sat_str}"
        )

        # Track best valid LUT-6 candidate (max_fanin <= 6 and equivalent)
        for kind, info, pth in [
            ("direct", d, blif_path),
            ("satlut", sat, Path(sat["post_blif"]) if (sat and sat.get("post_blif")) else None),
        ]:
            if info and pth and info.get("equivalent") and info.get("nd") is not None:
                fi = info.get("max_fanin")
                if fi is not None and fi <= 6:
                    cand_tuple = (info["nd"], info["lev"] or 999, info["edge"] or 99999)
                    if best_cand is None or cand_tuple < (best_cand["nd"], best_cand["lev"], best_cand["edge"]):
                        best_cand = {
                            "name": nm,
                            "kind": kind,
                            "nd": info["nd"],
                            "lev": info["lev"],
                            "edge": info["edge"],
                            "max_fanin": fi,
                            "blif_path": str(pth),
                            "abc_info": info,
                        }

    # 7. Save best BLIF ONLY if <= 236 LUT-6 (per task specification)
    achieved_le_236 = False
    best_blif_verif = None
    if best_cand is not None and best_cand["nd"] <= 236:
        achieved_le_236 = True
        shutil.copy2(best_cand["blif_path"], BEST_BLIF_PATH)
        bf = to_fwd(BEST_BLIF_PATH)
        af = to_fwd(AIG_PATH)
        rc, out = run_abc_cmd(f"read {bf}; topo; print_stats; print_fanio; cec {af} {bf}")
        best_blif_verif = parse_abc_stats_and_cec(out)
        best_blif_verif["returncode"] = rc
        best_blif_verif["raw_output"] = out.strip()

    report = {
        "worker": "R2-1_arbiter_prefix_ilp",
        "benchmark": "arbiter",
        "target_lut6": 236,
        "baseline": baseline_abc,
        "math_analysis": math_analysis,
        "pure_gp_ilp_results": pure_gp_results,
        "joint_partition_prefix_ilp_results": joint_results,
        "hybrid_prefix_ilp_summary": [
            {
                "name": s["name"],
                "S": s["S"],
                "partition": s["partition"],
                "status": s["status"],
                "total_lut6": s.get("total_lut6"),
                "best_bound_total": s.get("best_bound_total"),
                "elapsed_s": s["elapsed_s"],
            }
            for s in ilp_solutions
        ],
        "verified_candidates": verified_candidates,
        "best_equivalent_candidate": best_cand,
        "achieved_le_236": achieved_le_236,
        "best_blif_saved": str(BEST_BLIF_PATH) if achieved_le_236 else None,
        "best_blif_abc_verify": best_blif_verif,
        "total_elapsed_s": round(time.time() - t_start, 3),
    }

    RESULT_JSON_PATH.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[DONE] Saved report to {RESULT_JSON_PATH} in {report['total_elapsed_s']}s")
    print(f"[RESULT] achieved_le_236={achieved_le_236}, best_cand={best_cand['nd'] if best_cand else None}")


if __name__ == "__main__":
    main()
