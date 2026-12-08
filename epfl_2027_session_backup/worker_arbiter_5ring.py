#!/usr/bin/env python3
"""
EPFL LUT-6 Arbiter Benchmark Worker: 5-Aligned Cyclic Ring Generator & Exact SAT/ABC Seam Resynthesis.

Targets <= 236 LUT-6 (<= 107 helper LUTs + 129 POs) vs pr104_arbiter_size_2027.blif (237 LUT-6 / 35 lev).

Implements:
1. Full dissection of pr104_arbiter_size_2027.blif (129 POs + 108 helpers: u, z, zb, ring, W).
2. Exact DP-optimal segment (z, zb, W) + 5-aligned prefix/NOR scheduler for arbitrary segment length L
   and tail budget t, guaranteeing <= 6 fanins per LUT for every grant[i].
3. Parameterized cyclic ring generator sweeping segment counts S in {2, 3, 4, 5}, partitions
   ([64,64], [63,65], [65,63], [61,67], [43,43,42], [32,32,32,32], [31,31,33,33],
    [25,25,25,25,28], 5-aligned partitions/strides), u/z/w sharing, and anyGrant absorption.
4. ABC mfs2 / lutpack (with lut6.lutlib) & PySAT (Cadical195) exact TFI-SDC / TFO-ODC + CEGAR LUT-6
   seam resynthesis on pr104_arbiter_size_2027.blif (ring, anyGrant, z1_63, under-filled LUTs).
5. Unmodified stock Berkeley ABC verification (print_stats + cec against arbiter.aig) on every candidate.
"""

from __future__ import annotations

import heapq
import itertools
import json
import os
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

WORKER_DIR = Path(__file__).resolve().parent
if str(WORKER_DIR) not in sys.path:
    sys.path.insert(0, str(WORKER_DIR))

import worker_priority_dc_sat as satmod

PR104_BLIF = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\peer_pr_baselines\pr104_arbiter_size_2027.blif"
)
PR104_README = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\peer_pr_baselines\PR_104_README.md"
)
AIG_PATH = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\lsils-benchmarks\random_control\arbiter.aig"
)
ABC_EXE = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\abc.exe"
)
LUT6_LIB = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\lut6.lutlib"
)
CAND_DIR = WORKER_DIR / "candidates"
BEST_BLIF_PATH = WORKER_DIR / "arbiter_5ring_best.blif"
RESULT_JSON_PATH = WORKER_DIR / "arbiter_5ring_result.json"

N_BITS = 128


def to_fwd(p: Path) -> str:
    return str(p).replace("\\", "/")


def run_abc_verify(blif_path: Path) -> Dict[str, object]:
    """Run exact verification command via abc.exe: print_stats + cec against arbiter.aig."""
    bf = to_fwd(blif_path)
    af = to_fwd(AIG_PATH)
    cmd = f'read {bf}; print_stats; cec {af} {bf}'
    proc = subprocess.run(
        [str(ABC_EXE), "-c", cmd],
        capture_output=True,
        text=True,
        timeout=120,
    )
    out = (proc.stdout or "") + ("\n" + proc.stderr if proc.stderr else "")
    stats_line = ""
    cec_line = ""
    nd = None
    lev = None
    edge = None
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
        if "Networks are" in s or "CEC" in s or "NOT EQUIVALENT" in s.upper():
            cec_line = s
    equiv = "Networks are equivalent" in out
    return {
        "returncode": proc.returncode,
        "equivalent": equiv,
        "nd": nd,
        "edge": edge,
        "lev": lev,
        "print_stats": stats_line,
        "cec": cec_line,
        "raw_tail": "\n".join(out.splitlines()[-8:]),
    }


def dissect_pr104() -> Dict[str, object]:
    """Dissect every LUT of pr104_arbiter_size_2027.blif."""
    circ = satmod.BlifCircuit.parse(PR104_BLIF)
    po_set = set(circ.outputs)
    helpers = [n for n in circ.topo_order if n not in po_set]
    pos = [n for n in circ.topo_order if n in po_set]

    cats: Counter = Counter()
    fanin_hist_all: Counter = Counter()
    fanin_hist_helpers: Counter = Counter()
    underfilled: List[Dict[str, object]] = []

    for n in circ.topo_order:
        nd = circ.nodes[n]
        k = len(nd.fanins)
        fanin_hist_all[k] += 1
        if n not in po_set:
            fanin_hist_helpers[k] += 1
            if n.startswith("u"):
                cats["u"] += 1
            elif n.startswith("zb"):
                cats["zb"] += 1
            elif n.startswith("z"):
                cats["z"] += 1
            elif n.startswith("wtrue_"):
                cats["ring"] += 1
            elif n.startswith("W"):
                cats["W"] += 1
            else:
                cats["other"] += 1
        if k <= 4:
            underfilled.append({
                "node": n,
                "is_po": n in po_set,
                "fanins": nd.fanins,
                "fanouts": nd.fanouts,
            })

    return {
        "total_nodes": len(circ.nodes),
        "po_count": len(pos),
        "helper_count": len(helpers),
        "helper_categories": dict(cats),
        "fanin_histogram_all": dict(sorted(fanin_hist_all.items())),
        "fanin_histogram_helpers": dict(sorted(fanin_hist_helpers.items())),
        "max_level": max(nd.level for nd in circ.nodes.values()),
        "underfilled_le4_count": len(underfilled),
        "underfilled_le4_helpers": [u for u in underfilled if not u["is_po"]],
        "readme_exists": PR104_README.exists(),
    }


def tt_to_blif_cubes(n_in: int, tt: int) -> List[Tuple[str, int]]:
    """Convert an n_in-input truth table (LSB = assignment 0) to clean BLIF cubes."""
    if n_in == 0:
        return [("", tt & 1)]
    ones = [idx for idx in range(1 << n_in) if (tt >> idx) & 1]
    zeros = [idx for idx in range(1 << n_in) if not ((tt >> idx) & 1)]
    if len(ones) == 0:
        return [("0" * n_in, 0)]  # constant 0 fallback (never used in valid LUTs)
    if len(zeros) == 0:
        return [("-" * n_in, 1)]
    use_val = 1 if len(ones) <= len(zeros) else 0
    rows = ones if use_val == 1 else zeros
    # Simple Quine-McCluskey style single-pass / iterative prime-implicant reduction for <=6 inputs
    implicants: Set[Tuple[int, int]] = {(r, 0) for r in rows}  # (bits, mask_dash)
    primes: Set[Tuple[int, int]] = set()
    cur = implicants
    while cur:
        nxt: Set[Tuple[int, int]] = set()
        used: Set[Tuple[int, int]] = set()
        by_dash: Dict[int, List[Tuple[int, int]]] = defaultdict(list)
        for b, m in cur:
            by_dash[m].append((b, m))
        for m, items in by_dash.items():
            items_set = {b for b, _ in items}
            for b, _ in items:
                for bit in range(n_in):
                    if (m >> bit) & 1:
                        continue
                    if not ((b >> bit) & 1):
                        partner = b | (1 << bit)
                        if partner in items_set:
                            used.add((b, m))
                            used.add((partner, m))
                            nxt.add((b, m | (1 << bit)))
        primes |= (cur - used)
        cur = nxt

    # Greedy cover
    remaining = set(rows)
    selected: List[Tuple[int, int]] = []
    prime_list = sorted(primes, key=lambda pm: (-bin(pm[1]).count("1"), pm[0]))
    covers: Dict[Tuple[int, int], Set[int]] = {}
    for b, m in prime_list:
        cov = set()
        for r in remaining:
            if (r & ~m) == (b & ~m):
                cov.add(r)
        covers[(b, m)] = cov
    while remaining:
        best_pm = max(prime_list, key=lambda pm: len(covers[pm] & remaining))
        selected.append(best_pm)
        remaining -= covers[best_pm]

    cubes: List[Tuple[str, int]] = []
    for b, m in selected:
        pat = "".join("-" if ((m >> j) & 1) else ("1" if ((b >> j) & 1) else "0") for j in range(n_in))
        cubes.append((pat, use_val))
    return cubes


class BlifBuilder:
    """Helper to emit valid LUT-6 BLIF circuits cleanly."""

    def __init__(self, model_name: str = "arbiter"):
        self.model_name = model_name
        self.inputs: List[str] = [f"req[{i}]" for i in range(N_BITS)] + [f"priority[{i}]" for i in range(N_BITS)]
        self.outputs: List[str] = [f"grant[{i}]" for i in range(N_BITS)] + ["anyGrant"]
        self.nodes: List[Tuple[str, List[str], int]] = []
        self.defined: Set[str] = set(self.inputs)

    def add_lut(self, name: str, fanins: List[str], tt: int) -> str:
        assert len(fanins) <= 6, f"LUT {name} has {len(fanins)} > 6 fanins: {fanins}"
        assert len(set(fanins)) == len(fanins), f"Duplicate fanins in {name}: {fanins}"
        assert name not in self.defined, f"Duplicate node {name}"
        for fi in fanins:
            assert fi in self.defined, f"Undefined fanin {fi} for {name}"
        self.nodes.append((name, list(fanins), tt))
        self.defined.add(name)
        return name

    def add_nor(self, name: str, pos_lits: List[str], neg_lits: List[str]) -> str:
        """Emit out = AND(pos_lits) & AND(~neg_lits)."""
        fanins = pos_lits + neg_lits
        k = len(fanins)
        assert k <= 6
        target_idx = 0
        for j in range(len(pos_lits)):
            target_idx |= 1 << j
        return self.add_lut(name, fanins, 1 << target_idx)

    def write(self, path: Path) -> None:
        lines: List[str] = [
            f".model {self.model_name}",
            ".inputs " + " ".join(self.inputs),
            ".outputs " + " ".join(self.outputs),
        ]
        for name, fanins, tt in self.nodes:
            lines.append(".names " + " ".join(fanins + [name]))
            for pat, val in tt_to_blif_cubes(len(fanins), tt):
                if pat:
                    lines.append(f"{pat} {val}")
                else:
                    lines.append(f"{val}")
        lines.append(".end")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")


# ---------------------------------------------------------------------------
# Exact DP-Optimal Segment (z, zb, W) Planner
# ---------------------------------------------------------------------------

def _can_cover_subset_4(
    target_end: int,
    w_sig: str,
    z_nodes: Dict[int, str],
    zb_nodes: List[Tuple[int, int, str]],
    w_nodes: Dict[int, str],
    req_names: List[str],
    max_free: int,
) -> Optional[Tuple[str, List[str], int]]:
    """
    Find <= max_free signals from {w_sig, z_nodes, zb_nodes, w_nodes, raw reqs}
    whose conjunction equals w_sig & AND_{j=0..target_end-1} ~req[j].
    Returns (mode, chosen_signals, covered_upto) or None.
    Note: allow over-covering ONLY IF caller knows extra bits are already 0 in grant[i] (not used here: exact!).
    Wait: for grant[i], we must cover EXACTLY [0..target_end), EXCEPT if i is odd, ~req[i-1] is already present,
    so target_end can be either i-1 or i (caller checks both)!
    """
    if target_end == 0:
        return ("w_only", [w_sig], 0)

    # Try starting from each W_a (with a <= target_end) or w_sig + z_c (c <= target_end)
    candidates: List[Tuple[int, str, List[str]]] = []

    # Option 1: W_a with a == target_end (1 input!)
    if target_end in w_nodes:
        return ("W_exact", [w_nodes[target_end]], target_end)

    # Option 2: w_sig + z_c + raw reqs (no zb)
    best_opt: Optional[Tuple[str, List[str], int]] = None
    best_cost = max_free + 1

    # Raw w_sig only
    if 1 + target_end <= max_free:
        sigs = [w_sig] + [req_names[j] for j in range(target_end)]
        if len(sigs) < best_cost:
            best_cost = len(sigs)
            best_opt = ("w_raw", sigs, target_end)

    # w_sig + z_c (c <= target_end) + raw req[c..target_end-1]
    for c, zname in z_nodes.items():
        if c <= target_end:
            rem = target_end - c
            if 2 + rem < best_cost:
                sigs = [w_sig, zname] + [req_names[j] for j in range(c, target_end)]
                best_cost = len(sigs)
                best_opt = ("w_z_raw", sigs, target_end)

    # w_sig + z_c + 1 zb + raw reqs
    if max_free >= 3:
        for c, zname in z_nodes.items():
            if c > target_end:
                continue
            for b0, b1, zbname in zb_nodes:
                if b0 <= c and b1 <= target_end and b1 > c:
                    rem = target_end - b1
                    if 3 + rem < best_cost:
                        sigs = [w_sig, zname, zbname] + [req_names[j] for j in range(b1, target_end)]
                        best_cost = len(sigs)
                        best_opt = ("w_z_zb_raw", sigs, target_end)
        # w_sig + z_c + 2 zbs (for max_free == 4!)
        if max_free >= 4:
            for c, zname in z_nodes.items():
                if c > target_end:
                    continue
                for b0, b1, zb1 in zb_nodes:
                    if b0 <= c and b1 <= target_end and b1 > c:
                        for c0, c1, zb2 in zb_nodes:
                            if c0 <= b1 and c1 == target_end and c1 > b1:
                                if 4 < best_cost:
                                    best_cost = 4
                                    best_opt = ("w_z_2zb", [w_sig, zname, zb1, zb2], target_end)

    # W_a (a < target_end) + (0 or 1 zb) + raw reqs
    for a, wname in w_nodes.items():
        if a > target_end:
            continue
        rem = target_end - a
        if 1 + rem < best_cost:
            sigs = [wname] + [req_names[j] for j in range(a, target_end)]
            best_cost = len(sigs)
            best_opt = ("W_raw", sigs, target_end)
        for b0, b1, zbname in zb_nodes:
            if b0 <= a and b1 <= target_end and b1 > a:
                rem2 = target_end - b1
                if 2 + rem2 < best_cost:
                    sigs = [wname, zbname] + [req_names[j] for j in range(b1, target_end)]
                    best_cost = len(sigs)
                    best_opt = ("W_zb_raw", sigs, target_end)

    return best_opt


def build_zw_schedule_pr104_or_dp(
    L: int,
    need_z: int,
    stride_mode: str = "dp_optimal",
) -> Tuple[List[Dict[str, object]], int]:
    """
    Plan (z, zb, W) nodes for a segment [0..L-1] such that:
    - A z-node exists covering EXACTLY [0..need_z) (if need_z > 0), OR >= need_z?
      Wait: for tail absorption in wtrue/anyGrant, z covering [0..need_z) leaves exact tail [need_z..L).
      What if need_z == 0? No z-node required.
    - Every i in [0..L-1] can be served in <= 6 LUT inputs!
      (Assuming u_{2k} exists for 2k < L, k >= 2, and u_2 covers 0..1).

    Let's use an exact DP / Dijkstra over states:
      state = (z_end, w_end, zb_b, zb_c, odd_done)
    Wait: let's keep it super clean and exact!
    In any segment, we build a sequence of actions:
      1) Add a z-macro advancing z_end from z0 to z1:
         Uses k in {0,1,2,3,4,5} zb blocks + r raw bits, where (1 if z0>0 else 0) + k + r <= 6.
         Wait: each zb block has size s in [2..6], and ends at some b_end (covering [prev..b_end)).
         For simplicity + full generality, we allow step-by-step DP where:
         - Wait: a zb block is ONLY used as input to the NEXT z-node (or to W + grant)!
         Let's model the exact state of "pending zb blocks" or macro transitions:
         Actually, in a z-macro from z0 -> z1:
         Suppose from z0, we add k in {0..5} contiguous zb blocks of sizes s_1..s_k in {2..6} (wait: usually 6, or smaller near the end of segment / odd alignment!), plus r raw bits (where (1 if z0>0 else 0) + k + r <= 6).
         Inside that macro, can W be placed BETWEEN the zb blocks? YES! E.g. in pr104:
         from z0_6: zb0_6 (6..12), W_9 (at 9!), zb0_12 (12..18), W_15 (at 15!), z_21 (at 21!).
    """
    # Let's represent the exact state of a segment construction step by step!
    # State = (z_end, pending_zb_tuple, w_end, last_usable_zb_end, odd_done)
    # Wait: pending_zb_tuple = tuple of end positions of zb blocks built since z_end (len <= 5).
    # Wait: even simpler! Every zb block covers [prev_end .. cur_end) with cur_end - prev_end <= 6.
    # Its start is prev_end, its end is cur_end.
    # Wait: we ONLY ever need to remember:
    # - z_end (0..L)
    # - pend_end (last end of pending zb chain, == z_end if no pending zb)
    # - pend_cnt (0..5, number of pending zb blocks since z_end)
    # - w_end (0 or 3..L)
    # - w_zb_end (if a zb block started at <= w_end and ended at > w_end, its end!)
    # - odd_done (1, 3, 5, ..., L-1 or L-2: all odd indices <= odd_done are already covered!)
    # Let's check how fast Dijkstra on this state is for L <= 85:
    # z_end <= 85, pend_cnt <= 5, pend_end - z_end <= 30, w_end <= 85, odd_done <= 85.
    # Actually, odd_done MUST stay close to max(z_end, w_end, w_zb_end) because you can't skip an odd index!
    # Wait: once you advance past an odd index i without covering it, can you cover it later?
    # Remember: W_a covers i >= a ONLY; z_c covers i in {c, c+1} ONLY; zb_{b,c} with W_a covers i in {c, c+1} ONLY!
    #Wait: could you build W_a BEFORE zb_{b,c} with b <= a? YES, and in fact in pr104 W_9 is built at 9, zb_6_12 starts at 6 <= 9 and ends at 12, covering i=13!
    # What if you build zb_6_12 FIRST (extending pend_end to 12), and THEN build W_9? Yes, W_9 uses z_6 + r[6..8] and covers 9, 11, and W_9 & zb_6_12 covers 13!
    # Notice: if you build W_a AFTER zb_{b,c} (or before), the pair (W_a, zb_{b,c}) only cares that b <= a <= c!
    # Let's check if we need Dijkstra at all for standard + 5-aligned strides, OR if Dijkstra runs in <0.2s!
    pass


def solve_segment_zw_dp(L: int, need_z: int, exact_z_end: bool = True) -> Optional[Tuple[int, List[Dict[str, object]]]]:
    """
    Exact Dijkstra to find minimum (z + zb + W) LUTs for segment [0..L-1]
    covering all odd indices 3, 5, ..., last_odd, all even indices 4, 6, ..., last_even,
    and producing a z-node at need_z (if exact_z_end) or >= need_z.
    """
    last_odd = (L - 1) if (L - 1) % 2 == 1 else (L - 2)
    if L <= 2:
        last_odd = -1

    # Helper to advance odd_done given newly available endpoint(s)
    # Wait: let's track odd_done strictly left-to-right!
    # Available endpoints we can place at each step:
    # 1) Create a zb block starting at pend_end of size sz in 2..6 (requires pend_cnt < 5 if z_end>0 else pend_cnt < 6? Wait: if z_end==0, first block CAN be z_{sz} directly, no need for zb!).
    #    Wait: if z_end == 0, can we start with zb blocks and merge them into z_end?
    #    Yes, e.g., z_6 (1 LUT) covers 6 bits; or zb_0_6 + zb_6_12 -> z_15 (3 LUTs for 15 bits, same as z_6 + zb_6_12 + ...? Wait: z_6 + zb_6_12 + zb_12_18 -> z_21 is 4 LUTs for 21 bits, whereas zb_0_6 + zb_6_12 -> z_16 is 3 LUTs for 16 bits! Wait: 6 + 6 + 4 = 16! 5*3 + 1 = 16! Same 5m+1!).
    #    Allowing z_0 = 0 and starting with zb blocks OR direct z_{1..6} covers EVERYTHING!
    # 2) Close a z-node at z1 = pend_end + r (where (1 if z_end>0 else 0) + pend_cnt + r <= 6, and z1 > z_end).
    #    Wait: z1 can cover up to pend_end + r (if z1 <= L).
    #    Special: when z_end == 0 and pend_cnt == 0, r in 1..6 creates z_r!
    # 3) Create a W-node W_a at a > w_end:
    #    - from w_sig + z_end + (0..k pending zb? or earlier zb? Wait: only zb ending <= a) + raw reqs <= 6 inputs!
    #    - OR from W_{w_end} + raw reqs <= 6 inputs (a - w_end <= 5)!
    #    Wait: notice W_a can ALSO reuse a zb block whose start b <= w_end_or_z_end!
    #    To keep it 100% clean and fast:
    #    Let state = (z_end, pend_end, pend_cnt, prev_pend_end, w_end, w_zb_end, odd_done)
    #    Wait: odd_done advances:
    #    - z_c covers odd i if c in {i-1, i}
    #    - W_a covers odd i if a == i (1 input) or (a is odd and a+2 == i -> 2 inputs W_a, r[a]) or (a is even and a+1 == i -> 2 inputs W_a, r[a])!
    #      Wait: what if W_a is at odd a and paired with zb(b, c) with b <= a <= c? Then W_a & zb(b,c) covers odd i if c in {i-1, i}!
    #    Wait: what if odd i is uncovered when we step past it? We NEVER allow advancing z_end or w_end? No, zb could cover i later ONLY if W_a <= b! No: if zb is (b, c), then W_a MUST have a >= b? NO! W_a covers [0..a), zb covers [b..c). For W_a & zb to cover [0..c) WITHOUT A GAP, we MUST have b <= a!!
    #    And if b <= a and a <= odd_done + 2, then W_a is placed BEFORE or AT b's end!
    # Let's check state size: for L=65, how many states if we require odd_done >= min(z_end, w_end) - 6?
    # Actually, let's prune any state where an odd i <= min(pend_end, w_end) - 2 is NOT covered (Wait: if zb hasn't closed yet, w_end might be <= pend_end, e.g., W_9 at 9, pend_end at 12 -> odd 11 was covered by W_9, odd 13 covered by W_9 & zb_6_12!).
    # So an odd index i can ONLY be covered by future nodes if:
    # - future z_c at c in {i-1, i} (requires z_end <= i)
    # - future W_a at a in {i-2, i-1, i} (requires w_end <= i)
    # - future zb_{b,c} at c in {i-1, i} paired with existing or future W_a with b <= a <= c (requires pend_end <= i)!
    # Therefore, NO future node can EVER cover an odd index i if z_end > i AND w_end > i AND pend_end > i! (In fact if pend_end > i and W_a > i and z_end > i!)
    # Even tighter: if odd_done < i - 2 and z_end > i and pend_end > i and w_end > i -> DEAD!

    def adv_odd(odd_done: int, z_set: Set[int], w_set: Set[int], zb_list: Tuple[Tuple[int, int], ...]) -> int:
        cur = odd_done
        while cur + 2 <= last_odd:
            nxt = cur + 2
            ok = False
            if (nxt - 1) in z_set or nxt in z_set:
                ok = True
            elif nxt in w_set or (nxt - 1) in w_set or (nxt - 2) in w_set:
                ok = True
            else:
                for b, c in zb_list:
                    if c in (nxt - 1, nxt):
                        if any(b <= a <= c for a in w_set):
                            ok = True
                            break
            if ok:
                cur = nxt
            else:
                break
        return cur

    # Instead of huge state, notice we only need to track the last few z/W/zb positions!
    # Wait: let's keep recent_z (last 1), recent_w (last 1), pending_zbs (tuple of (b,c)), recent_zbs (last 2 zbs with c >= odd_done - 6)
    # Let's test speed: we can run A* with admissible heuristic:
    # h = max(0, ceil((need_z - z_end)/5))? Better:
    # Remaining odd indices = max(0, (last_odd - odd_done)//2)
    # Remaining z LUTs = max(0, (need_z - pend_end + 4)//5) if need_z > pend_end else (1 if pend_cnt > 0 and z_end < need_z else 0)
    # Let's use simple Dijkstra / A* with heuristic:
    # Each step adds 1 LUT, and increases (odd_done) by at most 4 (for W) or 2 (for z/zb), and increases pend_end by at most 6!
    # Wait: lower bound on remaining LUTs = max(ceil((need_z - z_end_eff)/5), ...):
    # Specifically, our theorem says remaining (z+zb+W) >= ceil((rem_odd + rem_z_luts) / 2)!
    start_odd = 1 if last_odd >= 3 else last_odd
    # State: (z_end, pend_tuple, w_end, recent_zb_tuple, odd_done)
    # where pend_tuple = tuple of (b, c) pending zb blocks since z_end
    # recent_zb_tuple = tuple of (b, c) zb blocks with c >= odd_done - 2 (at most 2 blocks)
    init_state = (0, (), 0, (), start_odd)
    dist: Dict[Tuple, int] = {init_state: 0}
    parent: Dict[Tuple, Tuple[Optional[Tuple], Optional[Dict[str, object]]]] = {init_state: (None, None)}
    pq: List[Tuple[int, int, Tuple]] = [(0, 0, init_state)]

    def heuristic(st: Tuple) -> int:
        z_end, pend, w_end, _, odd_done = st
        p_end = pend[-1][1] if pend else z_end
        rem_bits = max(0, need_z - p_end)
        # To cover need_z, we need ceil(rem_bits / 5) more blocks + 1 if pend is non-empty and p_end >= need_z?
        if p_end < need_z:
            rem_mz = (rem_bits + 4) // 5 + (1 if len(pend) > 0 else 0)
            # Wait: if pend is non-empty, closing z takes 1 LUT and can absorb up to 5 - len(pend) bits!
            # So tighter safe lower bound: (max(0, need_z - z_end - 1) + 4) // 5 if z_end == 0 else (max(0, need_z - z_end) + 4) // 5
            rem_mz = (max(0, need_z - z_end) + 4) // 5
            if z_end == 0 and need_z > 0:
                rem_mz = max(1, (max(0, need_z - 1) + 4) // 5)
        elif z_end < need_z:
            rem_mz = 1
        else:
            rem_mz = 0
        rem_odd = max(0, (last_odd - odd_done) // 2)
        return (rem_odd + rem_mz + 1) // 2

    best_goal = None
    best_cost = 10**9
    expansions = 0
    max_expansions = 80000

    while pq and expansions < max_expansions:
        f_val, cost, st = heapq.heappop(pq)
        if cost >= best_cost or f_val >= best_cost:
            continue
        if dist.get(st, 10**9) < cost:
            continue
        expansions += 1
        z_end, pend, w_end, rzb, odd_done = st

        z_ok = (z_end == need_z) if exact_z_end else (z_end >= need_z)
        if z_ok and odd_done >= last_odd:
            best_cost = cost
            best_goal = st
            break

        p_end = pend[-1][1] if pend else z_end
        max_pend = 5 if z_end > 0 else 5  # if z_end==0, up to 5 zb + 1 z

        def push_next(nst: Tuple, action: Dict[str, object]) -> None:
            nc = cost + 1
            if nc < dist.get(nst, 10**9):
                h = heuristic(nst)
                if nc + h < best_cost:
                    dist[nst] = nc
                    parent[nst] = (st, action)
                    heapq.heappush(pq, (nc + h, nc, nst))

        # Action 1: Add zb(p_end, p_end + sz) for sz in 2..6
        # Only useful if we still need z_end < need_z (or for W&zb coverage) and len(pend) < max_pend
        max_zb_end = need_z if (exact_z_end and need_z > 0) else L
        if len(pend) < max_pend and p_end < max_zb_end:
            for sz in (6, 5, 4, 3, 2):
                b0, b1 = p_end, p_end + sz
                if b1 > max_zb_end:
                    continue
                # Prune useless zb that doesn't help odd_done or z_end
                npend = pend + ((b0, b1),)
                nrzb = tuple(x for x in (rzb + ((b0, b1),)) if x[1] >= odd_done)
                nodd = adv_odd(odd_done, {z_end} if z_end > 0 else set(), {w_end} if w_end > 0 else set(), nrzb)
                # Prune if we already passed an odd index that nothing can now cover
                if nodd + 2 <= last_odd and min(b1, w_end if w_end > 0 else 0, z_end) > nodd + 2:
                    continue
                nst = (z_end, npend, w_end, nrzb, nodd)
                push_next(nst, {"op": "zb", "a": b0, "b": b1})

        # Action 2: Close z-node at z1 = p_end + r
        max_r = 6 - (1 if z_end > 0 else 0) - len(pend)
        if max_r >= 0 and (p_end + max_r > z_end) and z_end < max_zb_end:
            for r in range(0, max_r + 1):
                z1 = p_end + r
                if z1 <= z_end or z1 > max_zb_end:
                    continue
                if len(pend) == 0 and r == 0:
                    continue
                # Avoid creating z1 that doesn't finish need_z AND doesn't cover odd_done+2 AND leaves pend empty unless max r
                is_goal_z = (z1 == need_z) if exact_z_end else (z1 >= need_z)
                nodd = adv_odd(odd_done, {z1}, {w_end} if w_end > 0 else set(), rzb)
                if not is_goal_z and nodd == odd_done and r < max_r:
                    continue
                nrzb = tuple(x for x in rzb if x[1] >= nodd)
                nst = (z1, (), w_end, nrzb, nodd)
                push_next(nst, {"op": "z", "z_prev": z_end, "zbs": list(pend), "raw_start": p_end, "c": z1})

        # Action 3: Create W_a at a > w_end (and a <= L)
        # Can build W_a from:
        #  3a) w_sig + z_end + (subset of pend zb) + raw reqs <= 6 inputs
        #  3b) W_{w_end} + raw reqs <= 6 inputs (a - w_end <= 5)
        if odd_done < last_odd:
            # Candidate W_a positions: typically near odd_done + 2 (so a in {odd_done+1, odd_done+2} or skipping covered odd)
            # Let's try all reachable a from z_end (+ pend) and from w_end!
            w_sources: List[Tuple[int, str, List[Tuple[int, int]], int]] = []
            # 3a: from w_sig + z_end (0..1) + k pend zbs + raw
            base_in = 1 + (1 if z_end > 0 else 0)
            # Prefix sums of pend: using prefix j of pend (j in 0..len(pend))
            for j in range(len(pend) + 1):
                if base_in + j > 6:
                    break
                cur_end = pend[j - 1][1] if j > 0 else z_end
                rem_r = 6 - (base_in + j)
                for r in range(0, rem_r + 1):
                    a = cur_end + r
                    if a > w_end and a >= 3 and a <= L:
                        w_sources.append((a, "from_z", list(pend[:j]), cur_end))
            # 3b: from W_{w_end}
            if w_end > 0:
                for r in range(1, 6):
                    a = w_end + r
                    if a <= L:
                        w_sources.append((a, "from_W", [], w_end))

            # Deduplicate by target a (prefer larger odd coverage / cleaner source)
            seen_a: Set[int] = set()
            for a, mode, used_zbs, raw_start in w_sources:
                if a in seen_a:
                    continue
                # Must cover at least odd_done + 2 (or advance coverage)
                nodd = adv_odd(odd_done, {z_end} if z_end > 0 else set(), {a}, rzb)
                if nodd <= odd_done:
                    continue
                seen_a.add(a)
                nrzb = tuple(x for x in rzb if x[1] >= nodd)
                nst = (z_end, pend, a, nrzb, nodd)
                push_next(nst, {
                    "op": "W",
                    "a": a,
                    "mode": mode,
                    "z_prev": z_end,
                    "w_prev": w_end,
                    "zbs": used_zbs,
                    "raw_start": raw_start,
                })

    if best_goal is None:
        return None
    # Reconstruct actions
    actions: List[Dict[str, object]] = []
    cur = best_goal
    while cur is not None:
        prev, act = parent[cur]
        if act is not None:
            actions.append(act)
        cur = prev
    actions.reverse()
    return best_cost, actions


def build_fixed_pr104_schedule(L: int, need_z: int) -> List[Dict[str, object]]:
    """Deterministic 5-aligned / 20-stride schedule generalizing pr104 for any L and need_z."""
    actions: List[Dict[str, object]] = []
    # Base tile: W_3, z_6, then 20-tiles [zb_k, W_{k+3}, zb_{k+6}, W_{k+9}, z_{k+15}, W_{k+17}, z_{k+20}]
    if L >= 4:
        actions.append({"op": "W", "a": 3, "mode": "from_z", "z_prev": 0, "zbs": [], "raw_start": 0})
    if need_z >= 6:
        actions.append({"op": "z", "z_prev": 0, "zbs": [], "raw_start": 0, "c": 6})
        cur_z = 6
    else:
        if need_z > 0:
            actions.append({"op": "z", "z_prev": 0, "zbs": [], "raw_start": 0, "c": need_z})
        cur_z = need_z

    # Continue in 20-tiles while cur_z < need_z
    while cur_z < need_z:
        rem = need_z - cur_z
        if rem >= 20:
            b1 = (cur_z, cur_z + 6)
            b2 = (cur_z + 6, cur_z + 12)
            actions.append({"op": "zb", "a": b1[0], "b": b1[1]})
            actions.append({"op": "W", "a": cur_z + 3, "mode": "from_z", "z_prev": cur_z, "zbs": [], "raw_start": cur_z})
            actions.append({"op": "zb", "a": b2[0], "b": b2[1]})
            actions.append({"op": "W", "a": cur_z + 9, "mode": "from_z", "z_prev": cur_z, "zbs": [b1], "raw_start": cur_z + 6})
            actions.append({"op": "z", "z_prev": cur_z, "zbs": [b1, b2], "raw_start": cur_z + 12, "c": cur_z + 15})
            actions.append({"op": "W", "a": cur_z + 17, "mode": "from_z", "z_prev": cur_z + 15, "zbs": [], "raw_start": cur_z + 15})
            actions.append({"op": "z", "z_prev": cur_z + 15, "zbs": [], "raw_start": cur_z + 15, "c": cur_z + 20})
            cur_z += 20
        elif rem >= 15:
            b1 = (cur_z, cur_z + 6)
            b2 = (cur_z + 6, cur_z + 12)
            actions.append({"op": "zb", "a": b1[0], "b": b1[1]})
            actions.append({"op": "W", "a": cur_z + 3, "mode": "from_z", "z_prev": cur_z, "zbs": [], "raw_start": cur_z})
            actions.append({"op": "zb", "a": b2[0], "b": b2[1]})
            actions.append({"op": "W", "a": cur_z + 9, "mode": "from_z", "z_prev": cur_z, "zbs": [b1], "raw_start": cur_z + 6})
            actions.append({"op": "z", "z_prev": cur_z, "zbs": [b1, b2], "raw_start": cur_z + 12, "c": cur_z + 15})
            cur_z += 15
            if rem > 15:
                if rem - 15 >= 3 and cur_z + 2 < L:
                    actions.append({"op": "W", "a": cur_z + 2, "mode": "from_z", "z_prev": cur_z, "zbs": [], "raw_start": cur_z})
                actions.append({"op": "z", "z_prev": cur_z, "zbs": [], "raw_start": cur_z, "c": need_z})
                cur_z = need_z
        else:
            # Handle tail < 15 using DP!
            sub = solve_segment_zw_dp(L, need_z, exact_z_end=True)
            if sub is not None:
                return sub[1]
            break
    return actions


# ---------------------------------------------------------------------------
# Full Parameterized Cyclic Ring BLIF Generator
# ---------------------------------------------------------------------------

def generate_ring_arbiter(
    partition: List[int],
    tails: List[int],
    use_dp: bool = True,
    u_absorbed_p2: bool = False,
    out_path: Optional[Path] = None,
) -> Dict[str, object]:
    """
    Generate a complete, exact LUT-6 BLIF for 128-bit arbiter with cyclic ring over `partition`.
    Returns metadata including exact LUT breakdown and file path (if written).
    """
    assert sum(partition) == N_BITS, f"Partition must sum to 128, got {partition}"
    S = len(partition)
    b = BlifBuilder("arbiter")

    starts: List[int] = []
    cur = 0
    for L in partition:
        starts.append(cur)
        cur += L

    # Step 1: Build u chains + identify segment exit tokens E_s
    seg_u: List[Dict[int, str]] = []
    seg_E: List[List[Tuple[str, bool]]] = []  # list of (signal, inverted?) whose AND is E_s? Wait:
    # Let's represent E_s as:
    # - single signal u_exit (if L is even and built u_exit LUT)
    # - pair (u_last, r_last) meaning E_s = u_last & ~r_last (if L is odd)
    seg_E_kind: List[Tuple[str, ...]] = []  # ("single", name) or ("odd", u_last, r_last)

    u_count = 0
    for s, L in enumerate(partition):
        s0 = starts[s]
        um: Dict[int, str] = {}
        # u_2
        if L >= 3:
            p0, p1 = f"priority[{s0}]", f"priority[{s0+1}]"
            r0, r1 = f"req[{s0}]", f"req[{s0+1}]"
            if u_absorbed_p2 and L >= 4:
                p2 = f"priority[{s0+2}]"
                fis = [p0, p1, p2, r0, r1]
                tt = 0
                for idx in range(32):
                    vp0, vp1, vp2, vr0, vr1 = [(idx >> j) & 1 for j in range(5)]
                    val = vp2 | ((1 - vr1) & (vp1 | ((1 - vr0) & vp0)))
                    tt |= val << idx
                um[2] = b.add_lut(f"u{s}_2", fis, tt)
            else:
                fis = [p0, p1, r0, r1]
                tt = 0
                for idx in range(16):
                    vp0, vp1, vr0, vr1 = [(idx >> j) & 1 for j in range(4)]
                    val = (1 - vr1) & (vp1 | ((1 - vr0) & vp0))
                    tt |= val << idx
                um[2] = b.add_lut(f"u{s}_2", fis, tt)
            u_count += 1

        # u_4 .. u_{2k}
        k = 4
        while k < L:
            p_prev = f"priority[{s0 + k - 1}]"
            p_cur = f"priority[{s0 + k}]"
            r_prev2 = f"req[{s0 + k - 2}]"
            r_prev1 = f"req[{s0 + k - 1}]"
            u_prev = um[k - 2]
            if k == 4 and not u_absorbed_p2:
                p2 = f"priority[{s0 + 2}]"
                fis = [p2, p_prev, p_cur, r_prev2, r_prev1, u_prev]
                tt = 0
                for idx in range(64):
                    vp2, vp3, vp4, vr2, vr3, vu2 = [(idx >> j) & 1 for j in range(6)]
                    val = vp4 | ((1 - vr3) & (vp3 | ((1 - vr2) & (vp2 | vu2))))
                    tt |= val << idx
                um[4] = b.add_lut(f"u{s}_4", fis, tt)
            else:
                fis = [p_prev, p_cur, r_prev2, r_prev1, u_prev]
                tt = 0
                for idx in range(32):
                    vp_a, vp_b, vr_a, vr_b, vu_p = [(idx >> j) & 1 for j in range(5)]
                    val = vp_b | ((1 - vr_b) & (vp_a | ((1 - vr_a) & vu_p)))
                    tt |= val << idx
                um[k] = b.add_lut(f"u{s}_{k}", fis, tt)
            u_count += 1
            k += 2

        seg_u.append(um)
        if L % 2 == 1:
            # Odd L: last bit is s0 + L - 1, u_{L-1} exists
            if L == 1:
                seg_E_kind.append(("odd_1", f"priority[{s0}]", f"req[{s0}]"))
            else:
                seg_E_kind.append(("odd", um[L - 1], f"req[{s0 + L - 1}]"))
        else:
            # Even L: build u_exit_{s} = ~r_{L-1} & (p_{L-1} | (~r_{L-2} & (u_{L-2} [| p_{L-2}])))
            if L == 2:
                fis = [f"priority[{s0}]", f"priority[{s0+1}]", f"req[{s0}]", f"req[{s0+1}]"]
                tt = 0
                for idx in range(16):
                    vp0, vp1, vr0, vr1 = [(idx >> j) & 1 for j in range(4)]
                    val = (1 - vr1) & (vp1 | ((1 - vr0) & vp0))
                    tt |= val << idx
                uname = b.add_lut(f"u{s}_exit", fis, tt)
            elif L == 4 and not u_absorbed_p2:
                fis = [f"priority[{s0+2}]", f"priority[{s0+3}]", f"req[{s0+2}]", f"req[{s0+3}]", um[2]]
                tt = 0
                for idx in range(32):
                    vp2, vp3, vr2, vr3, vu2 = [(idx >> j) & 1 for j in range(5)]
                    val = (1 - vr3) & (vp3 | ((1 - vr2) & (vp2 | vu2)))
                    tt |= val << idx
                uname = b.add_lut(f"u{s}_exit", fis, tt)
            else:
                fis = [f"priority[{s0+L-1}]", f"req[{s0+L-2}]", f"req[{s0+L-1}]", um[L - 2]]
                tt = 0
                for idx in range(16):
                    vp, vra, vrb, vu = [(idx >> j) & 1 for j in range(4)]
                    val = (1 - vrb) & (vp | ((1 - vra) & vu))
                    tt |= val << idx
                uname = b.add_lut(f"u{s}_exit", fis, tt)
            u_count += 1
            seg_E_kind.append(("single", uname))

    # Step 2: Plan (z, zb, W) schedules per segment (so we know each segment's z_root BEFORE building ring,
    # Wait: z and zb ONLY depend on req! Only W depends on wtrue_s!
    # So we emit z and zb FIRST, then emit ring (wtrue_0..wtrue_{S-1}), then emit W and grants!)
    schedules: List[List[Dict[str, object]]] = []
    seg_z_root: List[Optional[str]] = []
    seg_z_nodes: List[Dict[int, str]] = []
    seg_zb_nodes: List[List[Tuple[int, int, str]]] = []
    z_count = 0
    zb_count = 0

    for s, L in enumerate(partition):
        s0 = starts[s]
        need_z = L - tails[s]
        if use_dp:
            dp_res = solve_segment_zw_dp(L, need_z, exact_z_end=True)
            if dp_res is None:
                return {"status": "DP_INFEASIBLE", "partition": partition, "tails": tails}
            sched = dp_res[1]
        else:
            sched = build_fixed_pr104_schedule(L, need_z)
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
                    zb_count += 1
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
                    z_count += 1
        seg_z_nodes.append(z_map)
        seg_zb_nodes.append(zb_list)
        seg_z_root.append(z_map[need_z] if need_z > 0 else None)

    # Step 3: Build ring (wtrue_0 .. wtrue_{S-1}) and anyGrant
    ring_count = 0
    wtrue: List[str] = [""] * S

    # Helper to compute Z_s expression over primary reqs + z_root
    # Returns (z_root_name_or_None, list_of_tail_req_names)
    def seg_Z_parts(s_idx: int) -> Tuple[Optional[str], List[str]]:
        s0 = starts[s_idx]
        L = partition[s_idx]
        need_z = L - tails[s_idx]
        zr = seg_z_root[s_idx]
        tail_reqs = [f"req[{s0 + j}]" for j in range(need_z, L)]
        return zr, tail_reqs

    # Helper to build 1-LUT or multi-LUT expression for E_s | (Z_s & in_sig) -> w_next
    # Wait: for S == 2, wtrue_0 = E_1 | (Z_1 & E_0) and wtrue_1 = E_0 | (Z_0 & E_1)
    def eval_E(kind: Tuple[str, ...], env: Dict[str, int]) -> int:
        if kind[0] == "single":
            return env[kind[1]]
        else:
            # ("odd", u_last, r_last) or ("odd_1", p_last, r_last)
            return env[kind[1]] & (1 - env[kind[2]])

    def eval_Z(z_sig: Optional[str], tail_reqs: List[str], env: Dict[str, int]) -> int:
        v = env[z_sig] if z_sig is not None else 1
        for r in tail_reqs:
            v &= (1 - env[r])
        return v

    if S == 2:
        for s_target in (0, 1):
            s_prev = 1 - s_target
            s_other = s_target  # since S=2, (s_target - 2) == s_target
            zr_prev, tr_prev = seg_Z_parts(s_prev)
            ek_prev = seg_E_kind[s_prev]
            ek_other = seg_E_kind[s_other]

            # Collect unique signals
            sigs_set: List[str] = []
            def add_sig(nm: Optional[str]) -> None:
                if nm is not None and nm not in sigs_set:
                    sigs_set.append(nm)
            for nm in ek_prev[1:]:
                add_sig(nm)
            for nm in ek_other[1:]:
                add_sig(nm)
            add_sig(zr_prev)
            for nm in tr_prev:
                add_sig(nm)

            if len(sigs_set) <= 6:
                tt = 0
                m = len(sigs_set)
                for idx in range(1 << m):
                    env = {sigs_set[j]: (idx >> j) & 1 for j in range(m)}
                    val = eval_E(ek_prev, env) | (eval_Z(zr_prev, tr_prev, env) & eval_E(ek_other, env))
                    tt |= val << idx
                wtrue[s_target] = b.add_lut(f"wtrue_{s_target}", sigs_set, tt)
                ring_count += 1
            else:
                # Decompose Z_prev or E_other if > 6 inputs
                # Try packing Z_prev first if len(tr_prev) > 0
                z_full = b.add_nor(f"Zfull_{s_prev}", [zr_prev] if zr_prev else [], tr_prev)
                ring_count += 1
                sigs2: List[str] = []
                for nm in list(ek_prev[1:]) + list(ek_other[1:]) + [z_full]:
                    if nm not in sigs2:
                        sigs2.append(nm)
                if len(sigs2) > 6:
                    return {"status": "RING_FANIN_GT6", "partition": partition, "tails": tails}
                tt = 0
                m = len(sigs2)
                for idx in range(1 << m):
                    env = {sigs2[j]: (idx >> j) & 1 for j in range(m)}
                    val = eval_E(ek_prev, env) | (env[z_full] & eval_E(ek_other, env))
                    tt |= val << idx
                wtrue[s_target] = b.add_lut(f"wtrue_{s_target}", sigs2, tt)
                ring_count += 1
    else:
        # General S >= 3:
        # Compute compressed (E_s, Z_s) only if needed, then compute wtrue_0 via balanced reduction,
        # then propagate wtrue_{s+1} = E_s | (Z_s & wtrue_s)!
        # First ensure for each s, (E_s, Z_s) can feed step wtrue_{s+1} = E_s | (Z_s & wtrue_s) in <= 6 inputs.
        Z_sig: List[str] = []
        E_sig: List[str] = []
        for s_idx in range(S):
            zr, tr = seg_Z_parts(s_idx)
            ek = seg_E_kind[s_idx]
            # Check how many inputs E_s | (Z_s & w_in) needs:
            step_sigs: List[str] = []
            for nm in list(ek[1:]) + ([zr] if zr else []) + tr:
                if nm not in step_sigs:
                    step_sigs.append(nm)
            if len(step_sigs) + 1 <= 6 and zr is not None and len(tr) <= 1:
                pass
            if zr is None or len(tr) > 0:
                # If we don't compress Z_s, check if raw works in ring
                pass
            # Create compressed Z_s if needed for anyGrant or wtrue_0:
            # Wait: let's check if wtrue_0 + wtrue_{1..S-1} fits with raw parts or needs Z_full
            Z_sig.append(zr if (zr is not None and len(tr) == 0) else "")
            E_sig.append(ek[1] if ek[0] == "single" else "")

        # Helper to ensure Z_full[s] exists as 1 signal when needed
        def get_Z_single(s_idx: int) -> str:
            nonlocal ring_count
            if Z_sig[s_idx]:
                return Z_sig[s_idx]
            zr, tr = seg_Z_parts(s_idx)
            if len(tr) + (1 if zr else 0) <= 6:
                nm = b.add_nor(f"Zfull_{s_idx}", [zr] if zr else [], tr)
                ring_count += 1
                Z_sig[s_idx] = nm
                return nm
            return ""

        def get_E_single(s_idx: int) -> str:
            nonlocal ring_count
            if E_sig[s_idx]:
                return E_sig[s_idx]
            ek = seg_E_kind[s_idx]
            nm = b.add_nor(f"Efull_{s_idx}", [ek[1]], [ek[2]])
            ring_count += 1
            E_sig[s_idx] = nm
            return nm

        # Build wtrue_0 = E_{S-1} | Z_{S-1} & (E_{S-2} | Z_{S-2} & (... (E_1 | Z_1 & E_0)))
        # Start from innermost P = E_1 | (Z_1 & E_0)
        def build_wrap_pair(ek_hi: Tuple[str, ...], zr_hi: Optional[str], tr_hi: List[str], lo_sigs: List[str], eval_lo) -> Tuple[str, List[str]]:
            nonlocal ring_count
            sigs: List[str] = []
            for nm in list(ek_hi[1:]) + ([zr_hi] if zr_hi else []) + tr_hi + lo_sigs:
                if nm not in sigs:
                    sigs.append(nm)
            if len(sigs) <= 6:
                tt = 0
                m = len(sigs)
                for idx in range(1 << m):
                    env = {sigs[j]: (idx >> j) & 1 for j in range(m)}
                    val = eval_E(ek_hi, env) | (eval_Z(zr_hi, tr_hi, env) & eval_lo(env))
                    tt |= val << idx
                return "", tt, sigs
            return "OVER", 0, sigs

        # Compute P_1 = E_1 | (Z_1 & E_0)
        zr1, tr1 = seg_Z_parts(1)
        ek1 = seg_E_kind[1]
        ek0 = seg_E_kind[0]
        sigs_p1: List[str] = []
        for nm in list(ek1[1:]) + ([zr1] if zr1 else []) + tr1 + list(ek0[1:]):
            if nm not in sigs_p1:
                sigs_p1.append(nm)
        if len(sigs_p1) > 6:
            z1s = get_Z_single(1)
            zr1, tr1 = z1s, []
            sigs_p1 = []
            for nm in list(ek1[1:]) + [z1s] + list(ek0[1:]):
                if nm not in sigs_p1:
                    sigs_p1.append(nm)
        if len(sigs_p1) > 6:
            e0s = get_E_single(0)
            ek0 = ("single", e0s)
            sigs_p1 = list(dict.fromkeys(list(ek1[1:]) + ([zr1] if zr1 else []) + tr1 + [e0s]))
        tt = 0
        m = len(sigs_p1)
        for idx in range(1 << m):
            env = {sigs_p1[j]: (idx >> j) & 1 for j in range(m)}
            val = eval_E(ek1, env) | (eval_Z(zr1, tr1, env) & eval_E(ek0, env))
            tt |= val << idx
        cur_p = b.add_lut("ring_p1", sigs_p1, tt)
        ring_count += 1

        # Chain s_idx = 2 .. S-1: cur_p = E_{s_idx} | (Z_{s_idx} & cur_p)
        for s_idx in range(2, S):
            zrs, trs = seg_Z_parts(s_idx)
            eks = seg_E_kind[s_idx]
            sigs_k = list(dict.fromkeys(list(eks[1:]) + ([zrs] if zrs else []) + trs + [cur_p]))
            if len(sigs_k) > 6:
                zs = get_Z_single(s_idx)
                zrs, trs = zs, []
                sigs_k = list(dict.fromkeys(list(eks[1:]) + [zs, cur_p]))
            if len(sigs_k) > 6:
                es = get_E_single(s_idx)
                eks = ("single", es)
                sigs_k = list(dict.fromkeys([es, zrs, cur_p]))
            tt = 0
            m = len(sigs_k)
            for idx in range(1 << m):
                env = {sigs_k[j]: (idx >> j) & 1 for j in range(m)}
                val = eval_E(eks, env) | (eval_Z(zrs, trs, env) & env[cur_p])
                tt |= val << idx
            nm_out = "wtrue_0" if s_idx == S - 1 else f"ring_p{s_idx}"
            cur_p = b.add_lut(nm_out, sigs_k, tt)
            ring_count += 1
        wtrue[0] = cur_p

        # Propagate wtrue[s_next] = E_s | (Z_s & wtrue[s]) for s = 0 .. S-2
        for s_idx in range(0, S - 1):
            zrs, trs = seg_Z_parts(s_idx)
            eks = seg_E_kind[s_idx]
            w_in = wtrue[s_idx]
            sigs_k = list(dict.fromkeys(list(eks[1:]) + ([zrs] if zrs else []) + trs + [w_in]))
            if len(sigs_k) > 6:
                zs = get_Z_single(s_idx)
                zrs, trs = zs, []
                sigs_k = list(dict.fromkeys(list(eks[1:]) + [zs, w_in]))
            if len(sigs_k) > 6:
                es = get_E_single(s_idx)
                eks = ("single", es)
                sigs_k = list(dict.fromkeys([es, zrs, w_in]))
            tt = 0
            m = len(sigs_k)
            for idx in range(1 << m):
                env = {sigs_k[j]: (idx >> j) & 1 for j in range(m)}
                val = eval_E(eks, env) | (eval_Z(zrs, trs, env) & env[w_in])
                tt |= val << idx
            wtrue[s_idx + 1] = b.add_lut(f"wtrue_{s_idx + 1}", sigs_k, tt)
            ring_count += 1

    # Step 4: Build W nodes and grant[0..127]
    w_count = 0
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
                w_count += 1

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
                r0, r1, u2 = req_names[0], req_names[1], um[2]
                fis = [pi, ri, u2, w_sig, r0, r1]
                tt = 0
                for idx in range(64):
                    vp2, vr2, vu2, vw, vr0, vr1 = [(idx >> j) & 1 for j in range(6)]
                    tt |= (vr2 & (vp2 | vu2 | (vw & (1 - vr0) & (1 - vr1)))) << idx
                b.add_lut(f"grant[{gi}]", fis, tt)
            elif i % 2 == 0:
                # Even i >= 4: fixed = {ri, um[i]}, need w & R(0, i) in <= 4 inputs
                u_i = um[i]
                cov = _can_cover_subset_4(i, w_sig, z_map, zb_list, w_map, req_names, 4)
                if cov is None:
                    return {"status": f"NO_COVER_EVEN_{s}_{i}", "partition": partition, "tails": tails}
                _, w_sigs, _ = cov
                fis = [ri, u_i] + w_sigs
                m = len(fis)
                tt = 0
                for idx in range(1 << m):
                    env = {fis[j]: (idx >> j) & 1 for j in range(m)}
                    w_term = 1
                    for ws in w_sigs:
                        if ws.startswith("req["):
                            w_term &= (1 - env[ws])
                        else:
                            w_term &= env[ws]
                    val = env[ri] & (env[u_i] | w_term)
                    tt |= val << idx
                b.add_lut(f"grant[{gi}]", fis, tt)
            else:
                # Odd i >= 3: fixed = {ri, pi, req_names[i-1], um[i-1]} (+ p[2] if i==3 and not u_absorbed_p2!)
                u_prev = um[i - 1]
                r_prev = req_names[i - 1]
                if i == 3 and not u_absorbed_p2:
                    # grant[3] needs p2 too: {p2, p3, r2, r3, u2} = 5 inputs -> only 1 input left (W_3)!
                    p2 = f"priority[{s0 + 2}]"
                    cov = _can_cover_subset_4(3, w_sig, z_map, zb_list, w_map, req_names, 1)
                    if cov is None:
                        return {"status": f"NO_COVER_ODD3_{s}", "partition": partition, "tails": tails}
                    _, w_sigs, _ = cov
                    fis = [p2, pi, r_prev, ri, u_prev] + w_sigs
                    m = len(fis)
                    tt = 0
                    for idx in range(1 << m):
                        env = {fis[j]: (idx >> j) & 1 for j in range(m)}
                        val = env[ri] & (env[pi] | ((1 - env[r_prev]) & (env[p2] | env[u_prev] | env[w_sigs[0]])))
                        tt |= val << idx
                    b.add_lut(f"grant[{gi}]", fis, tt)
                else:
                    # Try covering R(0, i-1) or R(0, i) in <= 2 inputs
                    cov_a = _can_cover_subset_4(i - 1, w_sig, z_map, zb_list, w_map, req_names, 2)
                    cov_b = _can_cover_subset_4(i, w_sig, z_map, zb_list, w_map, req_names, 2)
                    cands = [c for c in (cov_a, cov_b) if c is not None]
                    if not cands:
                        return {"status": f"NO_COVER_ODD_{s}_{i}", "partition": partition, "tails": tails}
                    cov = min(cands, key=lambda c: len(c[1]))
                    _, w_sigs, _ = cov
                    fis = [pi, r_prev, ri, u_prev] + w_sigs
                    m = len(fis)
                    tt = 0
                    for idx in range(1 << m):
                        env = {fis[j]: (idx >> j) & 1 for j in range(m)}
                        w_term = 1
                        for ws in w_sigs:
                            if ws.startswith("req["):
                                w_term &= (1 - env[ws])
                            else:
                                w_term &= env[ws]
                        val = env[ri] & (env[pi] | ((1 - env[r_prev]) & (env[u_prev] | w_term)))
                        tt |= val << idx
                    b.add_lut(f"grant[{gi}]", fis, tt)

    # Step 5: Build anyGrant (with greedy Z-packing if > 6 inputs)
    any_pos: List[str] = []
    any_neg: List[str] = []
    for s_idx in range(S):
        zr, tr = seg_Z_parts(s_idx)
        # Check if Zfull_{s_idx} was already created!
        zf = f"Zfull_{s_idx}"
        if zf in b.defined:
            any_pos.append(zf)
        else:
            if zr is not None:
                any_pos.append(zr)
            any_neg.extend(tr)

    ag_helper_count = 0
    # Reduce (any_pos, any_neg) down to <= 6 inputs
    idx_ag = 0
    while len(any_pos) + len(any_neg) > 6:
        take_neg = any_neg[:6]
        rem_cap = 6 - len(take_neg)
        take_pos = any_pos[:rem_cap]
        any_neg = any_neg[len(take_neg):]
        any_pos = any_pos[len(take_pos):]
        nm = b.add_nor(f"ag_z_{idx_ag}", take_pos, take_neg)
        any_pos.append(nm)
        ag_helper_count += 1
        idx_ag += 1

    ag_fis = any_pos + any_neg
    m_ag = len(ag_fis)
    # anyGrant = 1 EXCEPT when all pos==1 and all neg==0
    zero_idx = 0
    for j in range(len(any_pos)):
        zero_idx |= 1 << j
    ag_tt = ((1 << (1 << m_ag)) - 1) ^ (1 << zero_idx)
    b.add_lut("anyGrant", ag_fis, ag_tt)

    total_luts = len(b.nodes)
    helper_luts = total_luts - 129
    if out_path is not None:
        b.write(out_path)

    return {
        "status": "BUILT",
        "partition": partition,
        "tails": tails,
        "S": S,
        "total_luts": total_luts,
        "helper_luts": helper_luts,
        "breakdown": {
            "u": u_count,
            "z": z_count,
            "zb": zb_count,
            "ring": ring_count,
            "W": w_count,
            "anyGrant_helpers": ag_helper_count,
        },
        "path": str(out_path) if out_path else None,
    }


# ---------------------------------------------------------------------------
# ABC & PySAT Exact Seam Resynthesis on pr104_arbiter_size_2027.blif
# ---------------------------------------------------------------------------

def run_abc_resynthesis_probes(in_blif: Path) -> List[Dict[str, object]]:
    """Test ABC mfs2 and lutpack (with lut6.lutlib) on in_blif."""
    CAND_DIR.mkdir(parents=True, exist_ok=True)
    lf = to_fwd(LUT6_LIB)
    bf = to_fwd(in_blif)
    af = to_fwd(AIG_PATH)
    results = []

    scripts = [
        ("mfs2_deep", f"read_lut {lf}; read {bf}; mfs2 -W 10 -F 100 -D 0 -M 1000 -L 100 -C 0 -e -l -d -a -v"),
        ("lutpack_n6_z", f"read_lut {lf}; read {bf}; lutpack -N 6 -Q 4 -S 3 -L 100 -z -v"),
        ("mfs2_then_lutpack", f"read_lut {lf}; read {bf}; mfs2 -W 10 -F 100 -D 0 -M 1000 -L 100 -C 0 -e -l -d -a; lutpack -N 6 -Q 4 -S 3 -L 100 -v"),
        ("if_k6_a", f"read_lut {lf}; read {bf}; st; if -K 6 -a"),
        ("resyn2_if_k6", f"read_lut {lf}; read {bf}; st; resyn2; if -K 6 -a"),
    ]
    for name, script in scripts:
        out_p = CAND_DIR / f"abc_{name}.blif"
        of = to_fwd(out_p)
        cmd = f"{script}; write_blif {of}; print_stats; cec {af} {of}"
        proc = subprocess.run([str(ABC_EXE), "-c", cmd], capture_output=True, text=True, timeout=120)
        out = (proc.stdout or "") + ("\n" + proc.stderr if proc.stderr else "")
        stats_line = ""
        cec_line = ""
        nd = None
        lev = None
        for line in out.splitlines():
            s = line.strip()
            if "i/o =" in s and "nd =" in s:
                stats_line = s
                toks = s.replace("=", " = ").split()
                for idx, tok in enumerate(toks):
                    if tok == "nd" and idx + 2 < len(toks) and toks[idx + 1] == "=":
                        nd = int(toks[idx + 2])
                    elif tok == "lev" and idx + 2 < len(toks) and toks[idx + 1] == "=":
                        lev = int(toks[idx + 2])
            if "Networks are" in s:
                cec_line = s
        results.append({
            "probe": name,
            "nd": nd,
            "lev": lev,
            "equivalent": "Networks are equivalent" in out,
            "print_stats": stats_line,
            "cec": cec_line,
            "blif": str(out_p) if out_p.exists() else None,
        })
    return results


def run_pysat_seam_resynthesis(in_blif: Path) -> Dict[str, object]:
    """
    Run exact PySAT (Cadical195) TFI-SDC / TFO-ODC + CEGAR k -> k-1 LUT-6 resynthesis
    on key seam windows, ring nodes, anyGrant, and under-filled LUTs of pr104.
    """
    t0 = time.time()
    circ = satmod.BlifCircuit.parse(in_blif)
    ctx = satmod.CircuitSatContext(circ)
    assert ctx.verify_cnf_vs_sim(20), "CNF verification failed"

    # Candidate windows around ring seam, anyGrant, z1_63, underfilled W's, and u0_2/u1_2
    windows: List[Tuple[str, Set[str]]] = [
        ("seam_z1_63_ring", {"z1_63", "wtrue_0", "wtrue_1", "anyGrant"}),
        ("seam_z1_63_g127", {"z1_63", "wtrue_0", "grant[126]", "grant[127]"}),
        ("seam_wtrue0_g0_g1", {"wtrue_0", "grant[0]", "grant[1]"}),
        ("seam_wtrue1_g63_g64", {"wtrue_1", "grant[63]", "grant[64]"}),
        ("seam_u0_2_W0_3", {"u0_2", "W0_3", "grant[3]", "grant[4]"}),
        ("seam_W0_3_g3_g4_g5", {"W0_3", "grant[3]", "grant[4]", "grant[5]"}),
        ("seam_W0_23_g23_g24", {"W0_23", "grant[23]", "grant[24]"}),
        ("seam_W1_3_g66_g67", {"W1_3", "grant[66]", "grant[67]"}),
        ("seam_z0_6_W0_3_g6", {"W0_3", "z0_6", "grant[6]"}),
        ("seam_z1_61_z1_63_anyGrant", {"z1_61", "z1_63", "anyGrant"}),
        ("seam_z0_61_z1_63_w0_w1_ag", {"z0_61", "z1_63", "wtrue_0", "wtrue_1", "anyGrant"}),
    ]

    cegar_results: List[Dict[str, object]] = []
    found_improvements: List[Dict[str, object]] = []

    for label, W in windows:
        if not W.issubset(circ.nodes.keys()):
            continue
        synth = satmod.ExactCegarSynthesizer(ctx, W)
        k = len(W)
        res = synth.synthesize(r=k - 1, max_fanin=6, max_cegar_iters=60, time_limit_s=6.0)
        entry = {
            "window_name": label,
            "nodes": sorted(W),
            "k": k,
            "target_r": k - 1,
            "n_inputs": len(synth.X),
            "p_outputs": len(synth.Y),
            "is_convex": synth.is_convex,
            "status": res["status"],
            "iters": res["iters"],
            "num_cex": res["num_cex"],
            "elapsed_s": res["elapsed_s"],
        }
        cegar_results.append(entry)
        if res["status"] == "FOUND_REPLACEMENT":
            found_improvements.append({"window": label, "res": res})

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "cegar_windows_tested": len(cegar_results),
        "cegar_results": cegar_results,
        "found_improvements": found_improvements,
    }


def main() -> None:
    t_start = time.time()
    CAND_DIR.mkdir(parents=True, exist_ok=True)

    print("=== 1. Dissecting pr104_arbiter_size_2027.blif ===")
    dissect = dissect_pr104()
    print("Dissection:", json.dumps({
        k: v for k, v in dissect.items() if k != "underfilled_le4_helpers"
    }, indent=2))
    print(f"Under-filled helpers (<=4 inputs): {len(dissect['underfilled_le4_helpers'])}")

    pr104_verify = run_abc_verify(PR104_BLIF)
    print("PR104 ABC verify:", pr104_verify["print_stats"], "|", pr104_verify["cec"])

    print("\n=== 2. Sweeping Parameterized 5-Aligned Cyclic Ring Generator ===")
    # Partitions covering S=2,3,4,5 + requested partitions + 5-aligned variants
    configs: List[Tuple[str, List[int], List[int], bool, bool]] = [
        # S=2
        ("S2_63_65_dp", [63, 65], [2, 2], True, False),
        ("S2_63_65_fixed", [63, 65], [2, 2], False, False),
        ("S2_64_64_t22_dp", [64, 64], [2, 2], True, False),
        ("S2_64_64_t13_dp", [64, 64], [1, 3], True, False),
        ("S2_64_64_t31_dp", [64, 64], [3, 1], True, False),
        ("S2_65_63_dp", [65, 63], [2, 2], True, False),
        ("S2_61_67_t02_dp", [61, 67], [0, 2], True, False),
        ("S2_60_68_t22_dp", [60, 68], [2, 2], True, False),
        ("S2_55_73_t22_dp", [55, 73], [2, 2], True, False),
        ("S2_53_75_t22_dp", [53, 75], [2, 2], True, False),
        ("S2_51_77_t22_dp", [51, 77], [2, 2], True, False),
        ("S2_45_83_t22_dp", [45, 83], [2, 2], True, False),
        # S=3
        ("S3_43_43_42_t111", [43, 43, 42], [1, 1, 1], True, False),
        ("S3_43_43_42_t021", [43, 43, 42], [0, 2, 1], True, False),
        ("S3_41_41_46_t001", [41, 41, 46], [0, 0, 1], True, False),
        ("S3_45_45_38_t002", [45, 45, 38], [0, 0, 2], True, False),
        ("S3_43_45_40_t201", [43, 45, 40], [2, 0, 1], True, False),
        # S=4
        ("S4_32_32_32_32_t1100", [32, 32, 32, 32], [1, 1, 0, 0], True, False),
        ("S4_31_31_33_33_t0011", [31, 31, 33, 33], [0, 0, 1, 1], True, False),
        ("S4_31_31_31_35_t0002", [31, 31, 31, 35], [0, 0, 0, 2], True, False),
        ("S4_35_35_35_23_t0002", [35, 35, 35, 23], [0, 0, 0, 2], True, False),
        ("S4_30_30_35_33_t0001", [30, 30, 35, 33], [0, 0, 0, 1], True, False),
        # S=5
        ("S5_25_25_25_25_28_t00001", [25, 25, 25, 25, 28], [0, 0, 0, 0, 1], True, False),
        ("S5_25_25_25_27_26_t00010", [25, 25, 25, 27, 26], [0, 0, 0, 1, 0], True, False),
        ("S5_25_25_27_25_26_t00100", [25, 25, 27, 25, 26], [0, 0, 1, 0, 0], True, False),
        ("S5_25_30_25_25_23_t00001", [25, 30, 25, 25, 23], [0, 0, 0, 0, 1], True, False),
    ]

    ring_results: List[Dict[str, object]] = []
    best_ring_entry: Optional[Dict[str, object]] = None

    for cname, part, tails, use_dp, u_abs in configs:
        out_p = CAND_DIR / f"ring_{cname}.blif"
        res = generate_ring_arbiter(part, tails, use_dp=use_dp, u_absorbed_p2=u_abs, out_path=out_p)
        if res["status"] == "BUILT":
            v = run_abc_verify(out_p)
            res["abc"] = v
            print(
                f"  {cname:26s} | LUTs={res['total_luts']} (helpers={res['helper_luts']}, {res['breakdown']}) "
                f"| eq={v['equivalent']} | {v['print_stats']}"
            )
            if v["equivalent"]:
                if best_ring_entry is None or (res["total_luts"], res["abc"]["lev"]) < (
                    best_ring_entry["total_luts"], best_ring_entry["abc"]["lev"]
                ):
                    best_ring_entry = res
        else:
            print(f"  {cname:26s} | FAILED: {res['status']}")
        ring_results.append(res)

    print("\n=== 3. Running ABC mfs2 / lutpack Probes on pr104 ===")
    abc_probes = run_abc_resynthesis_probes(PR104_BLIF)
    for p in abc_probes:
        print(f"  {p['probe']:20s} | eq={p['equivalent']} | {p['print_stats']} | {p['cec']}")

    print("\n=== 4. Running PySAT Exact Seam Resynthesis on pr104 ===")
    sat_res = run_pysat_seam_resynthesis(PR104_BLIF)
    for c in sat_res["cegar_results"]:
        print(
            f"  {c['window_name']:28s} | k={c['k']}->r={c['target_r']} | X={c['n_inputs']},Y={c['p_outputs']} "
            f"| {c['status']} (iters={c['iters']}, cex={c['num_cex']}, {c['elapsed_s']}s)"
        )

    # Check if any candidate achieved <= 236 LUT-6 and equivalence
    all_equiv_candidates: List[Dict[str, object]] = []
    for r in ring_results:
        if r.get("status") == "BUILT" and r.get("abc", {}).get("equivalent"):
            all_equiv_candidates.append({
                "source": "ring_generator",
                "partition": r["partition"],
                "tails": r["tails"],
                "nd": r["abc"]["nd"],
                "lev": r["abc"]["lev"],
                "blif": r["path"],
                "print_stats": r["abc"]["print_stats"],
                "cec": r["abc"]["cec"],
            })
    for p in abc_probes:
        if p.get("equivalent") and p.get("nd") is not None:
            all_equiv_candidates.append({
                "source": f"abc_{p['probe']}",
                "nd": p["nd"],
                "lev": p["lev"],
                "blif": p["blif"],
                "print_stats": p["print_stats"],
                "cec": p["cec"],
            })

    all_equiv_candidates.sort(key=lambda x: (x["nd"], x["lev"]))
    best_overall = all_equiv_candidates[0] if all_equiv_candidates else None
    beat_236 = best_overall is not None and best_overall["nd"] <= 236

    if beat_236:
        src_p = Path(best_overall["blif"])
        BEST_BLIF_PATH.write_text(src_p.read_text(encoding="utf-8"), encoding="utf-8")
        best_verify = run_abc_verify(BEST_BLIF_PATH)
    else:
        best_verify = None
        if BEST_BLIF_PATH.exists():
            BEST_BLIF_PATH.unlink()

    summary = {
        "benchmark": "arbiter",
        "baseline_blif": str(PR104_BLIF),
        "baseline_abc": pr104_verify,
        "target_lut6": 236,
        "dissection": dissect,
        "ring_sweep_count": len(ring_results),
        "ring_results": ring_results,
        "abc_probes": abc_probes,
        "pysat_seam_resynthesis": sat_res,
        "best_equivalent_candidate": best_overall,
        "achieved_le_236": beat_236,
        "best_blif_saved": str(BEST_BLIF_PATH) if beat_236 else None,
        "best_blif_abc_verify": best_verify,
        "total_elapsed_s": round(time.time() - t_start, 3),
    }
    RESULT_JSON_PATH.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nSaved results JSON to {RESULT_JSON_PATH}")
    print(f"Best equivalent candidate: {best_overall}")
    print(f"Achieved <= 236: {beat_236}")


if __name__ == "__main__":
    main()
