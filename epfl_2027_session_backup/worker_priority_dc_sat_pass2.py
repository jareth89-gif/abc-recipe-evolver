#!/usr/bin/env python3
"""
Pass 2 DC-Aware SAT Collapse & Depth-11 Search for EPFL priority:
1. Check on pr106_priority_size_2027.blif (69 LUT-6 / 11 lev) whether any 68-LUT-6
   replacement exists with lev <= 11 (exact level-constrained CEGAR).
2. Run Pass 2 on priority_dc_sat_best.blif (68 LUT-6 / 12 lev) targeting the 3
   remaining under-filled LUTs (P[6], P[2], F), their 3/4/5-LUT neighborhood cones,
   and M[1..31] + Stage 3/4/5 cones with a 30s per-window CEGAR limit to attempt 68 -> 67.
3. Verify any improved file (<= 67 LUT-6 or 68 LUT-6 / <= 11 lev) with stock abc.exe.
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
import threading
import time
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

from pysat.solvers import Cadical195, Glucose42

from worker_priority_dc_sat import (
    ABC_EXE,
    AIG_PATH,
    BLIF_PATH as ORIG_69_BLIF,
    BEST_BLIF_PATH as BEST_68_BLIF,
    OUT_DIR,
    BlifCircuit,
    CircuitSatContext,
    ExactCegarSynthesizer,
    encode_lut_clauses,
    write_blif_with_replacement,
)

PASS2_BEST_BLIF = OUT_DIR / "priority_dc_sat_pass2_best.blif"
PASS2_JSON = OUT_DIR / "priority_dc_sat_pass2_result.json"


class LevelConstrainedCegar(ExactCegarSynthesizer):
    """ExactCegarSynthesizer extended with optional max-circuit-level constraints."""

    def __init__(self, ctx: CircuitSatContext, W: Set[str], max_circuit_lev: Optional[int] = None):
        super().__init__(ctx, W)
        self.max_circuit_lev = max_circuit_lev
        self.orig_lvl: Dict[str, int] = {pi: 0 for pi in self.circ.inputs}
        for n in self.circ.topo_order:
            self.orig_lvl[n] = self.circ.nodes[n].level

        # Longest remaining path from each node to any PO in the original circuit
        self.rem_depth: Dict[str, int] = {}
        for n in reversed(self.circ.topo_order):
            fos = self.circ.nodes[n].fanouts
            if not fos:
                self.rem_depth[n] = 0
            else:
                self.rem_depth[n] = 1 + max(self.rem_depth[fo] for fo in fos)

    def _solve_synthesizer(
        self,
        r: int,
        max_fanin: int,
        cex_list: List[Tuple[Tuple[int, ...], List[Tuple[int, ...]]]],
        timeout_s: float,
    ) -> Tuple[str, Optional[Dict[str, object]]]:
        if self.max_circuit_lev is None:
            return super()._solve_synthesizer(r, max_fanin, cex_list, timeout_s)

        n = len(self.X)
        p = len(self.Y)
        nv = 1
        clauses: List[List[int]] = []

        def new_v() -> int:
            nonlocal nv
            v = nv
            nv += 1
            return v

        sel: List[List[List[int]]] = []
        tt: List[List[int]] = []
        for j in range(r):
            num_src = 1 + n + j
            j_sel: List[List[int]] = []
            for s in range(max_fanin):
                s_vars = [new_v() for _ in range(num_src)]
                clauses.append(list(s_vars))
                for a in range(num_src):
                    for b in range(a + 1, num_src):
                        clauses.append([-s_vars[a], -s_vars[b]])
                j_sel.append(s_vars)
            for s in range(max_fanin - 1):
                for a in range(1, num_src):
                    for b in range(0, a + 1):
                        clauses.append([-j_sel[s][a], -j_sel[s + 1][b]])
            sel.append(j_sel)
            tt.append([new_v() for _ in range(1 << max_fanin)])

        num_osrc = 2 + n + r
        out_sel: List[List[int]] = []
        for l in range(p):
            ov = [new_v() for _ in range(num_osrc)]
            clauses.append(list(ov))
            for a in range(num_osrc):
                for b in range(a + 1, num_osrc):
                    clauses.append([-ov[a], -ov[b]])
            out_sel.append(ov)

        # Level constraints: lut_le[j][d] means level(__syn_j) <= d, for d in 1..D
        D = self.max_circuit_lev
        lut_le: List[Dict[int, int]] = []
        for j in range(r):
            dmap = {d: new_v() for d in range(1, D + 1)}
            for d in range(1, D):
                clauses.append([-dmap[d], dmap[d + 1]])
            clauses.append([dmap[D]])  # At least <= D
            lut_le.append(dmap)

            num_src = 1 + n + j
            for s in range(max_fanin):
                for xi_idx in range(n):
                    lx = self.orig_lvl[self.X[xi_idx]]
                    sv = sel[j][s][1 + xi_idx]
                    if lx >= D:
                        clauses.append([-sv])
                    else:
                        for d in range(1, lx + 1):
                            clauses.append([-sv, -dmap[d]])
                for pj in range(j):
                    sv = sel[j][s][1 + n + pj]
                    clauses.append([-sv, -dmap[1]])  # cannot be level 1 if using another LUT
                    for d in range(2, D + 1):
                        clauses.append([-sv, -dmap[d], lut_le[pj][d - 1]])

        for l in range(p):
            y_name = self.Y[l]
            max_y_lev = self.max_circuit_lev - self.rem_depth[y_name]
            for xi_idx in range(n):
                if self.orig_lvl[self.X[xi_idx]] > max_y_lev:
                    clauses.append([-out_sel[l][2 + xi_idx]])
            for j in range(r):
                if max_y_lev < 1:
                    clauses.append([-out_sel[l][2 + n + j]])
                else:
                    clauses.append([-out_sel[l][2 + n + j], lut_le[j][min(max_y_lev, D)]])

        for x_vec, perm in cex_list:
            if not perm:
                return "UNSAT", None
            lut_vals = [new_v() for _ in range(r)]
            for j in range(r):
                port_vals = [new_v() for _ in range(max_fanin)]
                for s in range(max_fanin):
                    pv = port_vals[s]
                    clauses.append([-sel[j][s][0], -pv])
                    for xi_idx in range(n):
                        sv = sel[j][s][1 + xi_idx]
                        clauses.append([-sv, pv] if x_vec[xi_idx] == 1 else [-sv, -pv])
                    for pj in range(j):
                        sv = sel[j][s][1 + n + pj]
                        lv = lut_vals[pj]
                        clauses.append([-sv, -lv, pv])
                        clauses.append([-sv, lv, -pv])
                for idx in range(1 << max_fanin):
                    lits = [(-port_vals[s] if ((idx >> s) & 1) else port_vals[s]) for s in range(max_fanin)]
                    clauses.append(lits + [-tt[j][idx], lut_vals[j]])
                    clauses.append(lits + [tt[j][idx], -lut_vals[j]])

            out_vals = [new_v() for _ in range(p)]
            for l in range(p):
                ov = out_vals[l]
                clauses.append([-out_sel[l][0], -ov])
                clauses.append([-out_sel[l][1], ov])
                for xi_idx in range(n):
                    sv = out_sel[l][2 + xi_idx]
                    clauses.append([-sv, ov] if x_vec[xi_idx] == 1 else [-sv, -ov])
                for j in range(r):
                    sv = out_sel[l][2 + n + j]
                    lv = lut_vals[j]
                    clauses.append([-sv, -lv, ov])
                    clauses.append([-sv, lv, -ov])

            if len(perm) < (1 << p):
                all_tuples = set(itertools.product((0, 1), repeat=p))
                for fb in (all_tuples - set(perm)):
                    clauses.append([(-out_vals[l] if fb[l] else out_vals[l]) for l in range(p)])

        with Glucose42(bootstrap_with=clauses) as s:
            timer = threading.Timer(timeout_s, s.interrupt)
            timer.start()
            try:
                res = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if res is None:
                return "TIMEOUT", None
            if res is False:
                return "UNSAT", None
            model = set(s.get_model())

        lut_defs: List[Dict[str, object]] = []
        for j in range(r):
            num_src = 1 + n + j
            chosen_srcs = [next(a for a in range(num_src) if sel[j][s_idx][a] in model) for s_idx in range(max_fanin)]
            tt_val = 0
            for idx in range(1 << max_fanin):
                if tt[j][idx] in model:
                    tt_val |= 1 << idx
            used_positions = [s_idx for s_idx, src in enumerate(chosen_srcs) if src != 0]
            fanin_names = [
                (self.X[chosen_srcs[s_idx] - 1] if chosen_srcs[s_idx] <= n else f"__syn_{chosen_srcs[s_idx] - 1 - n}")
                for s_idx in used_positions
            ]
            proj_tt = 0
            for p_idx in range(1 << len(used_positions)):
                full_idx = 0
                for bit_i, s_idx in enumerate(used_positions):
                    if (p_idx >> bit_i) & 1:
                        full_idx |= 1 << s_idx
                if (tt_val >> full_idx) & 1:
                    proj_tt |= 1 << p_idx
            lut_defs.append({"name": f"__syn_{j}", "fanins": fanin_names, "tt": proj_tt})

        out_map: List[Dict[str, object]] = []
        for l in range(p):
            picked = next(a for a in range(num_osrc) if out_sel[l][a] in model)
            if picked == 0:
                out_map.append({"y": self.Y[l], "kind": "const", "val": 0})
            elif picked == 1:
                out_map.append({"y": self.Y[l], "kind": "const", "val": 1})
            elif picked <= n + 1:
                out_map.append({"y": self.Y[l], "kind": "wire", "src": self.X[picked - 2]})
            else:
                out_map.append({"y": self.Y[l], "kind": "lut", "src": f"__syn_{picked - 2 - n}"})
        return "SAT", {"luts": lut_defs, "outputs": out_map}


def run_abc_pass2_verify(cand_path: Path) -> Dict[str, object]:
    c_fwd = str(cand_path).replace("\\", "/")
    aig_fwd = str(AIG_PATH).replace("\\", "/")
    orig_fwd = str(ORIG_69_BLIF).replace("\\", "/")
    cmd = f"read {c_fwd}; topo; print_stats; print_fanio; cec {aig_fwd} {c_fwd}; cec {orig_fwd} {c_fwd}"
    proc = subprocess.run([str(ABC_EXE), "-c", cmd], capture_output=True, text=True, check=False)
    return {
        "returncode": proc.returncode,
        "command": f'{ABC_EXE} -c "{cmd}"',
        "stdout": proc.stdout,
        "stderr": proc.stderr,
        "both_equivalent": proc.stdout.count("Networks are equivalent") == 2,
    }


def enumerate_neighborhood_cones(circ: BlifCircuit, seeds: Set[str], max_k: int = 4, max_x: int = 14) -> List[Set[str]]:
    """Find convex connected 3- and 4-LUT cones touching at least one seed LUT."""
    po_set = set(circ.outputs)
    adj: Dict[str, Set[str]] = {n: set() for n in circ.nodes}
    for n, nd in circ.nodes.items():
        for fi in nd.fanins:
            if fi in circ.nodes:
                adj[n].add(fi)
                adj[fi].add(n)

    found: Set[frozenset[str]] = set()
    frontier: Set[frozenset[str]] = {frozenset([s]) for s in seeds if s in circ.nodes}
    for sz in range(2, max_k + 1):
        next_front: Set[frozenset[str]] = set()
        for fs in frontier:
            nbrs = set()
            for u in fs:
                nbrs |= adj[u]
            for v in nbrs:
                if v not in fs:
                    nfs = fs | {v}
                    next_front.add(nfs)
                    if sz >= 3:
                        found.add(nfs)
        frontier = next_front

    valid: List[Set[str]] = []
    for fs in sorted(found, key=lambda s: (len(s), sorted(s))):
        W = set(fs)
        X_set: Set[str] = set()
        for w in W:
            for fi in circ.nodes[w].fanins:
                if fi not in W:
                    X_set.add(fi)
        if len(X_set) > max_x:
            continue
        Y_set = {w for w in W if w in po_set or any(fo not in W for fo in circ.nodes[w].fanouts)}
        if len(Y_set) > 3:
            continue
        non_po_Y = {y for y in Y_set if y not in po_set}
        non_po_tfo = circ.tfo_cone(non_po_Y) - W
        if X_set & non_po_tfo:
            continue
        valid.append(W)
    return valid


def main() -> None:
    t0 = time.time()

    report: Dict[str, object] = {
        "depth11_search_on_orig69": [],
        "pass2_68to67_on_best68": {
            "underfilled_luts": {},
            "fanout1_collapse": [],
            "targeted_30s_windows": [],
            "neighborhood_cones_summary": {},
        },
        "best_lev11_68_candidate": None,
        "best_67_candidate": None,
        "abc_verification": None,
    }

    # =========================================================================
    # PART A: Check on orig69 (69 LUT-6 / 11 lev) for 68 LUT-6 with lev <= 11
    # =========================================================================
    print("=== PART A: Checking pr106_priority_size_2027.blif (69 LUT-6 / 11 lev) for 68 LUT-6 with lev <= 11 ===")
    circ69 = BlifCircuit.parse(ORIG_69_BLIF)
    ctx69 = CircuitSatContext(circ69)
    assert ctx69.verify_cnf_vs_sim(50)

    depth11_windows = [
        ("new_F_hi + P[3] + new_new_n185 (lev<=11)", {"new_F_hi", "P[3]", "new_new_n185"}),
        ("new_F_hi + F + P[3] + new_new_n185 (lev<=11)", {"new_F_hi", "F", "P[3]", "new_new_n185"}),
        ("new_F_hi + P[3] + new_new_n185 + new_new_n166 (lev<=11)", {"new_F_hi", "P[3]", "new_new_n185", "new_new_n166"}),
        ("new_F_hi + P[3] + new_new_n185 + P[4] (lev<=11)", {"new_F_hi", "P[3]", "new_new_n185", "P[4]"}),
        ("new_F_hi + P[3] + new_new_n185 + new_new_n176 (lev<=11)", {"new_F_hi", "P[3]", "new_new_n185", "new_new_n176"}),
        ("new_F_hi + P[3] + new_new_n185 + new_new_n182 (lev<=11)", {"new_F_hi", "P[3]", "new_new_n185", "new_new_n182"}),
        ("new_F_hi + P[6] + P[5] + new_new_n148 + new_new_n154 (lev<=11)", {"new_F_hi", "P[6]", "P[5]", "new_new_n148", "new_new_n154"}),
        ("Stage1+2: P[6] + P[5] + new_new_n142 + new_new_n148 + new_new_n154 (lev<=11)", {"P[6]", "P[5]", "new_new_n142", "new_new_n148", "new_new_n154"}),
        ("Stage3+4: n166 + n176 + n182 + P[4] + n185 + P[3] (lev<=11)", {"new_new_n166", "new_new_n176", "new_new_n182", "P[4]", "new_new_n185", "P[3]"}),
        ("Stage5+6: n192 + n194 + n197 + n199 + P[2] + P[1] + P[0] (lev<=11)", {"new_new_n192", "new_new_n194", "new_new_n197", "new_new_n199", "P[2]", "P[1]", "P[0]"}),
    ]

    best_lev11 = None
    for label, W in depth11_windows:
        k = len(W)
        syn = LevelConstrainedCegar(ctx69, W, max_circuit_lev=11)
        res = syn.synthesize(r=k - 1, max_fanin=6, max_cegar_iters=250, time_limit_s=30.0)
        res["label"] = label
        res["k"] = k
        report["depth11_search_on_orig69"].append(res)
        print(f"  [{label}] ({k}->{k-1}, |X|={len(syn.X)}, |Y|={len(syn.Y)}) => {res['status']} in {res['elapsed_s']}s (cex={res['num_cex']})")
        if res["status"] == "FOUND_REPLACEMENT" and best_lev11 is None:
            best_lev11 = {
                "remove_nodes": sorted(W),
                "luts": res["candidate"]["luts"],
                "outputs": res["candidate"]["outputs"],
                "detail": res,
            }
            report["best_lev11_68_candidate"] = best_lev11

    # =========================================================================
    # PART B: Pass 2 on priority_dc_sat_best.blif (68 LUT-6 / 12 lev) -> 67 LUT-6
    # =========================================================================
    print("\n=== PART B: Pass 2 on priority_dc_sat_best.blif (68 LUT-6 / 12 lev) attempting 68 -> 67 ===")
    circ68 = BlifCircuit.parse(BEST_68_BLIF)
    ctx68 = CircuitSatContext(circ68)
    assert ctx68.verify_cnf_vs_sim(50)

    underfilled68 = [n for n in circ68.topo_order if len(circ68.nodes[n].fanins) < 6]
    report["pass2_68to67_on_best68"]["underfilled_luts"] = {n: circ68.nodes[n].fanins for n in underfilled68}
    print(f"  68-LUT netlist underfilled LUTs: {[(n, len(circ68.nodes[n].fanins)) for n in underfilled68]}")

    # Check fanout-1 edges in circ68 (especially involving new_F_hi, P[3], P[6], P[2], F)
    fanout1_68 = [n for n in circ68.topo_order if len(circ68.nodes[n].fanouts) == 1 and n not in circ68.outputs]
    best_67 = None
    for u in fanout1_68:
        v = circ68.nodes[u].fanouts[0]
        # Focus on edges touched or adjacent to modified cones + all standard ones
        W = {u, v}
        X, Y, _ = ctx68.window_interface(W)
        res = ctx68.check_1lut_window_candidates(W, v, X, max_inputs=6)
        res["u"] = u
        res["v"] = v
        report["pass2_68to67_on_best68"]["fanout1_collapse"].append(res)
        if res["status"] == "FOUND_1LUT":
            print(f"  [68->67 2->1 FOUND] {u} -> {v} over {res['replacement_inputs']}")
            best_67 = {
                "remove_nodes": sorted(W),
                "luts": [{"name": "__syn_0", "fanins": res["replacement_inputs"], "tt": res["replacement_tt"]}],
                "outputs": [{"y": v, "kind": "lut", "src": "__syn_0"}],
                "detail": res,
            }
            break
    print(f"  Fanout-1 collapse check on 68-LUT netlist: {len(fanout1_68)} edges -> {'FOUND' if best_67 else 'all UNSAT_ALL'}")

    # Targeted 30s CEGAR windows on 68-LUT netlist
    pass2_windows = [
        ("F + P[2] + P[1] + P[0]", {"F", "P[2]", "P[1]", "P[0]"}),
        ("F + new_F_hi + P[2]", {"F", "new_F_hi", "P[2]"}),
        ("F + new_F_hi + P[3]", {"F", "new_F_hi", "P[3]"}),
        ("F + new_F_hi + P[2] + P[1] + P[0]", {"F", "new_F_hi", "P[2]", "P[1]", "P[0]"}),
        ("F + new_F_hi + P[3] + P[2]", {"F", "new_F_hi", "P[3]", "P[2]"}),
        ("P[6] + new_new_n148 + new_new_n154", {"P[6]", "new_new_n148", "new_new_n154"}),
        ("P[6] + P[5] + new_new_n148 + new_new_n154", {"P[6]", "P[5]", "new_new_n148", "new_new_n154"}),
        ("P[6] + P[5] + new_new_n142 + new_new_n148 + new_new_n154", {"P[6]", "P[5]", "new_new_n142", "new_new_n148", "new_new_n154"}),
        ("P[6] + P[5] + new_F_hi + F", {"P[6]", "P[5]", "new_F_hi", "F"}),
        ("P[6] + P[5] + new_F_hi + P[3]", {"P[6]", "P[5]", "new_F_hi", "P[3]"}),
        ("P[2] + new_new_n188 + new_new_n197 + new_new_n201 + new_new_n199", {"P[2]", "new_new_n188", "new_new_n197", "new_new_n201", "new_new_n199"}),
        ("P[4] + P[3] + new_F_hi", {"P[4]", "P[3]", "new_F_hi"}),
        ("P[4] + P[3] + new_F_hi + F", {"P[4]", "P[3]", "new_F_hi", "F"}),
        ("new_new_n166 + P[4] + P[3] + new_F_hi", {"new_new_n166", "P[4]", "P[3]", "new_F_hi"}),
        ("new_new_n176 + P[3] + new_F_hi", {"new_new_n176", "P[3]", "new_F_hi"}),
        ("new_new_n169 + new_new_n170 + P[3] + new_F_hi", {"new_new_n169", "new_new_n170", "P[3]", "new_F_hi"}),
        ("new_new_n167 + new_new_n168 + P[3] + new_F_hi", {"new_new_n167", "new_new_n168", "P[3]", "new_F_hi"}),
        ("new_new_n167 + new_new_n168 + P[4] + new_F_hi", {"new_new_n167", "new_new_n168", "P[4]", "new_F_hi"}),
        ("new_new_n171 + new_new_n176 + new_F_hi", {"new_new_n171", "new_new_n176", "new_F_hi"}),
        ("new_new_n177 + new_new_n182 + P[4] + P[3] + new_F_hi", {"new_new_n177", "new_new_n182", "P[4]", "P[3]", "new_F_hi"}),
        ("new_new_n161 + new_new_n166 + P[3] + new_F_hi", {"new_new_n161", "new_new_n166", "P[3]", "new_F_hi"}),
        ("P[3] + new_F_hi + new_new_n199", {"P[3]", "new_F_hi", "new_new_n199"}),
        ("P[3] + new_F_hi + new_new_n201", {"P[3]", "new_F_hi", "new_new_n201"}),
        ("P[3] + new_F_hi + new_new_n188 + P[2]", {"P[3]", "new_F_hi", "new_new_n188", "P[2]"}),
    ]

    tested_sets: Set[frozenset[str]] = set()
    for label, W in pass2_windows:
        if best_67 is not None:
            break
        tested_sets.add(frozenset(W))
        k = len(W)
        syn = ExactCegarSynthesizer(ctx68, W)
        res = syn.synthesize(r=k - 1, max_fanin=6, max_cegar_iters=300, time_limit_s=30.0)
        res["label"] = label
        res["k"] = k
        report["pass2_68to67_on_best68"]["targeted_30s_windows"].append(res)
        print(f"  [{label}] ({k}->{k-1}, |X|={len(syn.X)}, |Y|={len(syn.Y)}) => {res['status']} in {res['elapsed_s']}s (cex={res['num_cex']})")
        if res["status"] == "FOUND_REPLACEMENT":
            best_67 = {
                "remove_nodes": sorted(W),
                "luts": res["candidate"]["luts"],
                "outputs": res["candidate"]["outputs"],
                "detail": res,
            }
            break

    # Enumerate all convex 3- and 4-node neighborhood cones around P[6], P[2], F (|X| <= 13, |Y| <= 3)
    if best_67 is None:
        nbr_cones = enumerate_neighborhood_cones(circ68, {"P[6]", "P[2]", "F"}, max_k=4, max_x=13)
        nbr_cones = [W for W in nbr_cones if frozenset(W) not in tested_sets]
        print(f"\n  Enumerated {len(nbr_cones)} additional 3/4-LUT neighborhood cones around P[6], P[2], F (|X|<=13, |Y|<=3)...")
        nbr_summary = {"total": len(nbr_cones), "unsat_proven": 0, "found": 0, "timeout": 0, "details": []}
        for W in nbr_cones:
            syn = ExactCegarSynthesizer(ctx68, W)
            res = syn.synthesize(r=len(W) - 1, max_fanin=6, max_cegar_iters=250, time_limit_s=30.0)
            if res["status"] == "UNSAT_PROVEN":
                nbr_summary["unsat_proven"] += 1
            elif res["status"] == "FOUND_REPLACEMENT":
                nbr_summary["found"] += 1
                nbr_summary["details"].append({"window": sorted(W), "res": res})
                best_67 = {
                    "remove_nodes": sorted(W),
                    "luts": res["candidate"]["luts"],
                    "outputs": res["candidate"]["outputs"],
                    "detail": res,
                }
                print(f"  [NEIGHBORHOOD 68->67 FOUND] {sorted(W)}")
                break
            else:
                nbr_summary["timeout"] += 1
                nbr_summary["details"].append({"window": sorted(W), "status": res["status"], "X_size": res["n"]})
        report["pass2_68to67_on_best68"]["neighborhood_cones_summary"] = nbr_summary
        print(f"  Neighborhood summary: {nbr_summary['unsat_proven']} UNSAT_PROVEN, {nbr_summary['found']} FOUND, {nbr_summary['timeout']} timeout")

    report["best_67_candidate"] = best_67

    # =========================================================================
    # PART C: Emit & Verify Best Improved File with Stock abc.exe
    # =========================================================================
    if best_67 is not None:
        print(f"\n=== PART C: Writing <=67 LUT candidate to {PASS2_BEST_BLIF} ===")
        write_blif_with_replacement(
            circ68,
            set(best_67["remove_nodes"]),
            best_67["luts"],
            best_67["outputs"],
            PASS2_BEST_BLIF,
        )
        abc_res = run_abc_pass2_verify(PASS2_BEST_BLIF)
        report["abc_verification"] = abc_res
        print(abc_res["stdout"])
    elif best_lev11 is not None:
        print(f"\n=== PART C: Writing 68-LUT / lev<=11 candidate to {PASS2_BEST_BLIF} ===")
        write_blif_with_replacement(
            circ69,
            set(best_lev11["remove_nodes"]),
            best_lev11["luts"],
            best_lev11["outputs"],
            PASS2_BEST_BLIF,
        )
        abc_res = run_abc_pass2_verify(PASS2_BEST_BLIF)
        report["abc_verification"] = abc_res
        print(abc_res["stdout"])
    else:
        print("\n=== PART C: No <=67 LUT or 68-LUT/lev<=11 improvement found in Pass 2 ===")

    report["total_elapsed_s"] = round(time.time() - t0, 3)
    PASS2_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Saved Pass 2 report to {PASS2_JSON} ({report['total_elapsed_s']}s)")


if __name__ == "__main__":
    main()
