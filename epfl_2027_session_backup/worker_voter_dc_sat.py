#!/usr/bin/env python3
"""
Exact Don't-Care-Aware CEGAR SAT Collapse & Resynthesis for EPFL Voter (pr45_voter_size_2027.blif).

Applies the exact DC-aware CEGAR SAT method from worker_priority_dc_sat.py:
1. Prunes the 12 vacuous edges on pr45_voter_size_2027.blif (5880 -> 5868 edges) so the
   12 under-filled nodes have explicit 5-input fanin sets.
2. Uses a sound Local TFI-SDC + Full TFO-ODC Miter (1-2 hop reconvergent/group TFI +
   full TFO cone up to `maj`) so SAT checks run in milliseconds while remaining 100% sound
   on all 2^1001 inputs.
3. Phase 1: Exact local TFI-SDC + TFO-ODC profiling & 2-copy Miter 1-LUT support reduction
   on all 12 five-input nodes, all 16 nodes in the 8 two-node compressor groups, and `maj`.
4. Phase 2: Exact 2-LUT -> 1-LUT collapse tests on fanout-1 edges & 2-node group targets.
5. Phase 3: Parallel Exact CEGAR SAT (3->2 and 4->3, |X| <= 14) across all convex 3-LUT
   and 4-LUT windows anchored on the 12 five-input nodes, 8 two-node groups, and top `maj` cone.
6. Phase 4: Emits voter_dc_sat_best.blif if <= 979 LUT-6 is achieved and verifies with abc.exe
   (`topo; print_stats; print_fanio` and `cec`), saving voter_dc_sat_result.json.
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
import sys
import tempfile
import threading
import time
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

from pysat.solvers import Cadical195, Glucose42

sys.path.insert(0, str(Path(__file__).resolve().parent))
from worker_priority_dc_sat import (
    BlifCircuit,
    LutNode,
    encode_lut_clauses,
    encode_or,
    encode_xor,
    tt_to_blif_cubes,
    write_blif_with_replacement,
)
from worker_voter_subcircuit import parse_blif, prune_vacuous_inputs, write_blif

BASELINE_BLIF = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\peer_pr_baselines\pr45_voter_size_2027.blif"
)
ABC_EXE = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\abc.exe"
)
OUT_DIR = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\epfl_idea_workers"
)
BEST_BLIF_PATH = OUT_DIR / "voter_dc_sat_best.blif"
RESULT_JSON_PATH = OUT_DIR / "voter_dc_sat_result.json"

TARGET_LUTS = 979


class LocalMiterContext:
    """
    Sound localized TFI-SDC + exact full TFO-ODC Tseitin context for a window W.
    Boundary cut B is treated as unconstrained primary inputs -> any replacement proven
    UNSAT in this miter is 100% equivalent on all 2^1001 inputs of the full circuit.
    """

    def __init__(self, circ: BlifCircuit, W: Set[str], tfi_hops: int = 2, max_tfi: int = 80):
        self.circ = circ
        self.W = set(W)
        self.tfi_hops = tfi_hops
        self.max_tfi = max_tfi

        # Window interface X, Y, Z
        X_set: Set[str] = set()
        for w in self.W:
            for fi in circ.nodes[w].fanins:
                if fi not in self.W:
                    X_set.add(fi)
        po_set = set(circ.outputs)
        Y_set = {
            w
            for w in self.W
            if w in po_set or any(fo not in self.W for fo in circ.nodes[w].fanouts)
        }
        Z_set = circ.tfo_cone(Y_set) - self.W

        non_po_Y = Y_set - po_set
        non_po_tfo = circ.tfo_cone(non_po_Y) - self.W
        self.is_convex = len(X_set & non_po_tfo) == 0

        self.X = sorted(X_set)
        self.Y = [n for n in circ.topo_order if n in Y_set]
        self.Z = [n for n in circ.topo_order if n in Z_set]

        # Build local TFI: prioritize 1-hop upstream groups feeding X and side-inputs of Z
        # (capturing exact 6:3 compressor 0..6 SDCs), then 2nd hop up to max_tfi.
        groups: Dict[Tuple[str, ...], List[str]] = defaultdict(list)
        node_to_gkey: Dict[str, Tuple[str, ...]] = {}
        for name in circ.topo_order:
            gk = tuple(circ.nodes[name].fanins)
            groups[gk].append(name)
            node_to_gkey[name] = gk

        tfi_seeds = set(X_set)
        for z in self.Z:
            for fi in circ.nodes[z].fanins:
                if fi not in self.W and fi not in Z_set:
                    tfi_seeds.add(fi)

        T_set: Set[str] = set()
        # First add entire 1-hop groups that have >= 2 outputs in tfi_seeds, then other 1-hop seeds
        frontier_1 = [s for s in tfi_seeds if s in circ.nodes]
        seed_groups: Dict[Tuple[str, ...], int] = defaultdict(int)
        for s in frontier_1:
            seed_groups[node_to_gkey[s]] += 1
        prioritized_1 = sorted(
            frontier_1,
            key=lambda s: (-seed_groups[node_to_gkey[s]], -circ.nodes[s].level, s),
        )
        next_frontier: List[str] = []
        for s in prioritized_1:
            if len(T_set) >= max_tfi:
                break
            if s not in self.W and s not in Z_set and s not in T_set:
                T_set.add(s)
                for fi in circ.nodes[s].fanins:
                    if fi in circ.nodes and fi not in self.W and fi not in Z_set:
                        next_frontier.append(fi)

        # Expand remaining hops up to tfi_hops
        cur_f = next_frontier
        for _ in range(1, tfi_hops):
            if not cur_f or len(T_set) >= max_tfi:
                break
            nxt: List[str] = []
            for u in cur_f:
                if len(T_set) >= max_tfi:
                    break
                if u not in self.W and u not in Z_set and u not in T_set:
                    T_set.add(u)
                    for fi in circ.nodes[u].fanins:
                        if fi in circ.nodes and fi not in self.W and fi not in Z_set:
                            nxt.append(fi)
            cur_f = nxt

        self.T = [n for n in circ.topo_order if n in T_set]
        self.T_set = T_set
        self.Z_set = Z_set
        active = T_set | self.W | Z_set
        self.active_topo = [n for n in circ.topo_order if n in active]
        self.B = sorted({fi for u in active for fi in circ.nodes[u].fanins if fi not in active})

        # Build CNF for T + W + Z + miter copy of Z
        self.next_var = 1
        self.orig_vars: Dict[str, int] = {}
        self.base_clauses: List[List[int]] = []
        for b in self.B:
            self.orig_vars[b] = self._new_var()
        for name in self.active_topo:
            self.orig_vars[name] = self._new_var()
            nd = circ.nodes[name]
            fvars = [self.orig_vars[fi] for fi in nd.fanins]
            self.base_clauses.extend(encode_lut_clauses(fvars, self.orig_vars[name], nd.tt))

        # Miter copy for Y and Z
        self.rep_vars: Dict[str, int] = {}
        self.miter_clauses = [list(c) for c in self.base_clauses]
        for y in self.Y:
            self.rep_vars[y] = self._new_var()
        for z in self.Z:
            self.rep_vars[z] = self._new_var()
        for z in self.Z:
            nd = circ.nodes[z]
            fvars = [
                self.rep_vars[fi] if fi in self.rep_vars else self.orig_vars[fi]
                for fi in nd.fanins
            ]
            self.miter_clauses.extend(encode_lut_clauses(fvars, self.rep_vars[z], nd.tt))

        po_affected = [po for po in circ.outputs if po in self.rep_vars]
        diff_vars: List[int] = []
        for po in po_affected:
            dv = self._new_var()
            self.miter_clauses.extend(encode_xor(self.orig_vars[po], self.rep_vars[po], dv))
            diff_vars.append(dv)
        self.any_diff = self._new_var()
        self.miter_clauses.extend(encode_or(diff_vars, self.any_diff))
        self.miter_max_var = self.next_var - 1

    def _new_var(self) -> int:
        v = self.next_var
        self.next_var += 1
        return v

    def simulate_local(self, b_vals: Dict[str, int]) -> Dict[str, int]:
        vals = dict(b_vals)
        for name in self.active_topo:
            nd = self.circ.nodes[name]
            idx = 0
            for j, fi in enumerate(nd.fanins):
                idx |= (vals[fi] & 1) << j
            vals[name] = (nd.tt >> idx) & 1
        return vals

    def profile_single_node_dcs(self, node: str) -> Dict[str, object]:
        """Exact local TFI-SDC and full TFO-ODC profile for a single-node window {node}."""
        assert self.W == {node}
        nd = self.circ.nodes[node]
        m = len(nd.fanins)
        sdc_count = 0
        odc_count = 0
        care_count = 0
        with Cadical195(bootstrap_with=self.miter_clauses) as s:
            for idx in range(1 << m):
                assump = [
                    self.orig_vars[nd.fanins[j]] if ((idx >> j) & 1) else -self.orig_vars[nd.fanins[j]]
                    for j in range(m)
                ]
                if not s.solve(assumptions=assump):
                    sdc_count += 1
                    continue
                orig_b = (nd.tt >> idx) & 1
                rep_lit = -self.rep_vars[node] if orig_b else self.rep_vars[node]
                if not s.solve(assumptions=assump + [rep_lit, self.any_diff]):
                    odc_count += 1
                else:
                    care_count += 1
        return {
            "node": node,
            "num_fanins": m,
            "fanins": nd.fanins,
            "fanouts": nd.fanouts,
            "local_B": len(self.B),
            "local_T": len(self.T),
            "local_Z": len(self.Z),
            "total_minterms": 1 << m,
            "local_tfi_sdc": sdc_count,
            "tfo_odc": odc_count,
            "exact_care": care_count,
        }

    def check_1lut_candidates(self, target_y: str, candidate_pool: List[str], max_inputs: int = 6) -> Dict[str, object]:
        assert self.Y == [target_y]
        clauses_1 = self.miter_clauses
        offset = self.miter_max_var

        def shift_cl(cl: List[int]) -> List[int]:
            return [(x + offset if x > 0 else x - offset) for x in cl]

        clauses_2 = [shift_cl(c) for c in clauses_1]
        orig_2 = {k: v + offset for k, v in self.orig_vars.items()}
        rep_2 = {k: v + offset for k, v in self.rep_vars.items()}
        diff_2 = self.any_diff + offset

        nv = self.miter_max_var + offset + 1
        combined = clauses_1 + clauses_2
        combined.append([-self.orig_vars[target_y]])
        combined.append([self.rep_vars[target_y]])
        combined.append([self.any_diff])
        combined.append([orig_2[target_y]])
        combined.append([-rep_2[target_y]])
        combined.append([diff_2])

        eq_sel: Dict[str, int] = {}
        for u in candidate_pool:
            ev = nv
            nv += 1
            eq_sel[u] = ev
            v1 = self.orig_vars[u]
            v2 = orig_2[u]
            combined.append([-ev, -v1, v2])
            combined.append([-ev, v1, -v2])

        tested = 0
        with Cadical195(bootstrap_with=combined) as s:
            for sz in range(0, min(max_inputs, len(candidate_pool)) + 1):
                for sub in itertools.combinations(candidate_pool, sz):
                    tested += 1
                    assump = [eq_sel[u] for u in sub]
                    if not s.solve(assumptions=assump):
                        tt = self._extract_1lut_tt(target_y, list(sub))
                        return {
                            "status": "FOUND_1LUT",
                            "target": target_y,
                            "window": sorted(self.W),
                            "replacement_inputs": list(sub),
                            "replacement_tt": tt,
                            "tested_subsets": tested,
                        }
        return {
            "status": "UNSAT_ALL",
            "target": target_y,
            "window": sorted(self.W),
            "tested_subsets": tested,
        }

    def _extract_1lut_tt(self, target_y: str, inputs: List[str]) -> int:
        k = len(inputs)
        tt = 0
        with Cadical195(bootstrap_with=self.miter_clauses) as s:
            for idx in range(1 << k):
                assump = [
                    self.orig_vars[inputs[j]] if ((idx >> j) & 1) else -self.orig_vars[inputs[j]]
                    for j in range(k)
                ]
                must_1 = s.solve(
                    assumptions=assump + [self.orig_vars[target_y], -self.rep_vars[target_y], self.any_diff]
                )
                if must_1:
                    tt |= 1 << idx
        return tt


class LocalCegarSynthesizer:
    """Fast incremental localized TFI-SDC + Full-TFO-ODC CEGAR SAT LUT-6 DAG synthesizer."""

    def __init__(self, ctx: LocalMiterContext):
        self.ctx = ctx
        self.X = ctx.X
        self.Y = ctx.Y

    def _get_permissible_outputs(
        self, miter_solver: Cadical195, b_assump: List[int]
    ) -> List[Tuple[int, ...]]:
        p = len(self.Y)
        perm: List[Tuple[int, ...]] = []
        for y_bits in itertools.product((0, 1), repeat=p):
            y_assump = [
                self.ctx.rep_vars[self.Y[l]] if y_bits[l] else -self.ctx.rep_vars[self.Y[l]]
                for l in range(p)
            ]
            breaks_po = miter_solver.solve(assumptions=b_assump + y_assump + [self.ctx.any_diff])
            if not breaks_po:
                perm.append(y_bits)
        return perm

    def synthesize(
        self, r: int, max_fanin: int = 6, max_cegar_iters: int = 400, time_limit_s: float = 8.0
    ) -> Dict[str, object]:
        t0 = time.time()
        n = len(self.X)
        p = len(self.Y)
        if not self.ctx.is_convex:
            return {"status": "NON_CONVEX_SKIPPED", "r": r, "n": n, "p": p, "iters": 0, "num_cex": 0, "elapsed_s": 0.0}

        cex_list: List[Tuple[Tuple[int, ...], List[Tuple[int, ...]]]] = []
        seen_x: Set[Tuple[int, ...]] = set()
        rng = random.Random(2027)

        # Initialize persistent incremental Glucose42 synthesizer solver
        nv = 1
        base_clauses: List[List[int]] = []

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
                base_clauses.append(list(s_vars))
                for a in range(num_src):
                    for b in range(a + 1, num_src):
                        base_clauses.append([-s_vars[a], -s_vars[b]])
                j_sel.append(s_vars)
            for s in range(max_fanin - 1):
                for a in range(1, num_src):
                    for b in range(0, a + 1):
                        base_clauses.append([-j_sel[s][a], -j_sel[s + 1][b]])
            sel.append(j_sel)
            tt.append([new_v() for _ in range(1 << max_fanin)])

        num_osrc = 2 + n + r
        out_sel: List[List[int]] = []
        for l in range(p):
            ov = [new_v() for _ in range(num_osrc)]
            base_clauses.append(list(ov))
            for a in range(num_osrc):
                for b in range(a + 1, num_osrc):
                    base_clauses.append([-ov[a], -ov[b]])
            out_sel.append(ov)

        all_tuples = set(itertools.product((0, 1), repeat=p))

        def add_cex_clauses(syn_solver: Glucose42, x_vec: Tuple[int, ...], perm: List[Tuple[int, ...]]) -> bool:
            if not perm:
                return False
            lut_vals = [new_v() for _ in range(r)]
            for j in range(r):
                port_vals = [new_v() for _ in range(max_fanin)]
                for s in range(max_fanin):
                    pv = port_vals[s]
                    syn_solver.add_clause([-sel[j][s][0], -pv])
                    for xi_idx in range(n):
                        sv = sel[j][s][1 + xi_idx]
                        syn_solver.add_clause([-sv, pv] if x_vec[xi_idx] == 1 else [-sv, -pv])
                    for pj in range(j):
                        sv = sel[j][s][1 + n + pj]
                        lv = lut_vals[pj]
                        syn_solver.add_clause([-sv, -lv, pv])
                        syn_solver.add_clause([-sv, lv, -pv])
                for idx in range(1 << max_fanin):
                    lits = [(-port_vals[s] if ((idx >> s) & 1) else port_vals[s]) for s in range(max_fanin)]
                    syn_solver.add_clause(lits + [-tt[j][idx], lut_vals[j]])
                    syn_solver.add_clause(lits + [tt[j][idx], -lut_vals[j]])

            out_vals = [new_v() for _ in range(p)]
            for l in range(p):
                ov = out_vals[l]
                syn_solver.add_clause([-out_sel[l][0], -ov])
                syn_solver.add_clause([-out_sel[l][1], ov])
                for xi_idx in range(n):
                    sv = out_sel[l][2 + xi_idx]
                    syn_solver.add_clause([-sv, ov] if x_vec[xi_idx] == 1 else [-sv, -ov])
                for j in range(r):
                    sv = out_sel[l][2 + n + j]
                    lv = lut_vals[j]
                    syn_solver.add_clause([-sv, -lv, ov])
                    syn_solver.add_clause([-sv, lv, -ov])

            if len(perm) < (1 << p):
                forbidden = all_tuples - set(perm)
                for fb in forbidden:
                    syn_solver.add_clause([(-out_vals[l] if fb[l] else out_vals[l]) for l in range(p)])
            return True

        with Cadical195(bootstrap_with=self.ctx.miter_clauses) as miter_s, Glucose42(bootstrap_with=base_clauses) as syn_s:
            seed_bs: List[Dict[str, int]] = [{b: 0 for b in self.ctx.B}, {b: 1 for b in self.ctx.B}]
            for prob in (0.15, 0.3, 0.5, 0.7, 0.85):
                for _ in range(16):
                    seed_bs.append({b: (1 if rng.random() < prob else 0) for b in self.ctx.B})

            for bv in seed_bs:
                sv = self.ctx.simulate_local(bv)
                x_vec = tuple(sv[xi] for xi in self.X)
                if x_vec not in seen_x:
                    seen_x.add(x_vec)
                    b_assump = [
                        self.ctx.orig_vars[b] if bv[b] else -self.ctx.orig_vars[b]
                        for b in self.ctx.B
                    ]
                    perm = self._get_permissible_outputs(miter_s, b_assump)
                    cex_list.append((x_vec, perm))
                    if not add_cex_clauses(syn_s, x_vec, perm):
                        return {"status": "UNSAT_PROVEN", "r": r, "n": n, "p": p, "iters": 0, "num_cex": len(cex_list), "elapsed_s": round(time.time() - t0, 3)}
                    if len(cex_list) >= 64:
                        break

            for it in range(max_cegar_iters):
                rem = time_limit_s - (time.time() - t0)
                if rem <= 0.05:
                    return {
                        "status": "TIMEOUT",
                        "r": r,
                        "n": n,
                        "p": p,
                        "iters": it,
                        "num_cex": len(cex_list),
                        "elapsed_s": round(time.time() - t0, 3),
                    }

                timer = threading.Timer(rem, syn_s.interrupt)
                timer.start()
                try:
                    res = syn_s.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel()

                if res is None:
                    return {
                        "status": "TIMEOUT",
                        "r": r,
                        "n": n,
                        "p": p,
                        "iters": it,
                        "num_cex": len(cex_list),
                        "elapsed_s": round(time.time() - t0, 3),
                    }
                if res is False:
                    return {
                        "status": "UNSAT_PROVEN",
                        "r": r,
                        "n": n,
                        "p": p,
                        "iters": it,
                        "num_cex": len(cex_list),
                        "elapsed_s": round(time.time() - t0, 3),
                    }

                model = set(syn_s.get_model())
                cand = self._decode_candidate(r, max_fanin, sel, tt, out_sel, model)

                sat_cex, m_model = self._verify_candidate_in_miter(
                    cand, timeout_s=max(0.2, time_limit_s - (time.time() - t0))
                )
                if sat_cex is None:
                    return {
                        "status": "TIMEOUT",
                        "r": r,
                        "n": n,
                        "p": p,
                        "iters": it,
                        "num_cex": len(cex_list),
                        "elapsed_s": round(time.time() - t0, 3),
                    }
                if not sat_cex:
                    return {
                        "status": "FOUND_REPLACEMENT",
                        "r": r,
                        "n": n,
                        "p": p,
                        "iters": it + 1,
                        "num_cex": len(cex_list),
                        "elapsed_s": round(time.time() - t0, 3),
                        "candidate": cand,
                    }

                x_vec = tuple(1 if self.ctx.orig_vars[xi] in m_model else 0 for xi in self.X)
                b_assump = [
                    self.ctx.orig_vars[b] if (self.ctx.orig_vars[b] in m_model) else -self.ctx.orig_vars[b]
                    for b in self.ctx.B
                ]
                perm = self._get_permissible_outputs(miter_s, b_assump)
                merged = False
                for idx_c, (old_x, old_perm) in enumerate(cex_list):
                    if old_x == x_vec:
                        new_perm = [y for y in old_perm if y in perm]
                        if len(new_perm) < len(old_perm):
                            cex_list[idx_c] = (old_x, new_perm)
                            if not add_cex_clauses(syn_s, x_vec, new_perm):
                                return {"status": "UNSAT_PROVEN", "r": r, "n": n, "p": p, "iters": it + 1, "num_cex": len(cex_list), "elapsed_s": round(time.time() - t0, 3)}
                            merged = True
                            break
                if not merged:
                    seen_x.add(x_vec)
                    cex_list.append((x_vec, perm))
                    if not add_cex_clauses(syn_s, x_vec, perm):
                        return {"status": "UNSAT_PROVEN", "r": r, "n": n, "p": p, "iters": it + 1, "num_cex": len(cex_list), "elapsed_s": round(time.time() - t0, 3)}

        return {
            "status": "MAX_ITERS",
            "r": r,
            "n": n,
            "p": p,
            "iters": max_cegar_iters,
            "num_cex": len(cex_list),
            "elapsed_s": round(time.time() - t0, 3),
        }

    def _decode_candidate(
        self,
        r: int,
        max_fanin: int,
        sel: List[List[List[int]]],
        tt: List[List[int]],
        out_sel: List[List[int]],
        model: Set[int],
    ) -> Dict[str, object]:
        n = len(self.X)
        p = len(self.Y)
        num_osrc = 2 + n + r
        lut_defs: List[Dict[str, object]] = []
        for j in range(r):
            num_src = 1 + n + j
            chosen_srcs = [next(a for a in range(num_src) if sel[j][si][a] in model) for si in range(max_fanin)]
            tt_val = 0
            for idx in range(1 << max_fanin):
                if tt[j][idx] in model:
                    tt_val |= 1 << idx
            used_positions = [si for si, src in enumerate(chosen_srcs) if src != 0]
            fanin_names = [
                self.X[chosen_srcs[si] - 1] if chosen_srcs[si] <= n else f"__syn_{chosen_srcs[si] - 1 - n}"
                for si in used_positions
            ]
            proj_tt = 0
            for p_idx in range(1 << len(used_positions)):
                full_idx = 0
                for bit_i, si in enumerate(used_positions):
                    if (p_idx >> bit_i) & 1:
                        full_idx |= 1 << si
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
        return {"luts": lut_defs, "outputs": out_map}

    def _verify_candidate_in_miter(
        self, cand: Dict[str, object], timeout_s: float
    ) -> Tuple[Optional[bool], Set[int]]:
        nv = self.ctx.miter_max_var + 1
        extra_clauses: List[List[int]] = []
        syn_vars: Dict[str, int] = {}
        for ld in cand["luts"]:
            v = nv
            nv += 1
            syn_vars[ld["name"]] = v
            fvars = [
                self.ctx.orig_vars[fi] if fi in self.ctx.orig_vars else syn_vars[fi]
                for fi in ld["fanins"]
            ]
            extra_clauses.extend(encode_lut_clauses(fvars, v, ld["tt"]))

        for om in cand["outputs"]:
            rv = self.ctx.rep_vars[om["y"]]
            if om["kind"] == "const":
                extra_clauses.append([rv] if om["val"] == 1 else [-rv])
            elif om["kind"] == "wire":
                sv = self.ctx.orig_vars[om["src"]]
                extra_clauses.append([-sv, rv])
                extra_clauses.append([sv, -rv])
            else:
                sv = syn_vars[om["src"]]
                extra_clauses.append([-sv, rv])
                extra_clauses.append([sv, -rv])

        with Glucose42(bootstrap_with=self.ctx.miter_clauses + extra_clauses) as vs:
            timer = threading.Timer(timeout_s, vs.interrupt)
            timer.start()
            try:
                res = vs.solve_limited(assumptions=[self.ctx.any_diff], expect_interrupt=True)
            finally:
                timer.cancel()
            if res is None:
                return None, set()
            if res:
                return True, set(vs.get_model())
            return False, set()


def run_abc_verify_voter(blif_path: Path) -> Dict[str, object]:
    b_fwd = str(blif_path).replace("\\", "/")
    ref_fwd = str(BASELINE_BLIF).replace("\\", "/")
    cmd = f'read_blif {b_fwd}; topo; print_stats; print_fanio; cec {ref_fwd} {b_fwd}'
    proc = subprocess.run([str(ABC_EXE), "-c", cmd], capture_output=True, text=True, check=False, timeout=120)
    out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    eq = (proc.returncode == 0) and ("Networks are equivalent" in out) and ("NOT EQUIVALENT" not in out.upper())
    return {
        "returncode": proc.returncode,
        "command": f'{ABC_EXE} -c "{cmd}"',
        "stdout": proc.stdout,
        "stderr": proc.stderr,
        "equivalent": eq,
    }


def evaluate_cegar_window(
    idx: int,
    W: Set[str],
    circ: BlifCircuit,
    tfi_hops: int,
    max_tfi: int,
    time_limit_s: float,
) -> dict:
    ctx = LocalMiterContext(circ, W, tfi_hops=tfi_hops, max_tfi=max_tfi)
    syn = LocalCegarSynthesizer(ctx)
    res = syn.synthesize(r=len(W) - 1, max_fanin=6, max_cegar_iters=400, time_limit_s=time_limit_s)
    res["idx"] = idx
    res["window"] = sorted(W)
    res["k"] = len(W)
    res["X_size"] = len(ctx.X)
    res["Y_size"] = len(ctx.Y)
    res["Z_size"] = len(ctx.Z)
    res["T_size"] = len(ctx.T)
    return res


def main() -> int:
    t_start = time.time()
    inputs, outputs, raw_nodes = parse_blif(BASELINE_BLIF)
    pruned_nodes, trimmed_edges = prune_vacuous_inputs(raw_nodes)

    tmp_dir = Path(tempfile.mkdtemp(prefix="voter_dcsat_"))
    pruned_blif = tmp_dir / "voter_pruned_5868.blif"
    write_blif(pruned_blif, "top", inputs, outputs, pruned_nodes)

    circ = BlifCircuit.parse(pruned_blif)
    five_in_nodes = [n for n in circ.topo_order if len(circ.nodes[n].fanins) == 5]

    groups: Dict[Tuple[str, ...], List[str]] = defaultdict(list)
    for n in circ.topo_order:
        groups[tuple(circ.nodes[n].fanins)].append(n)
    two_node_groups = [v for v in groups.values() if len(v) == 2]
    two_group_nodes = [n for g in two_node_groups for n in g]
    top_cone_nodes = [n for n in circ.topo_order if circ.nodes[n].level >= 8]

    anchors = set(five_in_nodes) | set(two_group_nodes) | set(top_cone_nodes)
    key_profile_nodes = [n for n in circ.topo_order if n in anchors]
    fanout1_nodes = [n for n in circ.topo_order if len(circ.nodes[n].fanouts) == 1 and n not in circ.outputs]

    print(
        f"Loaded {len(circ.nodes)} LUTs (trimmed {trimmed_edges} vacuous edges -> {sum(len(nd.fanins) for nd in circ.nodes.values())} edges)",
        flush=True,
    )
    print(
        f"5-input nodes ({len(five_in_nodes)}): {five_in_nodes}",
        flush=True,
    )
    print(
        f"2-node groups ({len(two_node_groups)}): {two_node_groups}",
        flush=True,
    )
    print(
        f"Fanout-1 internal nodes ({len(fanout1_nodes)}): {fanout1_nodes}",
        flush=True,
    )

    report: Dict[str, object] = {
        "baseline_blif": str(BASELINE_BLIF),
        "baseline_luts": len(circ.nodes),
        "trimmed_vacuous_edges": trimmed_edges,
        "pruned_edges": sum(len(nd.fanins) for nd in circ.nodes.values()),
        "five_input_nodes": five_in_nodes,
        "two_node_groups": two_node_groups,
        "fanout1_nodes": fanout1_nodes,
        "phase1_node_profiles": [],
        "phase1_support_reductions": [],
        "phase2_2to1_collapse": [],
        "phase3_cegar_summary": {},
        "phase3_cegar_hits": [],
        "best_luts": len(circ.nodes),
        "target_achieved": False,
        "best_blif": None,
        "abc_verification": None,
    }

    best_found: Optional[Dict[str, object]] = None

    # ------------------------------------------------------------------
    # Phase 1: Local TFI-SDC + Full TFO-ODC profiling & 1-LUT support reduction
    # ------------------------------------------------------------------
    print(f"\n[Phase 1] Profiling {len(key_profile_nodes)} key nodes (5-in, 2-node groups, L>=8)...", flush=True)
    for n in key_profile_nodes:
        ctx = LocalMiterContext(circ, {n}, tfi_hops=2, max_tfi=80)
        prof = ctx.profile_single_node_dcs(n)
        report["phase1_node_profiles"].append(prof)
        pool = list(circ.nodes[n].fanins)
        red = ctx.check_1lut_candidates(n, pool, max_inputs=max(0, len(pool) - 1))
        if red["status"] == "FOUND_1LUT":
            report["phase1_support_reductions"].append(red)
            print(
                f"  [SUPPORT REDUCTION] {n}: {len(pool)} -> {len(red['replacement_inputs'])} inputs: {red['replacement_inputs']}",
                flush=True,
            )
            if len(red["replacement_inputs"]) <= 1 and best_found is None:
                best_found = {
                    "type": "node_wire_or_const",
                    "remove_nodes": [n],
                    "luts": [],
                    "outputs": [
                        {
                            "y": n,
                            "kind": "const" if len(red["replacement_inputs"]) == 0 else "wire",
                            "val": red["replacement_tt"] & 1,
                            "src": red["replacement_inputs"][0] if red["replacement_inputs"] else None,
                        }
                    ],
                    "detail": red,
                }
        print(
            f"  {n:5s} (L{circ.nodes[n].level:2d}, in={len(pool)}, |Z|={len(ctx.Z):2d}): "
            f"sdc={prof['local_tfi_sdc']}, odc={prof['tfo_odc']}, care={prof['exact_care']}/{prof['total_minterms']}",
            flush=True,
        )

    # ------------------------------------------------------------------
    # Phase 2: Exact 2-LUT -> 1-LUT Collapse Tests
    # ------------------------------------------------------------------
    print(f"\n[Phase 2] Testing 2->1 LUT-6 collapse on fanout-1 edges & single-output pairs...", flush=True)
    pairs_2to1: List[Tuple[str, Set[str], str]] = []
    for u in fanout1_nodes:
        v = circ.nodes[u].fanouts[0]
        pairs_2to1.append((f"{u}->{v}", {u, v}, v))
    # Also test pairs where both nodes in a 2-node group feed a single downstream node or have |Y|==1
    for u in five_in_nodes:
        if len(circ.nodes[u].fanouts) == 1:
            v = circ.nodes[u].fanouts[0]
            pairs_2to1.append((f"5in_{u}->{v}", {u, v}, v))

    for label, W, target_y in pairs_2to1:
        ctx = LocalMiterContext(circ, W, tfi_hops=2, max_tfi=80)
        if ctx.Y != [target_y]:
            continue
        res = ctx.check_1lut_candidates(target_y, ctx.X, max_inputs=6)
        res["label"] = label
        res["X_size"] = len(ctx.X)
        report["phase2_2to1_collapse"].append(res)
        print(f"  [2->1 {label}] (|X|={len(ctx.X)}): {res['status']} (subsets={res['tested_subsets']})", flush=True)
        if res["status"] == "FOUND_1LUT" and best_found is None:
            best_found = {
                "type": "2to1_collapse",
                "remove_nodes": sorted(W),
                "luts": [{"name": "__syn_0", "fanins": res["replacement_inputs"], "tt": res["replacement_tt"]}],
                "outputs": [{"y": target_y, "kind": "lut", "src": "__syn_0"}],
                "detail": res,
            }

    # ------------------------------------------------------------------
    # Phase 3: Convex 3-LUT & 4-LUT CEGAR Windows (3->2, 4->3, |X| <= 14)
    # ------------------------------------------------------------------
    def get_iface(W: Set[str]) -> Tuple[List[str], List[str], bool]:
        X_set = {fi for w in W for fi in circ.nodes[w].fanins if fi not in W}
        po_set = set(circ.outputs)
        Y_set = {w for w in W if w in po_set or any(fo not in W for fo in circ.nodes[w].fanouts)}
        non_po_tfo = circ.tfo_cone(Y_set - po_set) - W
        convex = len(X_set & non_po_tfo) == 0
        return sorted(X_set), [n for n in circ.topo_order if n in Y_set], convex

    def nbrs(u: str) -> Set[str]:
        return {fi for fi in circ.nodes[u].fanins if fi in circ.nodes} | set(circ.nodes[u].fanouts)

    w_priority: List[Tuple[int, Set[str], int, int]] = []
    seen_fs: Set[frozenset] = set()
    for a in anchors:
        nb1 = nbrs(a)
        for b in nb1:
            nb2 = nb1 | nbrs(b)
            for c in nb2:
                if c in (a, b):
                    continue
                fs3 = frozenset((a, b, c))
                if fs3 not in seen_fs:
                    W3 = set(fs3)
                    X3, Y3, conv3 = get_iface(W3)
                    if conv3 and len(X3) <= 14 and (len(Y3) < 3 or (len(Y3) == 3 and len(X3) <= 12)):
                        seen_fs.add(fs3)
                        # Priority: |Y|<k first, smaller |X| first, higher level first
                        prio = (0 if len(Y3) < 3 else 2, len(X3), -max(circ.nodes[u].level for u in W3))
                        w_priority.append((prio, W3, len(X3), len(Y3)))
                nb3 = nb2 | nbrs(c)
                for d in nb3:
                    if d in (a, b, c):
                        continue
                    fs4 = frozenset((a, b, c, d))
                    if fs4 not in seen_fs:
                        W4 = set(fs4)
                        X4, Y4, conv4 = get_iface(W4)
                        if conv4 and len(X4) <= 14 and (len(Y4) < 4 or (len(Y4) == 4 and len(X4) <= 11)):
                            seen_fs.add(fs4)
                            prio = (1 if len(Y4) < 4 else 3, len(X4), -max(circ.nodes[u].level for u in W4))
                            w_priority.append((prio, W4, len(X4), len(Y4)))

    w_priority.sort(key=lambda item: item[0])
    print(f"\n[Phase 3] Running parallel CEGAR SAT across {len(w_priority)} convex 3-LUT/4-LUT windows...", flush=True)

    status_counts: Dict[str, int] = defaultdict(int)
    results_list: List[dict] = []

    if best_found is None:
        with ThreadPoolExecutor(max_workers=8) as pool:
            futs = []
            for idx, (prio, W, nx, ny) in enumerate(w_priority):
                # Give higher time budget to |Y| < k windows and smaller |X|
                tl = 8.0 if (ny < len(W) and nx <= 12) else (6.0 if ny < len(W) else 3.0)
                futs.append(pool.submit(evaluate_cegar_window, idx, W, circ, 2, 80, tl))

            done_cnt = 0
            for fut in as_completed(futs):
                done_cnt += 1
                res = fut.result()
                status_counts[res["status"]] += 1
                results_list.append(
                    {k: v for k, v in res.items() if k != "candidate"}
                )
                if res["status"] == "FOUND_REPLACEMENT":
                    print(
                        f"  [CEGAR HIT!] {res['window']} ({res['k']}->{res['r']}, |X|={res['X_size']}, |Y|={res['Y_size']}) in {res['elapsed_s']}s",
                        flush=True,
                    )
                    report["phase3_cegar_hits"].append(res)
                    if best_found is None:
                        best_found = {
                            "type": f"cegar_{res['k']}to{res['r']}",
                            "remove_nodes": res["window"],
                            "luts": res["candidate"]["luts"],
                            "outputs": res["candidate"]["outputs"],
                            "detail": {k: v for k, v in res.items() if k != "candidate"},
                        }
                if done_cnt % 50 == 0 or done_cnt == len(w_priority):
                    print(
                        f"  CEGAR progress: {done_cnt}/{len(w_priority)} ({dict(status_counts)}, {time.time()-t_start:.1f}s)",
                        flush=True,
                    )

    report["phase3_cegar_summary"] = {
        "total_windows": len(w_priority),
        "status_counts": dict(status_counts),
        "sample_windows": results_list[:25],
    }

    # ------------------------------------------------------------------
    # Phase 4: Emit BLIF and verify with abc.exe if <= 979 LUT-6 found
    # ------------------------------------------------------------------
    if best_found is not None:
        print(f"\n[Phase 4] Emitting candidate to {BEST_BLIF_PATH} and verifying with abc.exe...", flush=True)
        write_blif_with_replacement(
            circ,
            set(best_found["remove_nodes"]),
            best_found["luts"],
            best_found["outputs"],
            BEST_BLIF_PATH,
        )
        _, _, cand_nodes = parse_blif(BEST_BLIF_PATH)
        max_fi = max((len(n["in"]) for n in cand_nodes), default=0)
        abc_res = run_abc_verify_voter(BEST_BLIF_PATH)
        report["best_candidate"] = best_found
        report["abc_verification"] = abc_res
        report["max_fanin"] = max_fi
        if abc_res["equivalent"] and len(cand_nodes) <= TARGET_LUTS and max_fi <= 6:
            report["best_luts"] = len(cand_nodes)
            report["target_achieved"] = True
        print(abc_res["stdout"], flush=True)
    else:
        print("\n[Phase 4] No <= 979 LUT-6 replacement found across all tested DC-aware windows.", flush=True)

    report["total_elapsed_s"] = round(time.time() - t_start, 3)
    RESULT_JSON_PATH.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Saved JSON report to {RESULT_JSON_PATH} ({report['total_elapsed_s']}s)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
