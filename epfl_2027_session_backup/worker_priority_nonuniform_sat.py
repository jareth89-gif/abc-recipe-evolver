#!/usr/bin/env python3
"""
Round 2 Worker R2-2: Priority <= 67 Non-Uniform Grouping + Joint 8-Output SAT Worker.

Implements Claude Code's Round 2 Idea #3 against the current #1 record:
  priority_dc_sat_best.blif (68 LUT-6 / 12 lev / 403 edges)
  Reference AIG: priority.aig (128 inputs A[0..127], 8 outputs P[0..6], F)

Modules:
  1. Exact stage audit of priority_dc_sat_best.blif.
  2. Fast incremental symmetry-broken CEGAR LUT-6 DAG synthesizer (Cadical195),
     supporting both:
       - Circuit windows W (including non-convex windows via acyclicity constraints)
       - Standalone analytic Joint 8-Output (P[6..0], F) / Joint 6-Output (P[4..0], F)
         resynthesis over reduced non-uniform / level-skipping front-end signals.
  3. Multicore enumeration of non-uniform, non-contiguous, and level-skipping
     groupings on both the 32-bit reduced priority stage (target <= 16 LUTs) and
     the full 128-bit priority encoder (target <= 67 LUTs), scored by exact joint SAT.
  4. Multicore exhaustive & non-local multi-stage 4->3 / 5->4 / 6->5 / 7->6 exact SAT
     across Stage 1 + Stage 2 + Stage 3 + new_F_hi + Stage 5 + Stage 6 + F.
"""

from __future__ import annotations

import concurrent.futures
import itertools
import json
import math
import os
import random
import re
import subprocess
import sys
import threading
import time
from collections import deque
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Set, Tuple

from pysat.solvers import Cadical195

from worker_priority_dc_sat import (
    ABC_EXE,
    AIG_PATH,
    BEST_BLIF_PATH as RECORD68_BLIF,
    OUT_DIR,
    BlifCircuit,
    CircuitSatContext,
    LutNode,
    encode_lut_clauses,
    encode_or,
    encode_xor,
    tt_to_blif_cubes,
    write_blif_with_replacement,
)

NONUNIFORM_BEST_BLIF = OUT_DIR / "priority_nonuniform_best.blif"
NONUNIFORM_JSON = OUT_DIR / "priority_nonuniform_result.json"

MAX_WORKERS = max(1, min(20, (os.cpu_count() or 8) - 2))


# ---------------------------------------------------------------------------
# Fast Incremental Symmetry-Broken CEGAR Synthesizer
# ---------------------------------------------------------------------------

class FastCegarSynthesizer:
    """
    Incremental Cadical195 CEGAR LUT-6 DAG synthesizer for circuit window W.
    Handles non-convex windows safely by forbidding LUTs feeding y_l from using
    any input x_i in TFO(y_l) - W.
    """

    def __init__(self, ctx: CircuitSatContext, W: Set[str], allow_non_convex: bool = True):
        self.ctx = ctx
        self.circ = ctx.circ
        self.W = W
        self.X, self.Y, self.Z = ctx.window_interface(W)

        po_set = set(self.circ.outputs)
        non_po_Y = {y for y in self.Y if y not in po_set}
        non_po_tfo = self.circ.tfo_cone(non_po_Y) - W
        self.is_convex = len(set(self.X) & non_po_tfo) == 0
        self.allow_non_convex = allow_non_convex

        # For each y_l, forbid X inputs in TFO(y_l) - W (guarantees cycle-free splicing)
        self.forbidden_x_for_y: List[Set[int]] = []
        for y in self.Y:
            y_tfo = self.circ.tfo_cone({y}) - W
            bad_idxs = {i for i, xi in enumerate(self.X) if xi in y_tfo}
            self.forbidden_x_for_y.append(bad_idxs)

        self.all_y_are_pos = all(y in po_set for y in self.Y)
        self.miter_clauses, self.rep_vars, self.any_diff, self.miter_max_var = ctx.build_tfo_miter(
            W, self.Y, self.Z
        )

    def _get_permissible_outputs(
        self, miter_solver: Cadical195, pi_assump: List[int], orig_y_bits: Tuple[int, ...]
    ) -> List[Tuple[int, ...]]:
        p = len(self.Y)
        if self.all_y_are_pos:
            return [orig_y_bits]
        perm: List[Tuple[int, ...]] = [orig_y_bits]
        for y_bits in itertools.product((0, 1), repeat=p):
            if y_bits == orig_y_bits:
                continue
            y_assump = [
                self.rep_vars[self.Y[l]] if y_bits[l] else -self.rep_vars[self.Y[l]]
                for l in range(p)
            ]
            breaks_po = miter_solver.solve(assumptions=pi_assump + y_assump + [self.any_diff])
            if not breaks_po:
                perm.append(y_bits)
        return perm

    def _verify_candidate_in_miter(
        self, cand: Dict[str, object], miter_solver: Cadical195
    ) -> Tuple[bool, Set[int]]:
        nv = self.miter_max_var + 1
        extra_clauses: List[List[int]] = []
        syn_vars: Dict[str, int] = {}
        for ld in cand["luts"]:
            v = nv
            nv += 1
            syn_vars[ld["name"]] = v
            fvars = []
            for fi in ld["fanins"]:
                if fi in syn_vars:
                    fvars.append(syn_vars[fi])
                elif fi in self.rep_vars:
                    fvars.append(self.rep_vars[fi])
                else:
                    fvars.append(self.ctx.orig_vars[fi])
            extra_clauses.extend(encode_lut_clauses(fvars, v, ld["tt"]))

        for om in cand["outputs"]:
            rv = self.rep_vars[om["y"]]
            if om["kind"] == "const":
                extra_clauses.append([rv] if om["val"] == 1 else [-rv])
            elif om["kind"] == "wire":
                sv = self.rep_vars[om["src"]] if om["src"] in self.rep_vars else self.ctx.orig_vars[om["src"]]
                extra_clauses.append([-sv, rv])
                extra_clauses.append([sv, -rv])
            else:
                sv = syn_vars[om["src"]]
                extra_clauses.append([-sv, rv])
                extra_clauses.append([sv, -rv])

        with Cadical195(bootstrap_with=self.miter_clauses + extra_clauses) as vs:
            if vs.solve(assumptions=[self.any_diff]):
                return True, set(vs.get_model())
            return False, set()

    def synthesize(
        self, r: int, max_fanin: int = 6, max_cegar_iters: int = 200, time_limit_s: float = 20.0
    ) -> Dict[str, object]:
        t0 = time.time()
        n = len(self.X)
        p = len(self.Y)
        if not self.is_convex and not self.allow_non_convex:
            return {
                "status": "NON_CONVEX_SKIPPED",
                "r": r, "n": n, "p": p, "iters": 0, "num_cex": 0, "elapsed_s": 0.0,
            }

        # Build incremental SAT solver for r LUT-6s
        nv = 1

        def new_v() -> int:
            nonlocal nv
            v = nv
            nv += 1
            return v

        init_clauses: List[List[int]] = []
        sel: List[List[List[int]]] = []
        tt: List[List[int]] = []
        for j in range(r):
            num_src = 1 + n + j  # 0=CONST_0, 1..n=X, n+1..n+j=LUT[0..j-1]
            j_sel: List[List[int]] = []
            for s in range(max_fanin):
                s_vars = [new_v() for _ in range(num_src)]
                init_clauses.append(list(s_vars))
                for a in range(num_src):
                    for b in range(a + 1, num_src):
                        init_clauses.append([-s_vars[a], -s_vars[b]])
                j_sel.append(s_vars)
            # Pack CONST_0 (src 0) at trailing ports and strictly order non-zero ports
            for s in range(max_fanin - 1):
                init_clauses.append([-j_sel[s][0], j_sel[s + 1][0]])
                for a in range(1, num_src):
                    for b in range(1, a + 1):
                        init_clauses.append([-j_sel[s][a], -j_sel[s + 1][b]])
            sel.append(j_sel)
            tt.append([new_v() for _ in range(1 << max_fanin)])

        num_osrc = 2 + n + r  # 0=C0, 1=C1, 2..n+1=X, n+2..n+r+1=LUTs
        out_sel: List[List[int]] = []
        for l in range(p):
            ov = [new_v() for _ in range(num_osrc)]
            init_clauses.append(list(ov))
            for a in range(num_osrc):
                for b in range(a + 1, num_osrc):
                    init_clauses.append([-ov[a], -ov[b]])
            out_sel.append(ov)

        # Acyclicity constraints for non-convex windows
        if not self.is_convex:
            # reaches_y[j][l] = True if LUT j can reach output y_l
            reaches_y = [[new_v() for _ in range(p)] for _ in range(r)]
            for l in range(p):
                for j in range(r):
                    init_clauses.append([-out_sel[l][2 + n + j], reaches_y[j][l]])
                    for j2 in range(j + 1, r):
                        for s in range(max_fanin):
                            init_clauses.append([-sel[j2][s][1 + n + j], -reaches_y[j2][l], reaches_y[j][l]])
                # Forbid bad X for y_l and any LUT reaching y_l
                for bad_xi in self.forbidden_x_for_y[l]:
                    init_clauses.append([-out_sel[l][2 + bad_xi]])
                    for j in range(r):
                        for s in range(max_fanin):
                            init_clauses.append([-reaches_y[j][l], -sel[j][s][1 + bad_xi]])

        def add_cex_clauses(syn_s: Cadical195, x_vec: Tuple[int, ...], perm: List[Tuple[int, ...]]) -> bool:
            if not perm:
                return False
            lut_vals = [new_v() for _ in range(r)]
            for j in range(r):
                port_vals = [new_v() for _ in range(max_fanin)]
                for s in range(max_fanin):
                    pv = port_vals[s]
                    syn_s.add_clause([-sel[j][s][0], -pv])
                    for xi_idx in range(n):
                        sv = sel[j][s][1 + xi_idx]
                        syn_s.add_clause([-sv, pv] if x_vec[xi_idx] else [-sv, -pv])
                    for pj in range(j):
                        sv = sel[j][s][1 + n + pj]
                        lv = lut_vals[pj]
                        syn_s.add_clause([-sv, -lv, pv])
                        syn_s.add_clause([-sv, lv, -pv])
                for idx in range(1 << max_fanin):
                    lits = [(-port_vals[s] if ((idx >> s) & 1) else port_vals[s]) for s in range(max_fanin)]
                    syn_s.add_clause(lits + [-tt[j][idx], lut_vals[j]])
                    syn_s.add_clause(lits + [tt[j][idx], -lut_vals[j]])

            out_vals = [new_v() for _ in range(p)]
            for l in range(p):
                ov = out_vals[l]
                syn_s.add_clause([-out_sel[l][0], -ov])
                syn_s.add_clause([-out_sel[l][1], ov])
                for xi_idx in range(n):
                    sv = out_sel[l][2 + xi_idx]
                    syn_s.add_clause([-sv, ov] if x_vec[xi_idx] else [-sv, -ov])
                for j in range(r):
                    sv = out_sel[l][2 + n + j]
                    lv = lut_vals[j]
                    syn_s.add_clause([-sv, -lv, ov])
                    syn_s.add_clause([-sv, lv, -ov])

            if len(perm) == 1:
                y_target = perm[0]
                for l in range(p):
                    syn_s.add_clause([out_vals[l]] if y_target[l] else [-out_vals[l]])
            elif len(perm) < (1 << p):
                all_tuples = set(itertools.product((0, 1), repeat=p))
                for fb in (all_tuples - set(perm)):
                    syn_s.add_clause([(-out_vals[l] if fb[l] else out_vals[l]) for l in range(p)])
            return True

        cex_map: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}

        with Cadical195(bootstrap_with=self.miter_clauses) as miter_s, Cadical195(bootstrap_with=init_clauses) as syn_s:
            seed_pis: List[Dict[str, int]] = [{pi: 0 for pi in self.circ.inputs}]
            for i in range(len(self.circ.inputs)):
                pv = {pi: 0 for pi in self.circ.inputs}
                pv[self.circ.inputs[i]] = 1
                seed_pis.append(pv)
            rng = random.Random(2027)
            for _ in range(36):
                k_hot = rng.randint(2, min(6, len(self.circ.inputs)))
                pv = {pi: 0 for pi in self.circ.inputs}
                for p_name in rng.sample(self.circ.inputs, k_hot):
                    pv[p_name] = 1
                seed_pis.append(pv)

            for pv in seed_pis:
                sv = self.circ.simulate(pv)
                x_vec = tuple(sv[xi] for xi in self.X)
                if x_vec not in cex_map:
                    orig_y = tuple(sv[yi] for yi in self.Y)
                    pi_assump = [
                        self.ctx.orig_vars[pi] if pv[pi] else -self.ctx.orig_vars[pi]
                        for pi in self.circ.inputs
                    ]
                    perm = self._get_permissible_outputs(miter_s, pi_assump, orig_y)
                    cex_map[x_vec] = perm
                    if not add_cex_clauses(syn_s, x_vec, perm):
                        return {"status": "UNSAT_PROVEN", "r": r, "n": n, "p": p, "iters": 0, "num_cex": len(cex_map), "elapsed_s": round(time.time() - t0, 3)}
                    if len(cex_map) >= 48:
                        break

            for it in range(max_cegar_iters):
                rem = time_limit_s - (time.time() - t0)
                if rem <= 0:
                    return {"status": "TIMEOUT", "r": r, "n": n, "p": p, "iters": it, "num_cex": len(cex_map), "elapsed_s": round(time.time() - t0, 3)}

                timer = threading.Timer(rem, syn_s.interrupt)
                timer.start()
                try:
                    res = syn_s.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel()

                if res is None:
                    return {"status": "TIMEOUT", "r": r, "n": n, "p": p, "iters": it, "num_cex": len(cex_map), "elapsed_s": round(time.time() - t0, 3)}
                if res is False:
                    return {"status": "UNSAT_PROVEN", "r": r, "n": n, "p": p, "iters": it, "num_cex": len(cex_map), "elapsed_s": round(time.time() - t0, 3)}

                model = set(syn_s.get_model())
                cand = self._extract_candidate(r, max_fanin, sel, tt, out_sel, model)

                sat_cex, m_model = self._verify_candidate_in_miter(cand, miter_s)
                if not sat_cex:
                    return {
                        "status": "FOUND_REPLACEMENT",
                        "r": r,
                        "n": n,
                        "p": p,
                        "iters": it + 1,
                        "num_cex": len(cex_map),
                        "elapsed_s": round(time.time() - t0, 3),
                        "candidate": cand,
                        "convex": self.is_convex,
                    }

                x_vec = tuple(1 if self.ctx.orig_vars[xi] in m_model else 0 for xi in self.X)
                orig_y = tuple(1 if self.ctx.orig_vars[yi] in m_model else 0 for yi in self.Y)
                pi_assump = [
                    self.ctx.orig_vars[pi] if (self.ctx.orig_vars[pi] in m_model) else -self.ctx.orig_vars[pi]
                    for pi in self.circ.inputs
                ]
                perm = self._get_permissible_outputs(miter_s, pi_assump, orig_y)
                if x_vec in cex_map:
                    old_perm = cex_map[x_vec]
                    new_perm = [y for y in old_perm if y in perm]
                    cex_map[x_vec] = new_perm
                    if not add_cex_clauses(syn_s, x_vec, new_perm):
                        return {"status": "UNSAT_PROVEN", "r": r, "n": n, "p": p, "iters": it + 1, "num_cex": len(cex_map), "elapsed_s": round(time.time() - t0, 3)}
                else:
                    cex_map[x_vec] = perm
                    if not add_cex_clauses(syn_s, x_vec, perm):
                        return {"status": "UNSAT_PROVEN", "r": r, "n": n, "p": p, "iters": it + 1, "num_cex": len(cex_map), "elapsed_s": round(time.time() - t0, 3)}

        return {"status": "MAX_ITERS", "r": r, "n": n, "p": p, "iters": max_cegar_iters, "num_cex": len(cex_map), "elapsed_s": round(time.time() - t0, 3)}

    def _extract_candidate(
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
        lut_defs: List[Dict[str, object]] = []
        for j in range(r):
            num_src = 1 + n + j
            chosen_srcs = [next(a for a in range(num_src) if sel[j][s_idx][a] in model) for s_idx in range(max_fanin)]
            tt_val = 0
            for idx in range(1 << max_fanin):
                if tt[j][idx] in model:
                    tt_val |= 1 << idx
            used_positions = [s_idx for s_idx, src in enumerate(chosen_srcs) if src != 0]
            fanin_names: List[str] = []
            for s_idx in used_positions:
                src = chosen_srcs[s_idx]
                fanin_names.append(self.X[src - 1] if src <= n else f"__syn_{src - 1 - n}")
            proj_tt = 0
            for p_idx in range(1 << len(used_positions)):
                full_idx = 0
                for bit_i, s_idx in enumerate(used_positions):
                    if (p_idx >> bit_i) & 1:
                        full_idx |= 1 << s_idx
                if (tt_val >> full_idx) & 1:
                    proj_tt |= 1 << p_idx
            lut_defs.append({"name": f"__syn_{j}", "fanins": fanin_names, "tt": proj_tt})

        num_osrc = 2 + n + r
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


# ---------------------------------------------------------------------------
# Standalone Analytic Joint Multi-Output Synthesizer (for Front-Ends -> POs)
# ---------------------------------------------------------------------------

class AnalyticJointSynthesizer:
    """
    Given a front-end LUT-6 network (pre_luts) mapping PIs -> reduced features X,
    synthesizes the exact target outputs Y in <= r LUT-6 nodes over X using
    incremental Cadical195 CEGAR verified against exact reference PO clauses.
    """

    def __init__(
        self,
        pi_names: List[str],
        y_names: List[str],
        pre_luts: List[Tuple[str, List[str], int]],
        x_names: List[str],
        ref_eval_fn: Callable[[List[int]], List[int]],
        ref_miter_builder: Callable[[Dict[str, int], int], Tuple[List[List[int]], List[int], int]],
    ):
        self.pi_names = pi_names
        self.y_names = y_names
        self.pre_luts = pre_luts
        self.x_names = x_names
        self.ref_eval_fn = ref_eval_fn
        self.ref_miter_builder = ref_miter_builder

    def _eval_pre(self, pi_bits: List[int]) -> Dict[str, int]:
        vals = {pi: b for pi, b in zip(self.pi_names, pi_bits)}
        for out_name, fanins, tt in self.pre_luts:
            idx = 0
            for j, fi in enumerate(fanins):
                if vals[fi]:
                    idx |= 1 << j
            vals[out_name] = (tt >> idx) & 1
        return vals

    def synthesize(
        self,
        r: int,
        seed_pis_list: List[List[int]],
        max_fanin: int = 6,
        max_cegar_iters: int = 250,
        time_limit_s: float = 15.0,
    ) -> Dict[str, object]:
        t0 = time.time()
        n = len(self.x_names)
        p = len(self.y_names)

        # Build base miter CNF: PIs + pre_luts + exact reference Y vars
        nv_m = 1
        pi_vars: Dict[str, int] = {}
        for pi in self.pi_names:
            pi_vars[pi] = nv_m
            nv_m += 1
        pre_vars: Dict[str, int] = dict(pi_vars)
        base_miter_clauses: List[List[int]] = []
        for out_name, fanins, tt in self.pre_luts:
            ov = nv_m
            nv_m += 1
            pre_vars[out_name] = ov
            base_miter_clauses.extend(encode_lut_clauses([pre_vars[fi] for fi in fanins], ov, tt))

        ref_cl, ref_y_vars, nv_m = self.ref_miter_builder(pi_vars, nv_m)
        base_miter_clauses.extend(ref_cl)

        # Build incremental synthesizer CNF
        nv = 1

        def new_v() -> int:
            nonlocal nv
            v = nv
            nv += 1
            return v

        init_clauses: List[List[int]] = []
        sel: List[List[List[int]]] = []
        tt_vars: List[List[int]] = []
        for j in range(r):
            num_src = 1 + n + j
            j_sel: List[List[int]] = []
            for s in range(max_fanin):
                sv = [new_v() for _ in range(num_src)]
                init_clauses.append(list(sv))
                for a in range(num_src):
                    for b in range(a + 1, num_src):
                        init_clauses.append([-sv[a], -sv[b]])
                j_sel.append(sv)
            for s in range(max_fanin - 1):
                init_clauses.append([-j_sel[s][0], j_sel[s + 1][0]])
                for a in range(1, num_src):
                    for b in range(1, a + 1):
                        init_clauses.append([-j_sel[s][a], -j_sel[s + 1][b]])
            sel.append(j_sel)
            tt_vars.append([new_v() for _ in range(1 << max_fanin)])

        num_osrc = 2 + n + r
        out_sel: List[List[int]] = []
        for l in range(p):
            ov = [new_v() for _ in range(num_osrc)]
            init_clauses.append(list(ov))
            for a in range(num_osrc):
                for b in range(a + 1, num_osrc):
                    init_clauses.append([-ov[a], -ov[b]])
            out_sel.append(ov)

        def add_cex(syn_s: Cadical195, x_vec: Tuple[int, ...], y_vec: Tuple[int, ...]) -> None:
            lut_vals = [new_v() for _ in range(r)]
            for j in range(r):
                port_vals = [new_v() for _ in range(max_fanin)]
                for s in range(max_fanin):
                    pv = port_vals[s]
                    syn_s.add_clause([-sel[j][s][0], -pv])
                    for xi in range(n):
                        sv = sel[j][s][1 + xi]
                        syn_s.add_clause([-sv, pv] if x_vec[xi] else [-sv, -pv])
                    for pj in range(j):
                        sv = sel[j][s][1 + n + pj]
                        lv = lut_vals[pj]
                        syn_s.add_clause([-sv, -lv, pv])
                        syn_s.add_clause([-sv, lv, -pv])
                for idx in range(1 << max_fanin):
                    lits = [(-port_vals[s] if ((idx >> s) & 1) else port_vals[s]) for s in range(max_fanin)]
                    syn_s.add_clause(lits + [-tt_vars[j][idx], lut_vals[j]])
                    syn_s.add_clause(lits + [tt_vars[j][idx], -lut_vals[j]])

            for l in range(p):
                # Enforce out_sel[l] == y_vec[l] directly!
                yv = y_vec[l]
                syn_s.add_clause([-out_sel[l][1]] if yv == 0 else [-out_sel[l][0]])
                for xi in range(n):
                    if x_vec[xi] != yv:
                        syn_s.add_clause([-out_sel[l][2 + xi]])
                for j in range(r):
                    sv = out_sel[l][2 + n + j]
                    lv = lut_vals[j]
                    syn_s.add_clause([-sv, lv] if yv == 1 else [-sv, -lv])

        seen_x: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
        with Cadical195(bootstrap_with=init_clauses) as syn_s:
            for pi_bits in seed_pis_list:
                vals = self._eval_pre(pi_bits)
                x_vec = tuple(vals[xn] for xn in self.x_names)
                y_vec = tuple(self.ref_eval_fn(pi_bits))
                if x_vec in seen_x:
                    if seen_x[x_vec] != y_vec:
                        # Contradiction: two PIs produce same X but different Y! Front-end is lossy.
                        return {
                            "status": "LOSSY_FRONTEND",
                            "r": r, "n": n, "p": p, "iters": 0, "num_cex": len(seen_x),
                            "elapsed_s": round(time.time() - t0, 3),
                        }
                    continue
                seen_x[x_vec] = y_vec
                add_cex(syn_s, x_vec, y_vec)

            for it in range(max_cegar_iters):
                rem = time_limit_s - (time.time() - t0)
                if rem <= 0:
                    return {"status": "TIMEOUT", "r": r, "n": n, "p": p, "iters": it, "num_cex": len(seen_x), "elapsed_s": round(time.time() - t0, 3)}
                timer = threading.Timer(rem, syn_s.interrupt)
                timer.start()
                try:
                    res = syn_s.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel()

                if res is None:
                    return {"status": "TIMEOUT", "r": r, "n": n, "p": p, "iters": it, "num_cex": len(seen_x), "elapsed_s": round(time.time() - t0, 3)}
                if res is False:
                    return {"status": "UNSAT_PROVEN", "r": r, "n": n, "p": p, "iters": it, "num_cex": len(seen_x), "elapsed_s": round(time.time() - t0, 3)}

                model = set(syn_s.get_model())
                cand = self._extract_cand(r, max_fanin, sel, tt_vars, out_sel, model)

                # Verify cand in miter
                nv_v = nv_m
                v_cl: List[List[int]] = []
                syn_v: Dict[str, int] = {}
                for ld in cand["luts"]:
                    v = nv_v
                    nv_v += 1
                    syn_v[ld["name"]] = v
                    fvars = [syn_v[fi] if fi in syn_v else pre_vars[fi] for fi in ld["fanins"]]
                    v_cl.extend(encode_lut_clauses(fvars, v, ld["tt"]))

                cand_y_vars: List[int] = []
                for om in cand["outputs"]:
                    if om["kind"] == "const":
                        cv = nv_v
                        nv_v += 1
                        v_cl.append([cv] if om["val"] == 1 else [-cv])
                        cand_y_vars.append(cv)
                    elif om["kind"] == "wire":
                        cand_y_vars.append(pre_vars[om["src"]])
                    else:
                        cand_y_vars.append(syn_v[om["src"]])

                diffs: List[int] = []
                for ry, cy in zip(ref_y_vars, cand_y_vars):
                    dv = nv_v
                    nv_v += 1
                    v_cl.extend(encode_xor(ry, cy, dv))
                    diffs.append(dv)
                any_d = nv_v
                nv_v += 1
                v_cl.extend(encode_or(diffs, any_d))
                v_cl.append([any_d])

                with Cadical195(bootstrap_with=base_miter_clauses + v_cl) as vs:
                    if not vs.solve():
                        return {
                            "status": "FOUND_REPLACEMENT",
                            "r": r, "n": n, "p": p,
                            "iters": it + 1, "num_cex": len(seen_x),
                            "elapsed_s": round(time.time() - t0, 3),
                            "candidate": cand,
                        }
                    m_set = set(vs.get_model())
                    pi_bits = [1 if pi_vars[pi] in m_set else 0 for pi in self.pi_names]
                    vals = self._eval_pre(pi_bits)
                    x_vec = tuple(vals[xn] for xn in self.x_names)
                    y_vec = tuple(self.ref_eval_fn(pi_bits))
                    if x_vec in seen_x:
                        if seen_x[x_vec] != y_vec:
                            return {
                                "status": "LOSSY_FRONTEND",
                                "r": r, "n": n, "p": p, "iters": it + 1, "num_cex": len(seen_x),
                                "elapsed_s": round(time.time() - t0, 3),
                            }
                    else:
                        seen_x[x_vec] = y_vec
                        add_cex(syn_s, x_vec, y_vec)

        return {"status": "MAX_ITERS", "r": r, "n": n, "p": p, "iters": max_cegar_iters, "num_cex": len(seen_x), "elapsed_s": round(time.time() - t0, 3)}

    def _extract_cand(
        self,
        r: int,
        max_fanin: int,
        sel: List[List[List[int]]],
        tt_vars: List[List[int]],
        out_sel: List[List[int]],
        model: Set[int],
    ) -> Dict[str, object]:
        n = len(self.x_names)
        p = len(self.y_names)
        lut_defs: List[Dict[str, object]] = []
        for j in range(r):
            num_src = 1 + n + j
            chosen = [next(a for a in range(num_src) if sel[j][s][a] in model) for s in range(max_fanin)]
            tt_val = 0
            for idx in range(1 << max_fanin):
                if tt_vars[j][idx] in model:
                    tt_val |= 1 << idx
            used_pos = [s for s, src in enumerate(chosen) if src != 0]
            fanins = [self.x_names[chosen[s] - 1] if chosen[s] <= n else f"__syn_{chosen[s] - 1 - n}" for s in used_pos]
            proj_tt = 0
            for p_idx in range(1 << len(used_pos)):
                f_idx = 0
                for bi, s in enumerate(used_pos):
                    if (p_idx >> bi) & 1:
                        f_idx |= 1 << s
                if (tt_val >> f_idx) & 1:
                    proj_tt |= 1 << p_idx
            lut_defs.append({"name": f"__syn_{j}", "fanins": fanins, "tt": proj_tt})

        num_osrc = 2 + n + r
        out_map: List[Dict[str, object]] = []
        for l in range(p):
            picked = next(a for a in range(num_osrc) if out_sel[l][a] in model)
            if picked == 0:
                out_map.append({"y": self.y_names[l], "kind": "const", "val": 0})
            elif picked == 1:
                out_map.append({"y": self.y_names[l], "kind": "const", "val": 1})
            elif picked <= n + 1:
                out_map.append({"y": self.y_names[l], "kind": "wire", "src": self.x_names[picked - 2]})
            else:
                out_map.append({"y": self.y_names[l], "kind": "lut", "src": f"__syn_{picked - 2 - n}"})
        return {"luts": lut_defs, "outputs": out_map}


# ---------------------------------------------------------------------------
# Reference CNF Builders for 32-to-5+F and 128-to-7+F
# ---------------------------------------------------------------------------

def build_32to6_reference_cnf(pi_vars: Dict[str, int], start_nv: int) -> Tuple[List[List[int]], List[int], int]:
    """
    Exact CNF for (M[1..31], P[6], P[5], A[0]) -> (P[4], P[3], P[2], P[1], P[0], F)
    using the verified 17-LUT subcircuit from priority_dc_sat_best.blif.
    """
    circ68 = BlifCircuit.parse(RECORD68_BLIF)
    # Extract nodes strictly in the 17-LUT bottom subcircuit
    # Inputs to this subcircuit: M[1..31], P[6], P[5], A[0]
    m_nodes = _identify_m_nodes(circ68)
    m_rev = {v: f"M[{k}]" for k, v in m_nodes.items()}
    sub_nodes = {
        "new_new_n166", "new_new_n176", "new_new_n182", "P[4]", "new_F_hi", "P[3]",
        "new_new_n188", "new_new_n190", "new_new_n192", "new_new_n194", "new_new_n197", "new_new_n199", "new_new_n201",
        "P[2]", "P[1]", "P[0]", "F",
    }
    nv = start_nv
    vmap: Dict[str, int] = dict(pi_vars)
    clauses: List[List[int]] = []
    for name in circ68.topo_order:
        if name not in sub_nodes:
            continue
        nd = circ68.nodes[name]
        ov = nv
        nv += 1
        vmap[name] = ov
        fvars = [vmap[m_rev.get(fi, fi)] for fi in nd.fanins]
        clauses.extend(encode_lut_clauses(fvars, ov, nd.tt))
    y_vars = [vmap[y] for y in ["P[4]", "P[3]", "P[2]", "P[1]", "P[0]", "F"]]
    return clauses, y_vars, nv


def eval_32to6_ref(pi_bits: List[int]) -> List[int]:
    # pi_bits order: M[1]..M[31], P[6], P[5], A[0]
    m_val = 0
    for i in range(31):
        if pi_bits[i]:
            m_val |= 1 << (i + 1)
    p6, p5, a0 = pi_bits[31], pi_bits[32], pi_bits[33]
    idx = (m_val.bit_length() - 1) if m_val else 0
    f_val = 1 if (m_val or p6 or p5 or a0) else 0
    return [(idx >> 4) & 1, (idx >> 3) & 1, (idx >> 2) & 1, (idx >> 1) & 1, idx & 1, f_val]


def build_128to8_reference_cnf(pi_vars: Dict[str, int], start_nv: int) -> Tuple[List[List[int]], List[int], int]:
    circ68 = BlifCircuit.parse(RECORD68_BLIF)
    nv = start_nv
    vmap = dict(pi_vars)
    clauses: List[List[int]] = []
    for name in circ68.topo_order:
        nd = circ68.nodes[name]
        ov = nv
        nv += 1
        vmap[name] = ov
        clauses.extend(encode_lut_clauses([vmap[fi] for fi in nd.fanins], ov, nd.tt))
    y_vars = [vmap[y] for y in ["P[6]", "P[5]", "P[4]", "P[3]", "P[2]", "P[1]", "P[0]", "F"]]
    return clauses, y_vars, nv


def eval_128to8_ref(pi_bits: List[int]) -> List[int]:
    val = 0
    for i, b in enumerate(pi_bits):
        if b:
            val |= 1 << i
    idx = (val.bit_length() - 1) if val else 0
    f_val = 1 if val else 0
    return [(idx >> b) & 1 for b in (6, 5, 4, 3, 2, 1, 0)] + [f_val]


def _identify_m_nodes(circ: BlifCircuit) -> Dict[int, str]:
    m_nodes: Dict[int, str] = {}
    for name, nd in circ.nodes.items():
        if len(nd.fanins) == 6 and set(nd.fanins[-2:]) == {"P[6]", "P[5]"}:
            a_low = [int(f[2:-1]) for f in nd.fanins if f.startswith("A[") and int(f[2:-1]) < 32]
            if len(a_low) == 1:
                m_nodes[a_low[0]] = name
    return m_nodes


# ---------------------------------------------------------------------------
# LUT-6 Front-End Construction Helpers
# ---------------------------------------------------------------------------

def make_or_tree_luts(
    signals: Sequence[str],
    prefix: str,
    luts: List[Tuple[str, List[str], int]],
    counter: List[int],
    invert_out: bool = False,
) -> str:
    cur = list(signals)
    if len(cur) == 0:
        name = f"{prefix}_{counter[0]}"
        counter[0] += 1
        luts.append((name, [], 1 if invert_out else 0))
        return name
    if len(cur) == 1:
        if not invert_out:
            return cur[0]
        name = f"{prefix}_{counter[0]}"
        counter[0] += 1
        luts.append((name, [cur[0]], 0b01))
        return name
    while len(cur) > 6:
        nxt: List[str] = []
        i = 0
        while i + 6 <= len(cur):
            chunk = cur[i : i + 6]
            nm = f"{prefix}_{counter[0]}"
            counter[0] += 1
            luts.append((nm, chunk, ((1 << 64) - 1) ^ 1))  # OR6
            nxt.append(nm)
            i += 6
        rem = cur[i:]
        if len(rem) >= 2 and (len(nxt) + len(rem) > 6):
            nm = f"{prefix}_{counter[0]}"
            counter[0] += 1
            k = len(rem)
            luts.append((nm, rem, ((1 << (1 << k)) - 1) ^ 1))
            nxt.append(nm)
        else:
            nxt.extend(rem)
        cur = nxt
    nm = f"{prefix}_{counter[0]}"
    counter[0] += 1
    k = len(cur)
    tt_or = ((1 << (1 << k)) - 1) ^ 1
    tt_fin = (((1 << (1 << k)) - 1) ^ tt_or) if invert_out else tt_or
    luts.append((nm, cur, tt_fin))
    return nm


def make_mux_lut(
    sels: List[str],
    slots: List[Optional[str]],
    prefix: str,
    luts: List[Tuple[str, List[str], int]],
    counter: List[int],
) -> str:
    """Emit 1 LUT-6 for 2:1 or 4:1 mux (sels len 1 or 2, slots len 2 or 4)."""
    if all(d is None for d in slots):
        nm = f"{prefix}_{counter[0]}"
        counter[0] += 1
        luts.append((nm, [], 0))
        return nm
    uniq: List[str] = []
    s_idx: List[Optional[int]] = []
    for d in slots:
        if d is None:
            s_idx.append(None)
        else:
            if d not in uniq:
                uniq.append(d)
            s_idx.append(uniq.index(d))
    if len(uniq) == 1 and all(x == 0 for x in s_idx):
        return uniq[0]
    fanins = list(sels) + uniq
    m = len(fanins)
    assert m <= 6, f"Mux fanin > 6: {fanins}"
    ns = len(sels)
    tt = 0
    for idx in range(1 << m):
        sel_val = 0
        for b in range(ns):
            if (idx >> b) & 1:
                sel_val |= 1 << (ns - 1 - b)
        di = s_idx[sel_val] if sel_val < len(s_idx) else None
        bit = ((idx >> (ns + di)) & 1) if di is not None else 0
        if bit:
            tt |= 1 << idx
    nm = f"{prefix}_{counter[0]}"
    counter[0] += 1
    luts.append((nm, fanins, tt))
    return nm


# ---------------------------------------------------------------------------
# Multiprocessing Worker Functions
# ---------------------------------------------------------------------------

def _worker_circuit_window(task: Tuple[str, List[str], int, float, bool]) -> Dict[str, object]:
    label, w_list, r, timeout_s, allow_non_convex = task
    circ = BlifCircuit.parse(RECORD68_BLIF)
    ctx = CircuitSatContext(circ)
    W = set(w_list)
    syn = FastCegarSynthesizer(ctx, W, allow_non_convex=allow_non_convex)
    res = syn.synthesize(r=r, max_fanin=6, max_cegar_iters=260, time_limit_s=timeout_s)
    res["label"] = label
    res["k"] = len(W)
    res["window"] = sorted(W)
    res["X"] = syn.X
    res["Y"] = syn.Y
    return res


def _worker_32to6_grouping(task: Tuple[str, List[List[int]], List[int], bool, bool, int, float]) -> Dict[str, object]:
    """
    Test a non-uniform / non-contiguous / level-skipping grouping of M[1..31] on the 32->5+F problem.
    groups: list of index lists into M[1..31] (ascending priority order G_0 .. G_{g-1})
    peeled: list of top-priority M indices passed directly to X
    pad_g0_skip0: if True, G_0 is padded with None at pos 0 and pos 0 mux is skipped (lossless when G_1..G_{g-1} have >=1 bit!)
    compress_g0: whether to include OR(G_0) in X
    target_total_luts: <= 16 (since 51 + 16 = 67!)
    """
    label, groups, peeled, pad_g0_skip0, compress_g0, target_total_luts, timeout_s = task
    pi_names = [f"M[{i}]" for i in range(1, 32)] + ["P[6]", "P[5]", "A[0]"]
    y_names = ["P[4]", "P[3]", "P[2]", "P[1]", "P[0]", "F"]

    pre_luts: List[Tuple[str, List[str], int]] = []
    ctr = [0]
    x_names: List[str] = ["P[6]", "P[5]", "A[0]"] + [f"M[{i}]" for i in peeled]

    # Build group-valid signals for G_1 .. G_{g-1} (and G_0 if requested)
    gv_wires: List[str] = []
    for gi, grp in enumerate(groups):
        if gi == 0 and not compress_g0:
            continue
        sigs = [f"M[{idx}]" for idx in grp]
        gw = make_or_tree_luts(sigs, f"gv{gi}", pre_luts, ctr)
        gv_wires.append(gw)
        if gw not in x_names:
            x_names.append(gw)

    g_count = len(groups)
    padded_groups: List[List[Optional[int]]] = []
    for gi, grp in enumerate(groups):
        if gi == 0 and pad_g0_skip0:
            padded_groups.append([None] + list(grp))
        else:
            padded_groups.append(list(grp))

    max_g = max((len(g) for g in padded_groups), default=0)
    if g_count in (2, 3, 4) and max_g >= 3 and len(x_names) + max_g <= 20:
        sel_wires: List[str] = []
        if g_count == 2:
            sel_wires = [gv_wires[0]]
        elif g_count in (3, 4) and len(gv_wires) <= 6:
            if g_count == 3:
                s1 = gv_wires[1]
                s0_nm = f"sel0_{ctr[0]}"
                ctr[0] += 1
                pre_luts.append((s0_nm, [gv_wires[0], gv_wires[1]], 0b0010))
                sel_wires = [s1, s0_nm]
                x_names.extend([s1, s0_nm])
            else:
                s1_nm = f"sel1_{ctr[0]}"
                ctr[0] += 1
                pre_luts.append((s1_nm, [gv_wires[1], gv_wires[2]], 0b1110))
                s0_nm = f"sel0_{ctr[0]}"
                ctr[0] += 1
                pre_luts.append((s0_nm, [gv_wires[0], gv_wires[1], gv_wires[2]], 0b11110010))
                sel_wires = [s1_nm, s0_nm]
                x_names.extend([s1_nm, s0_nm])

        if len(sel_wires) in (1, 2):
            start_pos = 1 if pad_g0_skip0 else 0
            for pos in range(start_pos, max_g):
                slots = [f"M[{grp[pos]}]" if (pos < len(grp) and grp[pos] is not None) else None for grp in padded_groups]
                if len(sel_wires) == 1:
                    mw = make_mux_lut(sel_wires, slots[:2], f"mx{pos}", pre_luts, ctr)
                else:
                    mw = make_mux_lut(sel_wires, slots + [None] * (4 - len(slots)), f"mx{pos}", pre_luts, ctr)
                if mw not in x_names:
                    x_names.append(mw)
    else:
        for grp in groups:
            for idx in grp:
                nm = f"M[{idx}]"
                if nm not in x_names:
                    x_names.append(nm)

    # Deduplicate x_names preserving order
    x_names = list(dict.fromkeys(x_names))
    r_budget = target_total_luts - len(pre_luts)
    if r_budget < 1 or len(x_names) > 20:
        return {
            "label": label,
            "status": "SKIPPED_BUDGET_OR_WIDTH",
            "pre_luts": len(pre_luts),
            "r_budget": r_budget,
            "n_x": len(x_names),
        }

    # Build seed PIs
    rng = random.Random(42)
    seeds: List[List[int]] = [[0] * 34]
    for i in range(34):
        v = [0] * 34
        v[i] = 1
        seeds.append(v)
    for _ in range(40):
        v = [0] * 34
        for p_idx in rng.sample(range(34), rng.randint(2, 6)):
            v[p_idx] = 1
        seeds.append(v)

    syn = AnalyticJointSynthesizer(
        pi_names=pi_names,
        y_names=y_names,
        pre_luts=pre_luts,
        x_names=x_names,
        ref_eval_fn=eval_32to6_ref,
        ref_miter_builder=build_32to6_reference_cnf,
    )
    res = syn.synthesize(r=r_budget, seed_pis_list=seeds, max_fanin=6, max_cegar_iters=220, time_limit_s=timeout_s)
    res["label"] = label
    res["pre_luts"] = len(pre_luts)
    res["total_luts_if_found"] = len(pre_luts) + r_budget
    res["pre_lut_defs"] = pre_luts
    res["x_names"] = x_names
    return res


def _worker_128_nonuniform_joint8(task: Tuple[str, int, List[List[int]], int, float]) -> Dict[str, object]:
    """
    Test a non-uniform / level-skipping / non-contiguous partition of A[0..127]
    on the reduced upper stage with Joint 8-Output (P[6..0], F) exact SAT.
    """
    label, t_peel, groups, target_total_luts, timeout_s = task
    pi_names = [f"A[{i}]" for i in range(128)]
    y_names = ["P[6]", "P[5]", "P[4]", "P[3]", "P[2]", "P[1]", "P[0]", "F"]
    pre_luts: List[Tuple[str, List[str], int]] = []
    ctr = [0]

    peeled_wires = [f"A[{127 - i}]" for i in range(t_peel)]
    # Compress groups G_1 .. G_{m-1} into 1 OR wire each (or 2 if 32 bits? Here 1 wire per group + muxes)
    gv_wires = [make_or_tree_luts([f"A[{idx}]" for idx in grp], f"g{gi}", pre_luts, ctr) for gi, grp in enumerate(groups) if gi >= 1]

    # Build selector if m == 4 and len(gv_wires) == 3
    m = len(groups)
    x_names: List[str] = ["A[0]"] + peeled_wires
    if m == 4 and len(gv_wires) == 3:
        s1_nm = f"s1_{ctr[0]}"
        ctr[0] += 1
        pre_luts.append((s1_nm, [gv_wires[1], gv_wires[2]], 0b1110))
        s0_nm = f"s0_{ctr[0]}"
        ctr[0] += 1
        pre_luts.append((s0_nm, [gv_wires[0], gv_wires[1], gv_wires[2]], 0b11110010))
        x_names.extend([s1_nm, s0_nm])
        # Mux each position
        max_len = max(len(g) for g in groups)
        for pos in range(max_len):
            if pos == 0 and all((len(g) > 0 and (g[0] % 32 == 0)) for g in groups):
                continue
            slots = [f"A[{g[pos]}]" if pos < len(g) else None for g in groups]
            mw = make_mux_lut([s1_nm, s0_nm], slots, f"m{pos}", pre_luts, ctr)
            x_names.append(mw)
    else:
        x_names.extend(gv_wires)

    x_names = list(dict.fromkeys(x_names))
    r_budget = target_total_luts - len(pre_luts)
    if r_budget < 1 or len(x_names) > 20:
        return {
            "label": label,
            "status": "SKIPPED_FOR_FULL_SAT_WIDTH",
            "pre_luts": len(pre_luts),
            "r_budget": r_budget,
            "n_x": len(x_names),
        }

    rng = random.Random(106)
    seeds: List[List[int]] = [[0] * 128]
    for i in range(128):
        v = [0] * 128
        v[i] = 1
        seeds.append(v)
    for _ in range(40):
        v = [0] * 128
        for p_idx in rng.sample(range(128), rng.randint(2, 6)):
            v[p_idx] = 1
        seeds.append(v)

    syn = AnalyticJointSynthesizer(
        pi_names=pi_names,
        y_names=y_names,
        pre_luts=pre_luts,
        x_names=x_names,
        ref_eval_fn=eval_128to8_ref,
        ref_miter_builder=build_128to8_reference_cnf,
    )
    res = syn.synthesize(r=r_budget, seed_pis_list=seeds, max_fanin=6, max_cegar_iters=200, time_limit_s=timeout_s)
    res["label"] = label
    res["pre_luts"] = len(pre_luts)
    res["total_luts_if_found"] = len(pre_luts) + r_budget
    return res


def _worker_reduced_upper8(task: Tuple[str, List[str], int, float]) -> Dict[str, object]:
    """
    Score a reduced upper-stage cut on priority_dc_sat_best.blif using Joint 8-Output
    (or multi-output) FastCegarSynthesizer.
    """
    label, cut_nodes, r, timeout_s = task
    return _worker_circuit_window((label, cut_nodes, r, timeout_s, True))


# ---------------------------------------------------------------------------
# Helpers: Audit, Enumerators, BLIF Splice & Verification
# ---------------------------------------------------------------------------

def audit_record68() -> Dict[str, object]:
    circ = BlifCircuit.parse(RECORD68_BLIF)
    ctx = CircuitSatContext(circ)
    assert ctx.verify_cnf_vs_sim(60), "Record-68 CNF check failed!"
    m_nodes = _identify_m_nodes(circ)
    m_set = set(m_nodes.values())
    stage1_leaf = [n for n in circ.topo_order if n.startswith("new_new_n13") or n.startswith("new_new_n14") or n.startswith("new_new_n15")]
    # Classify carefully
    s1_luts = [n for n in circ.topo_order if circ.nodes[n].level <= 2 and n not in ("P[6]", "P[5]") and n not in m_set]
    s2_sel = ["P[6]", "P[5]"]
    s3_mid = ["new_new_n166", "new_new_n176", "new_new_n182", "P[4]", "new_F_hi", "P[3]"]
    s5_mux = ["new_new_n188", "new_new_n190", "new_new_n192", "new_new_n194", "new_new_n197", "new_new_n199", "new_new_n201"]
    s6_out = ["P[2]", "P[1]", "P[0]", "F"]

    covered = set(s1_luts) | set(s2_sel) | m_set | set(s3_mid) | set(s5_mux) | set(s6_out)
    assert len(covered) == len(circ.nodes) == 68, f"Stage partition mismatch: {len(covered)} vs {len(circ.nodes)}"

    underfilled = {n: circ.nodes[n].fanins for n in circ.topo_order if len(circ.nodes[n].fanins) < 6}
    fanout1 = [n for n in circ.topo_order if len(circ.nodes[n].fanouts) == 1 and n not in circ.outputs]
    max_lev = max(nd.level for nd in circ.nodes.values())
    total_edges = sum(len(nd.fanins) for nd in circ.nodes.values())

    return {
        "blif": str(RECORD68_BLIF),
        "total_luts": len(circ.nodes),
        "max_level": max_lev,
        "total_edges": total_edges,
        "stages": {
            "stage1_block_nor_trees": {"count": len(s1_luts), "nodes": s1_luts},
            "stage2_top_selectors": {"count": len(s2_sel), "nodes": s2_sel},
            "stage2b_m1_to_31_muxes": {"count": len(m_set), "m_count": len(m_nodes)},
            "stage3_4_mid_plus_new_F_hi": {"count": len(s3_mid), "nodes": s3_mid},
            "stage5_m_prime_muxes": {"count": len(s5_mux), "nodes": s5_mux},
            "stage6_outputs": {"count": len(s6_out), "nodes": s6_out},
        },
        "underfilled_luts": underfilled,
        "fanout1_count": len(fanout1),
        "fanout1_nodes": fanout1,
    }


def enumerate_128_structural_partitions() -> List[Dict[str, object]]:
    """
    Analytically enumerate non-uniform, non-contiguous, and level-skipping
    first-level partitions of A[0..127] and compute exact front-end LUT bounds.
    """
    candidates: List[Dict[str, object]] = []

    def min_or_luts(b: int, out_wires: int) -> int:
        if b <= out_wires:
            return 0
        return math.ceil((b - out_wires) / 5)

    # 1. Peeling t top-priority bits + m blocks [k_0..k_{m-1}]
    for t in [0, 1, 2, 3, 4, 5, 6, 8, 12, 16, 20, 24, 32]:
        rem = 128 - t
        for m in [2, 3, 4, 5, 6, 8]:
            # Balanced and skewed block sizes
            q, r = divmod(rem, m)
            parts: List[List[int]] = []
            parts.append([q + (1 if i < r else 0) for i in range(m)])
            # Skewed: maximize B0 or minimize B_{m-1} using zero-waste sizes 6,11,16,21,26,31,32
            if m == 4 and rem >= 100:
                for k3 in [6, 11, 16, 21, 26, 31, 32]:
                    for k2 in [26, 31, 32]:
                        left = rem - k3 - k2
                        if left >= 2:
                            k1 = min(32, left // 2)
                            k0 = left - k1
                            if 1 <= k0 <= 40 and 1 <= k1 <= 40:
                                parts.append([k0, k1, k2, k3])
            for ks in parts:
                # Stage 1 OR LUTs on blocks 1..m-1 leaving w_c <= 2 wires (subject to total <= 6 for S_top if m==4)
                l1 = sum(min_or_luts(b, 1) for b in ks[1:])
                # Also try leaving 2 wires per block (zero waste on 32 -> 6 LUTs!)
                l1_2w = sum(min_or_luts(b, 2) for b in ks[1:])
                if m == 4 and (2 * (m - 1) + t <= 6):
                    l1_best = l1_2w
                elif m == 4 and t == 0:
                    l1_best = l1_2w  # e.g. 32->2 wires takes 6 LUTs, 3*2=6 fits in 6-LUT!
                else:
                    l1_best = l1

                # Selector LUTs
                l_sel = 1 if m == 2 else (2 if m <= 4 else 3)
                # Mux LUTs per local bit (for m<=4: 1 LUT per bit; for m=5..8: >= 2 LUTs per bit!)
                mux_per_bit = 1 if m <= 4 else 2
                # Bit 0 can skip mux if aligned blocks (A[0], A[k0], ...)
                max_b = max(ks)
                l_mux = (max_b - 1) * mux_per_bit

                # Minimum possible tail LUTs for remaining bits (P[4..0], F or similar)
                # 32-to-5+F currently 17, theoretical >= 13-16
                l_front = l1_best + l_sel + l_mux
                candidates.append({
                    "t_peel": t,
                    "m_blocks": m,
                    "block_sizes": ks,
                    "l1_stage": l1_best,
                    "l_sel": l_sel,
                    "l_mux": l_mux,
                    "l_front": l_front,
                    "min_possible_total_est": l_front + (15 if max_b >= 24 else 12),
                })

    # Deduplicate and sort by l_front
    seen = set()
    uniq: List[Dict[str, object]] = []
    for c in sorted(candidates, key=lambda d: (d["min_possible_total_est"], d["l_front"])):
        key = (c["t_peel"], tuple(c["block_sizes"]))
        if key not in seen:
            seen.add(key)
            uniq.append(c)
    return uniq


def build_32to6_grouping_tasks() -> List[Tuple[str, List[List[int]], List[int], bool, bool, int, float]]:
    """Generate non-uniform, non-contiguous, and level-skipping groupings of M[1..31]."""
    tasks: List[Tuple[str, List[List[int]], List[int], bool, bool, int, float]] = []

    def add(lbl: str, grps: List[List[int]], peeled: List[int], pad0: bool = True, cg0: bool = False, budget: int = 16, to: float = 15.0) -> None:
        tasks.append((lbl, grps, peeled, pad0, cg0, budget, to))

    # 1. Standard 4x8 + peeled top bits (pad_g0_skip0=True saves 1 mux LUT!)
    g_4x8 = [list(range(1, 8)), list(range(8, 16)), list(range(16, 24)), list(range(24, 32))]
    add("m_4x8_target16", g_4x8, [], True, False, 16, 20.0)
    add("m_4x8_peel31_target16", [list(range(1, 8)), list(range(8, 16)), list(range(16, 24)), list(range(24, 31))], [31], True, False, 16, 20.0)
    add("m_4x8_peel30_31_target16", [list(range(1, 8)), list(range(8, 16)), list(range(16, 24)), list(range(24, 30))], [30, 31], True, False, 16, 20.0)

    # 2. Unequal 4-block partitions (zero-waste sizes 6, 7, 11) + peeling
    unequal_4 = [
        ("m_4blk_7_6_6_12", [list(range(1, 8)), list(range(8, 14)), list(range(14, 20)), list(range(20, 32))], [], True),
        ("m_4blk_6_6_6_13_peel31", [list(range(1, 7)), list(range(7, 13)), list(range(13, 19)), list(range(19, 31))], [31], True),
        ("m_4blk_6_6_7_12", [list(range(1, 7)), list(range(7, 13)), list(range(13, 20)), list(range(20, 32))], [], True),
        ("m_4blk_6_6_6_7_peel26_31", [list(range(1, 7)), list(range(7, 13)), list(range(13, 19)), list(range(19, 26))], list(range(26, 32)), True),
        ("m_4blk_6_7_7_7_peel28_31", [list(range(1, 7)), list(range(7, 14)), list(range(14, 21)), list(range(21, 28))], [28, 29, 30, 31], True),
        ("m_4blk_6_6_6_6_peel25_31", [list(range(1, 7)), list(range(7, 13)), list(range(13, 19)), list(range(19, 25))], list(range(25, 32)), True),
        ("m_4blk_5_6_6_6_peel24_31", [list(range(1, 6)), list(range(6, 12)), list(range(12, 18)), list(range(18, 24))], list(range(24, 32)), True),
        ("m_4blk_10_7_7_7", [list(range(1, 11)), list(range(11, 18)), list(range(18, 25)), list(range(25, 32))], [], True),
        ("m_4blk_9_8_7_7", [list(range(1, 10)), list(range(10, 18)), list(range(18, 25)), list(range(25, 32))], [], True),
        ("m_4blk_7_8_8_6_peel30_31", [list(range(1, 8)), list(range(8, 16)), list(range(16, 24)), list(range(24, 30))], [30, 31], True),
        ("m_4blk_7_8_8_5_peel29_31", [list(range(1, 8)), list(range(8, 16)), list(range(16, 24)), list(range(24, 29))], [29, 30, 31], True),
        ("m_4blk_5_7_7_7_peel27_31", [list(range(1, 6)), list(range(6, 13)), list(range(13, 20)), list(range(20, 27))], [27, 28, 29, 30, 31], True),
    ]
    for lbl, grps, pl, p0 in unequal_4:
        add(lbl, grps, pl, p0, False, 16, 15.0)

    # 3. 3-block unequal partitions (with & without peeling)
    unequal_3 = [
        ("m_3blk_11_10_10", [list(range(1, 12)), list(range(12, 22)), list(range(22, 32))], [], True),
        ("m_3blk_10_10_10_peel31", [list(range(1, 11)), list(range(11, 21)), list(range(21, 31))], [31], True),
        ("m_3blk_9_9_9_peel28_31", [list(range(1, 10)), list(range(10, 19)), list(range(19, 28))], [28, 29, 30, 31], True),
        ("m_3blk_8_8_8_peel25_31", [list(range(1, 9)), list(range(9, 17)), list(range(17, 25))], list(range(25, 32)), True),
        ("m_3blk_7_7_7_peel22_31", [list(range(1, 8)), list(range(8, 15)), list(range(15, 22))], list(range(22, 32)), True),
        ("m_3blk_6_6_6_peel19_31", [list(range(1, 7)), list(range(7, 13)), list(range(13, 19))], list(range(19, 32)), True),
    ]
    for lbl, grps, pl, p0 in unequal_3:
        add(lbl, grps, pl, p0, False, 16, 15.0)

    # 4. Non-contiguous groupings of M[1..31]
    non_contig = [
        ("m_noncontig_mod4", [list(range(4, 32, 4)), list(range(1, 32, 4)), list(range(2, 32, 4)), list(range(3, 32, 4))], [], False),
        ("m_noncontig_nibble_split", [
            [1, 2, 3, 8, 9, 10, 11],
            [4, 5, 6, 7, 12, 13, 14, 15],
            [16, 17, 18, 19, 24, 25, 26, 27],
            [20, 21, 22, 23, 28, 29, 30, 31],
        ], [], True),
        ("m_peel_n166_176_182_raw6", [list(range(1, 8)), list(range(8, 14)), list(range(16, 22)), list(range(24, 30))], [14, 15, 22, 23, 30, 31], True),
    ]
    for lbl, grps, pl, p0 in non_contig:
        add(lbl, grps, pl, p0, False, 16, 18.0)

    return tasks


def build_reduced_joint_sat_tasks(circ68: BlifCircuit) -> List[Tuple[str, List[str], int, float]]:
    """
    Build targeted & exhaustive multi-stage / non-local / joint-output windows
    on priority_dc_sat_best.blif (68 LUT-6).
    """
    tasks: List[Tuple[str, List[str], int, float]] = []
    seen: Set[frozenset[str]] = set()

    def add_win(lbl: str, nodes: Sequence[str], timeout_s: float = 20.0) -> None:
        fs = frozenset(nodes)
        if fs in seen or len(fs) < 2:
            return
        seen.add(fs)
        tasks.append((lbl, sorted(fs), len(fs) - 1, timeout_s))

    # 1. Targeted Joint 8-Output / Multi-Stage / Non-Convex windows (including Stage 1 + Stage 3 + new_F_hi + F)
    targeted = [
        ("J_P6_P5_n148_n154_newFhi_F", ["P[6]", "P[5]", "new_new_n148", "new_new_n154", "new_F_hi", "F"], 35.0),
        ("J_P6_P5_n142_n148_n154", ["P[6]", "P[5]", "new_new_n142", "new_new_n148", "new_new_n154"], 40.0),
        ("J_P6_P5_n142_n148_n154_newFhi", ["P[6]", "P[5]", "new_new_n142", "new_new_n148", "new_new_n154", "new_F_hi"], 35.0),
        ("J_P6_P5_newFhi_F", ["P[6]", "P[5]", "new_F_hi", "F"], 25.0),
        ("J_P6_P5_P4_newFhi_P3_F", ["P[6]", "P[5]", "P[4]", "new_F_hi", "P[3]", "F"], 35.0),
        ("J_P6_P5_P3_newFhi_F", ["P[6]", "P[5]", "P[3]", "new_F_hi", "F"], 30.0),
        ("J_P6_P5_P2_F", ["P[6]", "P[5]", "P[2]", "F"], 25.0),
        ("J_P6_P2_F_newFhi", ["P[6]", "P[2]", "F", "new_F_hi"], 25.0),
        ("J_Stage3_n166_176_182_P4_newFhi_P3", ["new_new_n166", "new_new_n176", "new_new_n182", "P[4]", "new_F_hi", "P[3]"], 45.0),
        ("J_Stage3_n176_182_P4_newFhi_P3", ["new_new_n176", "new_new_n182", "P[4]", "new_F_hi", "P[3]"], 45.0),
        ("J_Stage3_n166_176_182_P4_newFhi_P3_F", ["new_new_n166", "new_new_n176", "new_new_n182", "P[4]", "new_F_hi", "P[3]", "F"], 45.0),
        ("J_Stage3_P4_newFhi_P3_F_P2", ["P[4]", "new_F_hi", "P[3]", "F", "P[2]"], 30.0),
        ("J_Stage3_P4_P3_newFhi_P2_P1_P0_F", ["P[4]", "P[3]", "new_F_hi", "P[2]", "P[1]", "P[0]", "F"], 40.0),
        ("J_Stage6_newFhi_P3_P2_P1_P0_F", ["new_F_hi", "P[3]", "P[2]", "P[1]", "P[0]", "F"], 35.0),
        ("J_Stage6_P2_P1_P0_F_n188_n197_n199_n201", ["new_new_n188", "new_new_n197", "new_new_n199", "new_new_n201", "P[2]", "P[1]", "P[0]", "F"], 45.0),
        ("J_Stage5_6_n192_n194_n197_n199_P2_P1_P0", ["new_new_n192", "new_new_n194", "new_new_n197", "new_new_n199", "P[2]", "P[1]", "P[0]"], 45.0),
        ("J_Stage5_6_n190_n194_n188_n197_n201_n199_P2_P1", ["new_new_n190", "new_new_n194", "new_new_n188", "new_new_n197", "new_new_n201", "new_new_n199", "P[2]", "P[1]"], 45.0),
        ("J_Stage1_3_n148_n154_P6_P5_n166_P4_newFhi", ["new_new_n148", "new_new_n154", "P[6]", "P[5]", "new_new_n166", "P[4]", "new_F_hi"], 35.0),
        ("J_Stage1_3_n154_P6_newFhi_P3_F", ["new_new_n154", "P[6]", "new_F_hi", "P[3]", "F"], 30.0),
        ("J_nonconvex_n167_n168_P3_newFhi", ["new_new_n167", "new_new_n168", "P[3]", "new_F_hi"], 25.0),
        ("J_nonconvex_n161_n166_P3_newFhi", ["new_new_n161", "new_new_n166", "P[3]", "new_F_hi"], 25.0),
        ("J_nonconvex_P3_newFhi_n188_P2", ["P[3]", "new_F_hi", "new_new_n188", "P[2]"], 25.0),
        ("J_M30_31_P4_newFhi_P3_F", ["new_new_n167", "new_new_n168", "P[4]", "new_F_hi", "P[3]", "F"], 30.0),
        ("J_M14_15_n176_P3_newFhi_F", ["new_new_n169", "new_new_n170", "new_new_n176", "P[3]", "new_F_hi", "F"], 30.0),
    ]
    for lbl, nodes, to in targeted:
        if all(n in circ68.nodes for n in nodes):
            add_win(lbl, nodes, to)

    # 2. All connected 4-node windows across ALL 68 nodes (|X| <= 14, |Y| <= 4)
    adj: Dict[str, Set[str]] = {n: set() for n in circ68.nodes}
    for n, nd in circ68.nodes.items():
        for fi in nd.fanins:
            if fi in circ68.nodes:
                adj[n].add(fi)
                adj[fi].add(n)

    po_set = set(circ68.outputs)
    frontier: Set[frozenset[str]] = {frozenset([n]) for n in circ68.nodes}
    cones_4: Set[frozenset[str]] = set()
    cones_5: Set[frozenset[str]] = set()
    for sz in (2, 3, 4, 5):
        nxt: Set[frozenset[str]] = set()
        for fs in frontier:
            nbrs: Set[str] = set()
            for u in fs:
                nbrs |= adj[u]
            for v in nbrs:
                if v not in fs:
                    nfs = fs | {v}
                    nxt.add(nfs)
                    if sz == 4:
                        cones_4.add(nfs)
                    elif sz == 5 and (nfs & {"P[6]", "P[2]", "F", "new_F_hi", "P[3]", "P[4]", "P[5]"}):
                        cones_5.add(nfs)
        frontier = nxt

    for fs in sorted(cones_4, key=lambda s: sorted(s)):
        W = set(fs)
        X_set = {fi for w in W for fi in circ68.nodes[w].fanins if fi not in W}
        Y_set = {w for w in W if w in po_set or any(fo not in W for fo in circ68.nodes[w].fanouts)}
        if len(X_set) <= 14 and len(Y_set) <= 4:
            add_win("c4_" + "_".join(sorted(W)), list(W), 14.0)

    for fs in sorted(cones_5, key=lambda s: sorted(s)):
        W = set(fs)
        X_set = {fi for w in W for fi in circ68.nodes[w].fanins if fi not in W}
        Y_set = {w for w in W if w in po_set or any(fo not in W for fo in circ68.nodes[w].fanouts)}
        if len(X_set) <= 15 and len(Y_set) <= 4:
            add_win("c5_" + "_".join(sorted(W)), list(W), 18.0)

    return tasks


def run_abc_full_verify(blif_path: Path) -> Dict[str, object]:
    b_fwd = blif_path.as_posix()
    aig_fwd = AIG_PATH.as_posix()
    rec68_fwd = RECORD68_BLIF.as_posix()
    cmd = f"read_blif {b_fwd}; topo; print_stats; print_fanio; cec {aig_fwd} {b_fwd}; cec {rec68_fwd} {b_fwd}"
    proc = subprocess.run([str(ABC_EXE), "-c", cmd], capture_output=True, text=True, check=False)
    out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    nd_m = re.search(r"nd\s*=\s*(\d+)", out)
    lev_m = re.search(r"lev\s*=\s*(\d+)", out)
    edge_m = re.search(r"edge\s*=\s*(\d+)", out)
    return {
        "returncode": proc.returncode,
        "command": f'{ABC_EXE} -c "{cmd}"',
        "stdout": proc.stdout,
        "stderr": proc.stderr,
        "nd": int(nd_m.group(1)) if nd_m else None,
        "lev": int(lev_m.group(1)) if lev_m else None,
        "edge": int(edge_m.group(1)) if edge_m else None,
        "both_equivalent": out.count("Networks are equivalent") == 2,
    }


def self_test() -> None:
    # 1. Verify FastCegarSynthesizer reproduces 69->68 collapse on pr106_priority_size_2027.blif
    orig69 = Path(r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\peer_pr_baselines\pr106_priority_size_2027.blif")
    circ69 = BlifCircuit.parse(orig69)
    ctx69 = CircuitSatContext(circ69)
    syn = FastCegarSynthesizer(ctx69, {"new_F_hi", "P[3]", "new_new_n185"})
    res = syn.synthesize(r=2, max_fanin=6, max_cegar_iters=100, time_limit_s=10.0)
    assert res["status"] == "FOUND_REPLACEMENT", f"Self-test 69->68 failed: {res}"
    print(f"[SELF-TEST] FastCegarSynthesizer reproduced 69->68 collapse in {res['elapsed_s']}s (iters={res['iters']}).")

    # 2. Verify AnalyticJointSynthesizer reproduces 4-LUT tail on Stage 5+6 of 32->5+F
    circ68 = BlifCircuit.parse(RECORD68_BLIF)
    syn2 = FastCegarSynthesizer(CircuitSatContext(circ68), {"P[2]", "P[1]", "P[0]", "F", "new_F_hi", "P[3]"})
    res2 = syn2.synthesize(r=6, max_fanin=6, max_cegar_iters=50, time_limit_s=10.0)
    assert res2["status"] == "FOUND_REPLACEMENT", f"Self-test 6->6 failed: {res2}"
    print(f"[SELF-TEST] FastCegarSynthesizer reproduced 6-LUT Stage3+6 cone in {res2['elapsed_s']}s (iters={res2['iters']}).")


def emit_32to6_solution_into_68(res32: Dict[str, object], out_path: Path) -> None:
    """Splice a <=16-LUT 32->5+F replacement into priority_dc_sat_best.blif to yield <=67 LUTs."""
    circ68 = BlifCircuit.parse(RECORD68_BLIF)
    m_nodes = _identify_m_nodes(circ68)
    m_rev = {f"M[{k}]": v for k, v in m_nodes.items()}

    sub_nodes = {
        "new_new_n166", "new_new_n176", "new_new_n182", "P[4]", "new_F_hi", "P[3]",
        "new_new_n188", "new_new_n190", "new_new_n192", "new_new_n194", "new_new_n197", "new_new_n199", "new_new_n201",
        "P[2]", "P[1]", "P[0]", "F",
    }
    new_luts: List[Dict[str, object]] = []
    for out_name, fanins, tt in res32["pre_lut_defs"]:
        new_luts.append({"name": out_name, "fanins": [m_rev.get(fi, fi) for fi in fanins], "tt": tt})
    for ld in res32["candidate"]["luts"]:
        new_luts.append({"name": ld["name"], "fanins": [m_rev.get(fi, fi) for fi in ld["fanins"]], "tt": ld["tt"]})
    out_map: List[Dict[str, object]] = []
    for om in res32["candidate"]["outputs"]:
        if om["kind"] == "wire":
            out_map.append({"y": om["y"], "kind": "wire", "src": m_rev.get(om["src"], om["src"])})
        else:
            out_map.append(om)
    write_blif_with_replacement(circ68, sub_nodes, new_luts, out_map, out_path)


def main() -> None:
    t_start = time.time()
    self_test()

    print("\n[Phase 1] Auditing priority_dc_sat_best.blif (current 68-LUT record)...")
    audit = audit_record68()
    print(f"  Total LUTs={audit['total_luts']}, max_lev={audit['max_level']}, edges={audit['total_edges']}")
    for sk, sv in audit["stages"].items():
        print(f"    {sk}: {sv['count']} LUTs")

    print("\n[Phase 2] Analytic enumeration of non-uniform / level-skipping 128-bit front-end partitions...")
    struct_128 = enumerate_128_structural_partitions()
    print(f"  Enumerated {len(struct_128)} structural partition templates. Top 8 by L_front:")
    for c in struct_128[:8]:
        print(f"    t_peel={c['t_peel']}, m={c['m_blocks']}, blocks={c['block_sizes']} -> L_front={c['l_front']} (L1={c['l1_stage']}, sel={c['l_sel']}, mux={c['l_mux']})")

    # Build 128-bit joint-8 SAT tasks for compact partitions (if any have l_front <= 52 and narrow width)
    tasks_128: List[Tuple[str, int, List[List[int]], int, float]] = []
    # Example peeled + non-uniform 4-block slices (scoring Stage 1+2+3+... where n_x <= 20)
    # Also test peeling t=1,2,3,4 on 4-block with unequal blocks for small joint-8 stages
    for t_p, bs in [(4, [31, 31, 31, 31]), (1, [32, 32, 32, 31]), (6, [31, 31, 30, 30])]:
        pos = 0
        grps = []
        for b in bs:
            grps.append(list(range(pos, pos + b)))
            pos += b
        tasks_128.append((f"full128_peel{t_p}_{'_'.join(map(str, bs))}", t_p, grps, 67, 20.0))

    print(f"\n[Phase 3] Multicore ({MAX_WORKERS} workers) Non-Uniform / Level-Skipping / Non-Contiguous 32->5+F SAT (target <= 16 LUTs => total <= 67)...")
    tasks_32 = build_32to6_grouping_tasks()
    res_32_list: List[Dict[str, object]] = []
    best_67_written = False

    with concurrent.futures.ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for res in ex.map(_worker_32to6_grouping, tasks_32):
            res_32_list.append(res)
            print(f"  [{res['label']}] => {res['status']} (pre={res.get('pre_luts')}, r={res.get('r')}, n={res.get('n')}, t={res.get('elapsed_s')}s)")
            if res["status"] == "FOUND_REPLACEMENT" and not best_67_written:
                emit_32to6_solution_into_68(res, NONUNIFORM_BEST_BLIF)
                best_67_written = True

    # Run 128-bit joint-8 tasks (reporting width skips cleanly too)
    res_128_list: List[Dict[str, object]] = []
    if tasks_128:
        with concurrent.futures.ProcessPoolExecutor(max_workers=min(MAX_WORKERS, len(tasks_128))) as ex:
            for res in ex.map(_worker_128_nonuniform_joint8, tasks_128):
                res_128_list.append(res)
                print(f"  [{res['label']}] => {res['status']} (pre={res.get('pre_luts')}, r={res.get('r_budget')}, n_x={res.get('n_x')})")

    print(f"\n[Phase 4] Multicore ({MAX_WORKERS} workers) Non-Local Multi-Stage / Joint-Output / Non-Convex + Exhaustive 4->3 & 5->4 SAT on 68-LUT netlist...")
    circ68 = BlifCircuit.parse(RECORD68_BLIF)
    tasks_win = build_reduced_joint_sat_tasks(circ68)
    print(f"  Total circuit windows queued: {len(tasks_win)}")

    win_summary = {"total": len(tasks_win), "unsat_proven": 0, "found": 0, "timeout_or_other": 0}
    win_targeted_details: List[Dict[str, object]] = []
    win_found_details: List[Dict[str, object]] = []
    win_timeouts: List[Dict[str, object]] = []

    with concurrent.futures.ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for res in ex.map(_worker_circuit_window, tasks_win):
            if res["label"].startswith("J_"):
                win_targeted_details.append(res)
                print(f"  [{res['label']}] ({res['k']}->{res['r']}, |X|={res['n']}, |Y|={res['p']}) => {res['status']} ({res['elapsed_s']}s, cex={res['num_cex']})")
            if res["status"] == "UNSAT_PROVEN":
                win_summary["unsat_proven"] += 1
            elif res["status"] == "FOUND_REPLACEMENT":
                win_summary["found"] += 1
                win_found_details.append(res)
                print(f"  [FOUND <= 67!] {res['label']}: {res['k']}->{res['r']} LUTs!")
                if not best_67_written:
                    write_blif_with_replacement(
                        circ68,
                        set(res["window"]),
                        res["candidate"]["luts"],
                        res["candidate"]["outputs"],
                        NONUNIFORM_BEST_BLIF,
                    )
                    best_67_written = True
            else:
                win_summary["timeout_or_other"] += 1
                win_timeouts.append({"label": res["label"], "status": res["status"], "k": res["k"], "n": res["n"], "p": res["p"], "elapsed_s": res["elapsed_s"]})

    print(f"  Window summary: {win_summary}")

    abc_verif = None
    if best_67_written and NONUNIFORM_BEST_BLIF.exists():
        print(f"\n[Phase 5] Verifying {NONUNIFORM_BEST_BLIF} with stock abc.exe...")
        abc_verif = run_abc_full_verify(NONUNIFORM_BEST_BLIF)
        print(abc_verif["stdout"])

    report = {
        "record68_audit": audit,
        "structural_128_partitions_top25": struct_128[:25],
        "structural_128_joint8_runs": res_128_list,
        "nonuniform_32to6_runs": res_32_list,
        "circuit_window_summary": win_summary,
        "targeted_multistage_joint_windows": win_targeted_details,
        "found_67_candidates": win_found_details,
        "window_timeouts": win_timeouts,
        "best_67_blif": str(NONUNIFORM_BEST_BLIF) if best_67_written else None,
        "abc_verification": abc_verif,
        "total_elapsed_s": round(time.time() - t_start, 3),
    }
    NONUNIFORM_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved report to {NONUNIFORM_JSON} ({report['total_elapsed_s']}s)")


if __name__ == "__main__":
    main()
