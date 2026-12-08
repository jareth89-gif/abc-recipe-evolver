#!/usr/bin/env python3
"""
Exact Don't-Care-Aware SAT Collapse & Resynthesis for EPFL priority (pr106_priority_size_2027.blif).

Implements:
1. BLIF parser & exact CNF Tseitin encoder (PySAT Cadical195).
2. Exact TFI-SDC (reachable assignments from primary inputs) & TFO-ODC (miter SAT checking PO equivalence).
3. Exact 2-copy Miter SAT for 1-LUT-6 support reduction, fanout-1 collapse, and valid-bit F absorption.
4. Exact CEGAR (k -> k-1) LUT-6 DAG synthesis over arbitrary incompletely specified / TFO-coupled windows.
5. Targeted search over the 5 under-filled LUTs (P[6], P[3], P[2], new_F_hi, F),
   cross-stage cones (Stage 1+2, Stage 3+4+5, Stage 5+6), fanout-1 nodes (M[8], M[16], M[24]),
   and exhaustive small connected windows across the 69-LUT netlist.
"""

from __future__ import annotations

import itertools
import json
import os
import random
import subprocess
import sys
import threading
import time
from collections import deque
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

from pysat.solvers import Cadical195, Glucose42


BLIF_PATH = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\peer_pr_baselines\pr106_priority_size_2027.blif"
)
AIG_PATH = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\lsils-benchmarks\random_control\priority.aig"
)
ABC_EXE = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\abc.exe"
)
OUT_DIR = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\epfl_idea_workers"
)
BEST_BLIF_PATH = OUT_DIR / "priority_dc_sat_best.blif"
RESULT_JSON_PATH = OUT_DIR / "priority_dc_sat_result.json"


@dataclass
class LutNode:
    name: str
    fanins: List[str]
    cubes: List[Tuple[str, int]]
    tt: int  # Bit i corresponds to assignment where fanin[j] = (i >> j) & 1
    level: int = 0
    fanouts: List[str] = field(default_factory=list)


class BlifCircuit:
    def __init__(self, model_name: str, inputs: List[str], outputs: List[str], nodes: Dict[str, LutNode]):
        self.model_name = model_name
        self.inputs = inputs
        self.outputs = outputs
        self.nodes = nodes
        self.topo_order: List[str] = []
        self._build_graph()

    def _build_graph(self) -> None:
        for nd in self.nodes.values():
            nd.fanouts.clear()
        for name, nd in self.nodes.items():
            for fi in nd.fanins:
                if fi in self.nodes:
                    self.nodes[fi].fanouts.append(name)

        indeg = {name: sum(1 for fi in nd.fanins if fi in self.nodes) for name, nd in self.nodes.items()}
        q = deque([name for name, d in indeg.items() if d == 0])
        order: List[str] = []
        while q:
            u = q.popleft()
            order.append(u)
            u_lvl = self.nodes[u].level
            for v in self.nodes[u].fanouts:
                if u_lvl + 1 > self.nodes[v].level:
                    self.nodes[v].level = u_lvl + 1
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
        for name, nd in self.nodes.items():
            if all(fi not in self.nodes for fi in nd.fanins):
                nd.level = 1
        # Recompute levels cleanly in topo order
        for u in order:
            nd = self.nodes[u]
            nd.level = 1 + max((self.nodes[fi].level for fi in nd.fanins if fi in self.nodes), default=0)
        assert len(order) == len(self.nodes), "Cycle detected in BLIF!"
        self.topo_order = order

    @classmethod
    def parse(cls, path: Path) -> "BlifCircuit":
        raw_lines = path.read_text(encoding="utf-8").splitlines()
        # Join backslash continuations
        lines: List[str] = []
        buf = ""
        for line in raw_lines:
            stripped = line.strip()
            if not stripped or stripped.startswith("#"):
                continue
            if stripped.endswith("\\"):
                buf += " " + stripped[:-1].strip()
            else:
                buf += " " + stripped
                lines.append(buf.strip())
                buf = ""
        if buf.strip():
            lines.append(buf.strip())

        model_name = "top"
        inputs: List[str] = []
        outputs: List[str] = []
        nodes: Dict[str, LutNode] = {}

        i = 0
        while i < len(lines):
            toks = lines[i].split()
            if toks[0] == ".model":
                model_name = toks[1]
            elif toks[0] == ".inputs":
                inputs.extend(toks[1:])
            elif toks[0] == ".outputs":
                outputs.extend(toks[1:])
            elif toks[0] == ".names":
                fanins = toks[1:-1]
                out_name = toks[-1]
                cubes: List[Tuple[str, int]] = []
                i += 1
                while i < len(lines) and not lines[i].startswith("."):
                    parts = lines[i].split()
                    if len(parts) == 1 and len(fanins) == 0:
                        cubes.append(("", int(parts[0])))
                    else:
                        cubes.append((parts[0], int(parts[1])))
                    i += 1
                tt = cls._cubes_to_tt(len(fanins), cubes)
                nodes[out_name] = LutNode(name=out_name, fanins=fanins, cubes=cubes, tt=tt)
                continue
            elif toks[0] == ".end":
                break
            i += 1

        return cls(model_name, inputs, outputs, nodes)

    @staticmethod
    def _cubes_to_tt(m: int, cubes: List[Tuple[str, int]]) -> int:
        if not cubes:
            return 0
        # Determine if onset (all 1) or offset (all 0)
        vals = {v for _, v in cubes}
        assert len(vals) == 1, f"Mixed cube output values: {cubes}"
        is_onset = next(iter(vals)) == 1
        tt = 0
        for idx in range(1 << m):
            matched = False
            for pat, _ in cubes:
                ok = True
                for j, ch in enumerate(pat):
                    if ch == "-":
                        continue
                    bit = (idx >> j) & 1
                    if (ch == "1" and bit == 0) or (ch == "0" and bit == 1):
                        ok = False
                        break
                if ok:
                    matched = True
                    break
            out_bit = matched if is_onset else (not matched)
            if out_bit:
                tt |= 1 << idx
        return tt

    def simulate(self, pi_vals: Dict[str, int]) -> Dict[str, int]:
        vals = dict(pi_vals)
        for name in self.topo_order:
            nd = self.nodes[name]
            idx = 0
            for j, fi in enumerate(nd.fanins):
                idx |= (vals[fi] & 1) << j
            vals[name] = (nd.tt >> idx) & 1
        return vals

    def tfi_cone(self, roots: Set[str]) -> Set[str]:
        cone: Set[str] = set()
        stack = [r for r in roots if r in self.nodes]
        while stack:
            u = stack.pop()
            if u in cone:
                continue
            cone.add(u)
            for fi in self.nodes[u].fanins:
                if fi in self.nodes and fi not in cone:
                    stack.append(fi)
        return cone

    def tfo_cone(self, seeds: Set[str]) -> Set[str]:
        cone: Set[str] = set()
        stack = list(seeds)
        while stack:
            u = stack.pop()
            for fo in self.nodes[u].fanouts if u in self.nodes else []:
                if fo not in cone:
                    cone.add(fo)
                    stack.append(fo)
        return cone


def encode_lut_clauses(fanin_vars: List[int], out_var: int, tt: int) -> List[List[int]]:
    """Exact CNF clauses for out_var <-> tt(fanin_vars)."""
    m = len(fanin_vars)
    clauses: List[List[int]] = []
    for idx in range(1 << m):
        b = (tt >> idx) & 1
        cl = [(-fanin_vars[j] if ((idx >> j) & 1) else fanin_vars[j]) for j in range(m)]
        cl.append(out_var if b else -out_var)
        clauses.append(cl)
    return clauses


def encode_xor(a: int, b: int, out: int) -> List[List[int]]:
    return [
        [-a, -b, -out],
        [a, b, -out],
        [-a, b, out],
        [a, -b, out],
    ]


def encode_or(lits: List[int], out: int) -> List[List[int]]:
    if not lits:
        return [[-out]]
    clauses = [[-x, out] for x in lits]
    clauses.append(lits + [-out])
    return clauses


def encode_and(lits: List[int], out: int) -> List[List[int]]:
    if not lits:
        return [[out]]
    clauses = [[x, -out] for x in lits]
    clauses.append([-x for x in lits] + [out])
    return clauses


class CircuitSatContext:
    """Builds and verifies full Tseitin encoding of the BLIF circuit."""

    def __init__(self, circ: BlifCircuit):
        self.circ = circ
        self.next_var = 1
        self.orig_vars: Dict[str, int] = {}
        self.base_clauses: List[List[int]] = []
        self._build_base()

    def new_var(self) -> int:
        v = self.next_var
        self.next_var += 1
        return v

    def _build_base(self) -> None:
        for pi in self.circ.inputs:
            self.orig_vars[pi] = self.new_var()
        for name in self.circ.topo_order:
            self.orig_vars[name] = self.new_var()
            nd = self.circ.nodes[name]
            fvars = [self.orig_vars[fi] for fi in nd.fanins]
            self.base_clauses.extend(encode_lut_clauses(fvars, self.orig_vars[name], nd.tt))

    def verify_cnf_vs_sim(self, trials: int = 100) -> bool:
        rng = random.Random(2027)
        with Cadical195(bootstrap_with=self.base_clauses) as s:
            for _ in range(trials):
                pi_vals = {pi: rng.randint(0, 1) for pi in self.circ.inputs}
                # Bias toward sparse vectors too so higher-order priority bits get exercised
                if rng.random() < 0.7:
                    k = rng.randint(0, min(5, len(self.circ.inputs)))
                    pi_vals = {pi: 0 for pi in self.circ.inputs}
                    for p in rng.sample(self.circ.inputs, k):
                        pi_vals[p] = 1
                sim = self.circ.simulate(pi_vals)
                assump = [self.orig_vars[pi] if pi_vals[pi] else -self.orig_vars[pi] for pi in self.circ.inputs]
                sat = s.solve(assumptions=assump)
                if not sat:
                    return False
                model = set(s.get_model())
                for name, val in sim.items():
                    v = self.orig_vars[name]
                    mval = 1 if v in model else 0
                    if mval != val:
                        return False
        return True

    def window_interface(self, W: Set[str]) -> Tuple[List[str], List[str], List[str]]:
        """Return (X inputs, Y outputs, Z_tfo nodes in topo order)."""
        X_set: Set[str] = set()
        for w in W:
            for fi in self.circ.nodes[w].fanins:
                if fi not in W:
                    X_set.add(fi)
        po_set = set(self.circ.outputs)
        Y_set: Set[str] = set()
        for w in W:
            if w in po_set or any(fo not in W for fo in self.circ.nodes[w].fanouts):
                Y_set.add(w)
        Z_set = self.circ.tfo_cone(Y_set) - W
        # Sort X deterministically, Y and Z in topo order
        X = sorted(X_set)
        Y = [n for n in self.circ.topo_order if n in Y_set]
        Z = [n for n in self.circ.topo_order if n in Z_set]
        return X, Y, Z

    def build_tfo_miter(
        self, W: Set[str], Y: List[str], Z: List[str]
    ) -> Tuple[List[List[int]], Dict[str, int], int, int]:
        """
        Build miter clauses on top of base_clauses where Y variables are replaced by rep_vars[y]
        and Z nodes are recomputed using rep_vars.
        Returns (clauses, rep_vars, any_diff_var, max_var).
        """
        nv = self.next_var
        clauses = [list(c) for c in self.base_clauses]
        rep_vars: Dict[str, int] = {}
        for y in Y:
            rep_vars[y] = nv
            nv += 1
        for z in Z:
            rep_vars[z] = nv
            nv += 1
        for z in Z:
            nd = self.circ.nodes[z]
            fvars = [rep_vars[fi] if fi in rep_vars else self.orig_vars[fi] for fi in nd.fanins]
            clauses.extend(encode_lut_clauses(fvars, rep_vars[z], nd.tt))

        po_affected = [po for po in self.circ.outputs if po in rep_vars]
        diff_vars: List[int] = []
        for po in po_affected:
            dv = nv
            nv += 1
            clauses.extend(encode_xor(self.orig_vars[po], rep_vars[po], dv))
            diff_vars.append(dv)
        any_diff = nv
        nv += 1
        clauses.extend(encode_or(diff_vars, any_diff))
        return clauses, rep_vars, any_diff, nv - 1

    def profile_node_dcs(self, node: str) -> Dict[str, object]:
        """Compute exact TFI-SDC and TFO-ODC minterms for a single node."""
        nd = self.circ.nodes[node]
        m = len(nd.fanins)
        clauses, rep_vars, any_diff, _ = self.build_tfo_miter({node}, [node], self.window_interface({node})[2])
        sdc_count = 0
        odc_count = 0
        care_count = 0
        forced_0 = 0
        forced_1 = 0
        with Cadical195(bootstrap_with=clauses) as s:
            for idx in range(1 << m):
                assump = [
                    self.orig_vars[nd.fanins[j]] if ((idx >> j) & 1) else -self.orig_vars[nd.fanins[j]]
                    for j in range(m)
                ]
                if not s.solve(assumptions=assump):
                    sdc_count += 1
                    continue
                # Flip rep_vars[node] relative to orig_vars[node]
                orig_b = (nd.tt >> idx) & 1
                rep_lit = -rep_vars[node] if orig_b else rep_vars[node]
                if not s.solve(assumptions=assump + [rep_lit, any_diff]):
                    odc_count += 1
                else:
                    care_count += 1
                    if orig_b == 0:
                        forced_0 += 1
                    else:
                        forced_1 += 1
        return {
            "node": node,
            "fanins": nd.fanins,
            "num_fanins": m,
            "fanouts": nd.fanouts,
            "total_minterms": 1 << m,
            "tfi_sdc": sdc_count,
            "tfo_odc": odc_count,
            "exact_care": care_count,
            "forced_0": forced_0,
            "forced_1": forced_1,
        }

    def check_1lut_window_candidates(
        self, W: Set[str], target_y: str, candidate_pool: List[str], max_inputs: int = 6
    ) -> Dict[str, object]:
        """
        Exact 2-copy Miter SAT test:
        Can window W (with single relevant output target_y) be replaced by 1 LUT-k (k <= max_inputs)
        over ANY subset S subseteq candidate_pool with |S| <= max_inputs?
        Tests:
          - constant 0 / 1 (|S|=0)
          - single wires (|S|=1)
          - dropping inputs / all subsets up to size max_inputs (when C(pool, k) is tractable)
        Returns dict with status ('FOUND_1LUT' or 'UNSAT_ALL') and details + TT if found.
        """
        _, Y, Z = self.window_interface(W)
        assert Y == [target_y], f"Expected single output {target_y}, got {Y}"

        clauses_1, rep_1, diff_1, max_v1 = self.build_tfo_miter(W, Y, Z)
        offset = max_v1

        def shift_cl(cl: List[int]) -> List[int]:
            return [(x + offset if x > 0 else x - offset) for x in cl]

        clauses_2 = [shift_cl(c) for c in clauses_1]
        orig_2 = {k: v + offset for k, v in self.orig_vars.items()}
        rep_2 = {k: v + offset for k, v in rep_1.items()}
        diff_2 = diff_1 + offset

        nv = max_v1 + offset + 1
        combined = clauses_1 + clauses_2

        # Copy 1: orig[y] == 0, rep[y] == 1, diff_1 == 1  (y is forced to 0 under A1)
        combined.append([-self.orig_vars[target_y]])
        combined.append([rep_1[target_y]])
        combined.append([diff_1])

        # Copy 2: orig[y] == 1, rep[y] == 0, diff_2 == 1  (y is forced to 1 under A2)
        combined.append([orig_2[target_y]])
        combined.append([-rep_2[target_y]])
        combined.append([diff_2])

        # Equality selector eq[u] -> (orig_1[u] == orig_2[u])
        eq_sel: Dict[str, int] = {}
        for u in candidate_pool:
            ev = nv
            nv += 1
            eq_sel[u] = ev
            v1 = self.orig_vars[u]
            v2 = orig_2[u]
            combined.append([-ev, -v1, v2])
            combined.append([-ev, v1, -v2])

        tested_subsets = 0
        sample_cex: Optional[Dict[str, object]] = None
        with Cadical195(bootstrap_with=combined) as s:
            # First test size 0 (constant), size 1 (wire), ..., up to min(max_inputs, len(pool))
            for sz in range(0, min(max_inputs, len(candidate_pool)) + 1):
                for sub in itertools.combinations(candidate_pool, sz):
                    tested_subsets += 1
                    assump = [eq_sel[u] for u in sub]
                    if not s.solve(assumptions=assump):
                        # UNSAT -> valid 1-LUT replacement over `sub` exists!
                        tt = self._extract_1lut_tt(clauses_1, rep_1[target_y], diff_1, target_y, list(sub))
                        return {
                            "status": "FOUND_1LUT",
                            "target": target_y,
                            "window": sorted(W),
                            "replacement_inputs": list(sub),
                            "replacement_tt": tt,
                            "tested_subsets": tested_subsets,
                        }
                    elif sample_cex is None and sz == min(max_inputs, len(candidate_pool)):
                        m = set(s.get_model())
                        sample_cex = {
                            "subset": list(sub),
                            "sub_vals": [1 if self.orig_vars[u] in m else 0 for u in sub],
                        }
        return {
            "status": "UNSAT_ALL",
            "target": target_y,
            "window": sorted(W),
            "candidate_pool": candidate_pool,
            "tested_subsets": tested_subsets,
            "sample_counterexample": sample_cex,
        }

    def _extract_1lut_tt(
        self, clauses_1: List[List[int]], rep_y: int, diff_1: int, target_y: str, inputs: List[str]
    ) -> int:
        k = len(inputs)
        tt = 0
        with Cadical195(bootstrap_with=clauses_1) as s:
            for idx in range(1 << k):
                assump = [
                    self.orig_vars[inputs[j]] if ((idx >> j) & 1) else -self.orig_vars[inputs[j]]
                    for j in range(k)
                ]
                # Check if forced to 1 (orig=1, rep=0, diff=1 is SAT)
                must_1 = s.solve(assumptions=assump + [self.orig_vars[target_y], -rep_y, diff_1])
                if must_1:
                    tt |= 1 << idx
        return tt


class ExactCegarSynthesizer:
    """
    Exact SAT-based CEGAR LUT-6 DAG synthesizer for replacing window W (inputs X, outputs Y)
    with r <= k-1 LUT-6 nodes (allowing direct wires from X or constants 0/1).
    """

    def __init__(self, ctx: CircuitSatContext, W: Set[str]):
        self.ctx = ctx
        self.circ = ctx.circ
        self.W = W
        self.X, self.Y, self.Z = ctx.window_interface(W)
        # Convex if X & Z is empty. Also safe if every node in X & Z only depends on POs in Y
        # (since any valid replacement must preserve all POs, so rep_vars[v] == orig_vars[v] on X & Z).
        po_set = set(self.circ.outputs)
        non_po_Y = {y for y in self.Y if y not in po_set}
        non_po_tfo = self.circ.tfo_cone(non_po_Y) - W
        self.is_convex = len(set(self.X) & non_po_tfo) == 0
        self.miter_clauses, self.rep_vars, self.any_diff, self.miter_max_var = ctx.build_tfo_miter(
            W, self.Y, self.Z
        )

    def _get_permissible_outputs(self, miter_solver: Cadical195, pi_assump: List[int]) -> List[Tuple[int, ...]]:
        """Given fixed PI assignment (via pi_assump), find all y in {0,1}^|Y| that produce any_diff == 0."""
        p = len(self.Y)
        perm: List[Tuple[int, ...]] = []
        for y_bits in itertools.product((0, 1), repeat=p):
            y_assump = [
                self.rep_vars[self.Y[l]] if y_bits[l] else -self.rep_vars[self.Y[l]]
                for l in range(p)
            ]
            # Check if any_diff CAN be 1 under this y_bits and pi_assump
            breaks_po = miter_solver.solve(assumptions=pi_assump + y_assump + [self.any_diff])
            if not breaks_po:
                perm.append(y_bits)
        return perm

    def synthesize(
        self, r: int, max_fanin: int = 6, max_cegar_iters: int = 120, time_limit_s: float = 15.0
    ) -> Dict[str, object]:
        t0 = time.time()
        n = len(self.X)
        p = len(self.Y)
        if not self.is_convex:
            return {
                "status": "NON_CONVEX_SKIPPED",
                "r": r,
                "n": n,
                "p": p,
                "iters": 0,
                "num_cex": 0,
                "elapsed_s": 0.0,
            }

        # Build initial counterexamples by testing random sparse + dense PIs
        cex_list: List[Tuple[Tuple[int, ...], List[Tuple[int, ...]]]] = []
        seen_x: Set[Tuple[int, ...]] = set()

        with Cadical195(bootstrap_with=self.miter_clauses) as miter_s:
            # Seed with all-zero + all one-hot PI vectors (up to len(inputs)) + sparse random vectors
            seed_pis: List[Dict[str, int]] = [{pi: 0 for pi in self.circ.inputs}]
            for i in range(len(self.circ.inputs)):
                pv = {pi: 0 for pi in self.circ.inputs}
                pv[self.circ.inputs[i]] = 1
                seed_pis.append(pv)
            rng = random.Random(106)
            for _ in range(32):
                k_hot = rng.randint(2, min(6, len(self.circ.inputs)))
                pv = {pi: 0 for pi in self.circ.inputs}
                for p_name in rng.sample(self.circ.inputs, k_hot):
                    pv[p_name] = 1
                seed_pis.append(pv)

            for pv in seed_pis:
                sv = self.circ.simulate(pv)
                x_vec = tuple(sv[xi] for xi in self.X)
                if x_vec not in seen_x:
                    seen_x.add(x_vec)
                    pi_assump = [
                        self.ctx.orig_vars[pi] if pv[pi] else -self.ctx.orig_vars[pi]
                        for pi in self.circ.inputs
                    ]
                    perm = self._get_permissible_outputs(miter_s, pi_assump)
                    cex_list.append((x_vec, perm))
                    if len(cex_list) >= 48:
                        break

            for it in range(max_cegar_iters):
                if time.time() - t0 > time_limit_s:
                    return {
                        "status": "TIMEOUT",
                        "r": r,
                        "n": n,
                        "p": p,
                        "iters": it,
                        "num_cex": len(cex_list),
                        "elapsed_s": round(time.time() - t0, 3),
                    }

                solve_status, cand = self._solve_synthesizer(
                    r, max_fanin, cex_list, timeout_s=max(0.5, time_limit_s - (time.time() - t0))
                )
                if solve_status == "TIMEOUT":
                    return {
                        "status": "TIMEOUT",
                        "r": r,
                        "n": n,
                        "p": p,
                        "iters": it,
                        "num_cex": len(cex_list),
                        "elapsed_s": round(time.time() - t0, 3),
                    }
                if solve_status == "UNSAT":
                    return {
                        "status": "UNSAT_PROVEN",
                        "r": r,
                        "n": n,
                        "p": p,
                        "iters": it,
                        "num_cex": len(cex_list),
                        "elapsed_s": round(time.time() - t0, 3),
                    }

                # Verify candidate against full miter!
                sat_cex, model = self._verify_candidate_in_miter(cand, miter_s)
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

                x_vec = tuple(1 if self.ctx.orig_vars[xi] in model else 0 for xi in self.X)
                pi_assump = [
                    self.ctx.orig_vars[pi] if (self.ctx.orig_vars[pi] in model) else -self.ctx.orig_vars[pi]
                    for pi in self.circ.inputs
                ]
                perm = self._get_permissible_outputs(miter_s, pi_assump)
                # Note: even if x_vec was in seen_x, a new PI assignment with same x_vec could tighten perm!
                merged = False
                for idx_c, (old_x, old_perm) in enumerate(cex_list):
                    if old_x == x_vec:
                        new_perm = [y for y in old_perm if y in perm]
                        if len(new_perm) < len(old_perm):
                            cex_list[idx_c] = (old_x, new_perm)
                            merged = True
                            break
                if not merged:
                    seen_x.add(x_vec)
                    cex_list.append((x_vec, perm))

        return {
            "status": "MAX_ITERS",
            "r": r,
            "n": n,
            "p": p,
            "iters": max_cegar_iters,
            "num_cex": len(cex_list),
            "elapsed_s": round(time.time() - t0, 3),
        }

    def _solve_synthesizer(
        self,
        r: int,
        max_fanin: int,
        cex_list: List[Tuple[Tuple[int, ...], List[Tuple[int, ...]]]],
        timeout_s: float,
    ) -> Tuple[str, Optional[Dict[str, object]]]:
        """
        Solve SAT for r LUT-6s consistent with all (x_vec, perm_set) in cex_list.
        Sources for LUT j: 0 = CONST_0, 1..n = X[0..n-1], n+1..n+j = LUT[0..j-1].
        Outputs: 0 = CONST_0, 1 = CONST_1, 2..n+1 = X[0..n-1], n+2..n+r+1 = LUT[0..r-1].
        """
        n = len(self.X)
        p = len(self.Y)
        nv = 1
        clauses: List[List[int]] = []

        def new_v() -> int:
            nonlocal nv
            v = nv
            nv += 1
            return v

        # Fanin selectors: sel[j][s][src]
        sel: List[List[List[int]]] = []
        tt: List[List[int]] = []
        for j in range(r):
            num_src = 1 + n + j  # 0=CONST_0, 1..n=X, n+1..n+j=prev LUTs
            j_sel: List[List[int]] = []
            for s in range(max_fanin):
                s_vars = [new_v() for _ in range(num_src)]
                # Exactly one source selected for port s
                clauses.append(list(s_vars))
                for a in range(num_src):
                    for b in range(a + 1, num_src):
                        clauses.append([-s_vars[a], -s_vars[b]])
                j_sel.append(s_vars)
            # Ordered ports to break pin-permutation symmetry:
            # port s can pick src <= port (s+1) src, and distinct unless CONST_0
            for s in range(max_fanin - 1):
                for a in range(1, num_src):
                    # If port s picks a (>0), port s+1 must pick > a
                    for b in range(0, a + 1):
                        clauses.append([-j_sel[s][a], -j_sel[s + 1][b]])
            sel.append(j_sel)
            tt.append([new_v() for _ in range(1 << max_fanin)])

        # Output selectors: out_sel[l][osrc] over 0=CONST0, 1=CONST1, 2..n+1=X, n+2..n+r+1=LUTs
        num_osrc = 2 + n + r
        out_sel: List[List[int]] = []
        for l in range(p):
            ov = [new_v() for _ in range(num_osrc)]
            clauses.append(list(ov))
            for a in range(num_osrc):
                for b in range(a + 1, num_osrc):
                    clauses.append([-ov[a], -ov[b]])
            out_sel.append(ov)

        # Evaluate each counterexample
        for x_vec, perm in cex_list:
            if not perm:
                return "UNSAT", None
            # Source values for this cex
            # Base constants/X are known; prev LUT outputs are variables
            lut_vals = [new_v() for _ in range(r)]
            for j in range(r):
                num_src = 1 + n + j
                port_vals = [new_v() for _ in range(max_fanin)]
                for s in range(max_fanin):
                    pv = port_vals[s]
                    # src 0 -> CONST_0
                    clauses.append([-sel[j][s][0], -pv])
                    for xi_idx in range(n):
                        sv = sel[j][s][1 + xi_idx]
                        if x_vec[xi_idx] == 1:
                            clauses.append([-sv, pv])
                        else:
                            clauses.append([-sv, -pv])
                    for pj in range(j):
                        sv = sel[j][s][1 + n + pj]
                        lv = lut_vals[pj]
                        clauses.append([-sv, -lv, pv])
                        clauses.append([-sv, lv, -pv])
                # LUT truth table lookup: for each idx in 0..63
                for idx in range(1 << max_fanin):
                    lits = [(-port_vals[s] if ((idx >> s) & 1) else port_vals[s]) for s in range(max_fanin)]
                    clauses.append(lits + [-tt[j][idx], lut_vals[j]])
                    clauses.append(lits + [tt[j][idx], -lut_vals[j]])

            # Output values for this cex
            out_vals = [new_v() for _ in range(p)]
            for l in range(p):
                ov = out_vals[l]
                clauses.append([-out_sel[l][0], -ov])
                clauses.append([-out_sel[l][1], ov])
                for xi_idx in range(n):
                    sv = out_sel[l][2 + xi_idx]
                    if x_vec[xi_idx] == 1:
                        clauses.append([-sv, ov])
                    else:
                        clauses.append([-sv, -ov])
                for j in range(r):
                    sv = out_sel[l][2 + n + j]
                    lv = lut_vals[j]
                    clauses.append([-sv, -lv, ov])
                    clauses.append([-sv, lv, -ov])

            # Constraint: out_vals in perm
            if len(perm) < (1 << p):
                all_tuples = set(itertools.product((0, 1), repeat=p))
                forbidden = all_tuples - set(perm)
                for fb in forbidden:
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

        # Extract concrete candidate
        lut_defs: List[Dict[str, object]] = []
        for j in range(r):
            num_src = 1 + n + j
            chosen_srcs: List[int] = []
            for s_idx in range(max_fanin):
                picked = next(a for a in range(num_src) if sel[j][s_idx][a] in model)
                chosen_srcs.append(picked)
            tt_val = 0
            for idx in range(1 << max_fanin):
                if tt[j][idx] in model:
                    tt_val |= 1 << idx
            # Compress unused CONST_0 pins (src == 0)
            used_positions = [s_idx for s_idx, src in enumerate(chosen_srcs) if src != 0]
            fanin_names: List[str] = []
            for s_idx in used_positions:
                src = chosen_srcs[s_idx]
                if src <= n:
                    fanin_names.append(self.X[src - 1])
                else:
                    fanin_names.append(f"__syn_{src - 1 - n}")
            # Project tt_val to used_positions (with CONST_0 pins fixed to 0)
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

    def _verify_candidate_in_miter(
        self, cand: Dict[str, object], miter_solver: Cadical195
    ) -> Tuple[bool, Set[int]]:
        """Encode candidate LUT network into a fresh miter copy and test any_diff == 1."""
        nv = self.miter_max_var + 1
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
            rv = self.rep_vars[om["y"]]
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

        with Cadical195(bootstrap_with=self.miter_clauses + extra_clauses) as vs:
            if vs.solve(assumptions=[self.any_diff]):
                return True, set(vs.get_model())
            return False, set()


def tt_to_blif_cubes(m: int, tt: int) -> List[Tuple[str, int]]:
    if tt == 0:
        return []
    if tt == (1 << (1 << m)) - 1:
        return [("-" * m, 1)]
    on_bits = bin(tt).count("1")
    off_bits = (1 << m) - on_bits
    val = 1 if on_bits <= off_bits else 0
    cubes: List[Tuple[str, int]] = []
    for idx in range(1 << m):
        b = (tt >> idx) & 1
        if b == val:
            pat = "".join("1" if ((idx >> j) & 1) else "0" for j in range(m))
            cubes.append((pat, val))
    return cubes


def write_blif_with_replacement(
    circ: BlifCircuit,
    remove_nodes: Set[str],
    new_luts: List[Dict[str, object]],
    out_mapping: List[Dict[str, object]],
    out_path: Path,
) -> None:
    """
    Create a valid BLIF replacing `remove_nodes` with `new_luts` + `out_mapping`.
    Any PO in out_mapping that became a wire/const gets a 0/1-input buffer LUT to preserve PO names,
    unless we splice directly into TFO.
    """
    # Build replacement map for non-PO internal wires, and buffer LUTs only for POs if needed
    po_set = set(circ.outputs)
    rename_map: Dict[str, str] = {}
    extra_nodes: Dict[str, LutNode] = {}

    for ld in new_luts:
        name = ld["name"]
        # Check if an output maps directly to this __syn_j
        mapped_ys = [om["y"] for om in out_mapping if om["kind"] == "lut" and om["src"] == name]
        if mapped_ys:
            # Prefer a PO name if any mapped_y is PO
            chosen = next((y for y in mapped_ys if y in po_set), mapped_ys[0])
            rename_map[name] = chosen
            for y in mapped_ys:
                if y != chosen:
                    if y in po_set:
                        extra_nodes[y] = LutNode(name=y, fanins=[chosen], cubes=[("1", 1)], tt=2)
                    else:
                        rename_map[y] = chosen
        else:
            rename_map[name] = name

    # First create LUT nodes for all new_luts with mapped names
    for ld in new_luts:
        node_name = rename_map[ld["name"]]
        fanins = [rename_map.get(fi, fi) for fi in ld["fanins"]]
        cubes = tt_to_blif_cubes(len(fanins), ld["tt"])
        extra_nodes[node_name] = LutNode(name=node_name, fanins=fanins, cubes=cubes, tt=ld["tt"])

    for om in out_mapping:
        y = om["y"]
        if om["kind"] == "wire":
            src = rename_map.get(om["src"], om["src"])
            if y in po_set:
                extra_nodes[y] = LutNode(name=y, fanins=[src], cubes=[("1", 1)], tt=2)
            else:
                rename_map[y] = src
        elif om["kind"] == "const":
            if y in po_set:
                cubes = [("1", 1)] if False else ([("", 1)] if om["val"] == 1 else [])
                extra_nodes[y] = LutNode(name=y, fanins=[], cubes=cubes, tt=om["val"])
            else:
                # Internal const
                extra_nodes[y] = LutNode(name=y, fanins=[], cubes=([("", 1)] if om["val"] == 1 else []), tt=om["val"])

    new_nodes: Dict[str, LutNode] = {}
    for name in circ.topo_order:
        if name in remove_nodes:
            continue
        nd = circ.nodes[name]
        new_fis = [rename_map.get(fi, fi) for fi in nd.fanins]
        new_nodes[name] = LutNode(name=name, fanins=new_fis, cubes=nd.cubes, tt=nd.tt)
    for name, nd in extra_nodes.items():
        new_nodes[name] = nd

    # Re-create BlifCircuit to topologically sort
    new_circ = BlifCircuit(circ.model_name, circ.inputs, circ.outputs, new_nodes)
    lines: List[str] = [
        f".model {new_circ.model_name}",
        ".inputs " + " ".join(new_circ.inputs),
        ".outputs " + " ".join(new_circ.outputs),
    ]
    for name in new_circ.topo_order:
        nd = new_circ.nodes[name]
        lines.append(".names " + " ".join(nd.fanins + [nd.name]))
        for pat, val in nd.cubes:
            if pat:
                lines.append(f"{pat} {val}")
            else:
                lines.append(f"{val}")
    lines.append(".end")
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def run_abc_verify(blif_path: Path) -> Dict[str, object]:
    b_fwd = str(blif_path).replace("\\", "/")
    aig_fwd = str(AIG_PATH).replace("\\", "/")
    cmd = f'read {b_fwd}; print_stats; cec {aig_fwd} {b_fwd}'
    proc = subprocess.run([str(ABC_EXE), "-c", cmd], capture_output=True, text=True, check=False)
    return {
        "returncode": proc.returncode,
        "command": f"{ABC_EXE} -c \"{cmd}\"",
        "stdout": proc.stdout,
        "stderr": proc.stderr,
        "equivalent": "Networks are equivalent" in proc.stdout,
    }


def self_test_cegar() -> bool:
    """Verify ExactCegarSynthesizer finds a known 2->1 collapse on a synthetic circuit."""
    # Toy circuit: a,b,c -> x = a & b, y = x & c (2 LUTs -> 1 LUT a&b&c)
    nodes = {
        "x": LutNode("x", ["a", "b"], [("11", 1)], 0b1000),
        "po": LutNode("po", ["x", "c"], [("11", 1)], 0b1000),
    }
    toy = BlifCircuit("toy", ["a", "b", "c"], ["po"], nodes)
    ctx = CircuitSatContext(toy)
    assert ctx.verify_cnf_vs_sim(20)
    syn = ExactCegarSynthesizer(ctx, {"x", "po"})
    res = syn.synthesize(r=1, max_fanin=6, max_cegar_iters=20, time_limit_s=5.0)
    assert res["status"] == "FOUND_REPLACEMENT", f"Self-test failed: {res}"
    return True


def main() -> None:
    t_start = time.time()
    assert self_test_cegar(), "CEGAR self-test failed!"

    circ = BlifCircuit.parse(BLIF_PATH)
    ctx = CircuitSatContext(circ)
    assert ctx.verify_cnf_vs_sim(100), "CNF vs simulation verification failed!"

    underfilled = [n for n in circ.topo_order if len(circ.nodes[n].fanins) < 6]
    fanout1_nodes = [n for n in circ.topo_order if len(circ.nodes[n].fanouts) == 1 and n not in circ.outputs]

    # Map semantic aliases from priority structure
    # Identify M[1..31] nodes: 6-input nodes feeding on P[6], P[5]
    m_nodes: Dict[int, str] = {}
    for name, nd in circ.nodes.items():
        if len(nd.fanins) == 6 and set(nd.fanins[-2:]) == {"P[6]", "P[5]"}:
            # Find A[idx] where idx < 32
            a_low = [int(f[2:-1]) for f in nd.fanins if f.startswith("A[") and int(f[2:-1]) < 32]
            if len(a_low) == 1:
                m_nodes[a_low[0]] = name

    print(f"Parsed {len(circ.nodes)} LUTs; underfilled={underfilled}; fanout1_count={len(fanout1_nodes)}")
    print(f"Identified M[8]={m_nodes.get(8)}, M[16]={m_nodes.get(16)}, M[24]={m_nodes.get(24)}")

    report: Dict[str, object] = {
        "baseline_blif": str(BLIF_PATH),
        "baseline_lut_count": len(circ.nodes),
        "underfilled_luts": {n: circ.nodes[n].fanins for n in underfilled},
        "fanout1_nodes": fanout1_nodes,
        "m_special": {f"M[{k}]": m_nodes.get(k) for k in (8, 16, 24)},
        "node_dc_profiles": [],
        "single_node_support_reduction": [],
        "fanout1_collapse_tests": [],
        "valid_bit_f_absorption_tests": [],
        "targeted_cegar_windows": [],
        "exhaustive_3to2_windows": {},
        "best_candidate": None,
        "abc_verification": None,
    }

    best_found: Optional[Dict[str, object]] = None

    # ------------------------------------------------------------------
    # 1. Exact TFI-SDC + TFO-ODC profiles & 1-LUT support reduction on all 69 nodes
    # ------------------------------------------------------------------
    print("\n[Phase 1] Exact TFI-SDC & TFO-ODC profiling + 1-LUT support reduction (all 69 LUTs)...")
    for n in circ.topo_order:
        prof = ctx.profile_node_dcs(n)
        report["node_dc_profiles"].append(prof)
        nd = circ.nodes[n]
        # Test dropping any fanin (k -> k-1 inputs) or constant/wire
        pool = list(nd.fanins)
        red = ctx.check_1lut_window_candidates({n}, n, pool, max_inputs=max(0, len(pool) - 1))
        if red["status"] == "FOUND_1LUT":
            report["single_node_support_reduction"].append(red)
            print(f"  [SUPPORT REDUCTION] {n}: {len(nd.fanins)} -> {len(red['replacement_inputs'])} inputs: {red['replacement_inputs']}")
            if len(red["replacement_inputs"]) <= 1:
                best_found = {
                    "type": "node_wire_or_const",
                    "remove_nodes": [n],
                    "luts": [],
                    "outputs": [{"y": n, "kind": "const" if len(red["replacement_inputs"]) == 0 else "wire",
                                 "val": red["replacement_tt"] & 1,
                                 "src": red["replacement_inputs"][0] if red["replacement_inputs"] else None}],
                    "detail": red,
                }

    # Also test pairwise equivalence/complementarity of internal nodes (under exact DCs)
    print("\n[Phase 1b] Checking all internal node pairs for DC-equivalent merging...")
    internal_nodes = [n for n in circ.topo_order if n not in circ.outputs]
    # Quick simulation filter first (exact 128-bit + random 512 vectors)
    rng = random.Random(42)
    sim_sigs: Dict[str, List[int]] = {n: [] for n in internal_nodes}
    for t_i in range(512):
        if t_i < 128:
            pv = {pi: (1 if i == t_i else 0) for i, pi in enumerate(circ.inputs)}
        elif t_i < 256:
            pv = {pi: (1 if rng.random() < 0.04 else 0) for pi in circ.inputs}
        else:
            pv = {pi: rng.randint(0, 1) for pi in circ.inputs}
        sv = circ.simulate(pv)
        for n in internal_nodes:
            sim_sigs[n].append(sv[n])

    # Any pair that differs on <= 15% of sim vectors is tested with exact 2-copy miter
    pair_merge_candidates = 0
    for i_idx, u in enumerate(internal_nodes):
        for v in internal_nodes[i_idx + 1:]:
            # Test if {u, v} can replace u by a wire to v (or v by wire to u) via 1-LUT check on {u} with pool=[v]
            diffs = sum(1 for a, b in zip(sim_sigs[u], sim_sigs[v]) if a != b)
            sames = 512 - diffs
            if diffs < 32 or sames < 32:
                pair_merge_candidates += 1
                res_u = ctx.check_1lut_window_candidates({u}, u, [v], max_inputs=1)
                if res_u["status"] == "FOUND_1LUT":
                    print(f"  [EQUIV/DC MERGE FOUND] {u} <- f({v})")
                    best_found = {
                        "type": "dc_equiv_merge",
                        "remove_nodes": [u],
                        "luts": [],
                        "outputs": [{"y": u, "kind": "wire", "src": v}],
                        "detail": res_u,
                    }
    report["dc_equiv_pair_candidates_checked"] = pair_merge_candidates

    # ------------------------------------------------------------------
    # 2. Fanout-1 Collapse Tests (k=2 -> 1 LUT-6)
    # ------------------------------------------------------------------
    print(f"\n[Phase 2] Testing all {len(fanout1_nodes)} fanout-1 edges for exact 2->1 LUT-6 collapse...")
    for u in fanout1_nodes:
        v = circ.nodes[u].fanouts[0]
        W = {u, v}
        X, Y, _ = ctx.window_interface(W)
        res = ctx.check_1lut_window_candidates(W, v, X, max_inputs=6)
        res["u"] = u
        res["v"] = v
        res["X_size"] = len(X)
        report["fanout1_collapse_tests"].append(res)
        if res["status"] == "FOUND_1LUT":
            print(f"  [2->1 COLLAPSE FOUND] {u} -> {v} into 1 LUT over {res['replacement_inputs']}")
            if best_found is None:
                best_found = {
                    "type": "fanout1_2to1",
                    "remove_nodes": sorted(W),
                    "luts": [{"name": "__syn_0", "fanins": res["replacement_inputs"], "tt": res["replacement_tt"]}],
                    "outputs": [{"y": v, "kind": "lut", "src": "__syn_0"}],
                    "detail": res,
                }
        else:
            if u in (m_nodes.get(8), m_nodes.get(16), m_nodes.get(24), "new_F_hi", "new_new_n142", "new_new_n185"):
                print(f"  [2->1 UNSAT] {u} -> {v} (|X|={len(X)}, tested {res['tested_subsets']} subsets)")

    # ------------------------------------------------------------------
    # 3. Valid-bit F & new_F_hi Absorption Tests
    # ------------------------------------------------------------------
    print("\n[Phase 3] Testing valid-bit F & new_F_hi absorption into spare pins / alternative cuts...")
    f_candidate_pools = [
        ("F_over_POs_plus_A0", ["A[0]", "P[0]", "P[1]", "P[2]", "P[3]", "P[4]", "P[5]", "P[6]"]),
        (
            "F_over_POs_plus_stage12_34",
            [
                "A[0]", "P[0]", "P[1]", "P[2]", "P[3]", "P[4]", "P[5]", "P[6]",
                "new_new_n142", "new_new_n148", "new_new_n154",
                "new_new_n166", "new_new_n176", "new_new_n182", "new_new_n185",
            ],
        ),
        (
            "F_over_stage5_plus_hi",
            [
                "A[0]", "P[3]", "P[4]", "P[5]", "P[6]",
                "new_new_n188", "new_new_n190", "new_new_n192", "new_new_n194",
                "new_new_n197", "new_new_n199", "new_new_n201",
            ],
        ),
    ]
    for label, pool in f_candidate_pools:
        res = ctx.check_1lut_window_candidates({"new_F_hi", "F"}, "F", pool, max_inputs=6)
        res["label"] = label
        report["valid_bit_f_absorption_tests"].append(res)
        print(f"  [{label}] -> {res['status']} (tested {res['tested_subsets']} 6-subsets)")
        if res["status"] == "FOUND_1LUT" and best_found is None:
            best_found = {
                "type": "valid_bit_F_1lut",
                "remove_nodes": ["new_F_hi", "F"],
                "luts": [{"name": "__syn_0", "fanins": res["replacement_inputs"], "tt": res["replacement_tt"]}],
                "outputs": [{"y": "F", "kind": "lut", "src": "__syn_0"}],
                "detail": res,
            }

    # Test absorbing new_F_hi/F by restructuring multi-node windows containing underfilled LUTs + internal nodes
    absorption_windows = [
        ("new_F_hi + F + P[3] + n185", {"new_F_hi", "F", "P[3]", "new_new_n185"}),
        ("new_F_hi + F + P[2] + P[1] + P[0]", {"new_F_hi", "F", "P[2]", "P[1]", "P[0]"}),
        ("new_F_hi + F + P[6] + P[5]", {"new_F_hi", "F", "P[6]", "P[5]"}),
        ("new_F_hi + F + P[4] + P[3]", {"new_F_hi", "F", "P[4]", "P[3]"}),
        ("new_F_hi + P[3] + new_new_n185", {"new_F_hi", "P[3]", "new_new_n185"}),
        ("new_F_hi + P[6] + P[5] + n148 + n154", {"new_F_hi", "P[6]", "P[5]", "new_new_n148", "new_new_n154"}),
        ("F + P[2] + P[1] + P[0] + n188 + n197 + n201 + n199",
         {"F", "P[2]", "P[1]", "P[0]", "new_new_n188", "new_new_n197", "new_new_n201", "new_new_n199"}),
    ]

    # ------------------------------------------------------------------
    # 4. Targeted Cross-Stage & Underfilled LUT Windows (Exact CEGAR k -> k-1)
    # ------------------------------------------------------------------
    print("\n[Phase 4] Running Exact CEGAR (k -> k-1) on targeted underfilled & cross-stage cones...")
    targeted_windows = absorption_windows + [
        # Underfilled LUT P[6] & Stage 1+2
        ("Stage1+2: P[6] + n148 + n154", {"P[6]", "new_new_n148", "new_new_n154"}),
        ("Stage1+2: P[6] + P[5] + n142 + n148 + n154", {"P[6]", "P[5]", "new_new_n142", "new_new_n148", "new_new_n154"}),
        ("Stage1+2: n137..141 + n142 (P5 low block)", {"new_new_n137", "new_new_n138", "new_new_n139", "new_new_n140", "new_new_n141", "new_new_n142"}),
        # Stage 3+4 & underfilled P[3]
        ("Stage3+4: n185 + P[3]", {"new_new_n185", "P[3]"}),
        ("Stage3+4: n166 + n182 + P[4]", {"new_new_n166", "new_new_n182", "P[4]"}),
        ("Stage3+4: n176 + n182 + n185", {"new_new_n176", "new_new_n182", "new_new_n185"}),
        ("Stage3+4: n166 + n185 + P[3]", {"new_new_n166", "new_new_n185", "P[3]"}),
        ("Stage3+4: n166 + n176 + n182 + P[4] + n185 + P[3]", {"new_new_n166", "new_new_n176", "new_new_n182", "P[4]", "new_new_n185", "P[3]"}),
        # Fanout-1 M[8], M[16], M[24] cones
        ("M[8]+n176+n185", {m_nodes[8], "new_new_n176", "new_new_n185"}),
        ("M[16]+n182+P[4]", {m_nodes[16], "new_new_n182", "P[4]"}),
        ("M[24]+n166+P[4]", {m_nodes[24], "new_new_n166", "P[4]"}),
        ("M[24]+n166+P[3]", {m_nodes[24], "new_new_n166", "P[3]"}),
        # Stage 5+6 & underfilled P[2]
        ("Stage6: P[2] + P[1]", {"P[2]", "P[1]"}),
        ("Stage6: P[2] + P[0]", {"P[2]", "P[0]"}),
        ("Stage6: P[2] + P[1] + P[0]", {"P[2]", "P[1]", "P[0]"}),
        ("Stage5+6: n188 + n197 + n201 + n199 + P[2]", {"new_new_n188", "new_new_n197", "new_new_n201", "new_new_n199", "P[2]"}),
        ("Stage5+6: n192 + n194 + n197 + n199 + P[2] + P[1] + P[0]",
         {"new_new_n192", "new_new_n194", "new_new_n197", "new_new_n199", "P[2]", "P[1]", "P[0]"}),
        ("Stage5+6: P[2] + P[1] + P[0] + new_F_hi + F", {"P[2]", "P[1]", "P[0]", "new_F_hi", "F"}),
        # Cross-stage Stage 3+4+5 (n185 + P[3] + M8 mux)
        ("Stage3+4+5: n185 + P[3] + n188", {"new_new_n185", "P[3]", "new_new_n188"}),
        ("Stage3+4+5: P[4] + P[3] + n188", {"P[4]", "P[3]", "new_new_n188"}),
        ("Stage3+4+5: n166 + P[4] + P[3] + n199", {"new_new_n166", "P[4]", "P[3]", "new_new_n199"}),
    ]

    for label, W in targeted_windows:
        k = len(W)
        X, Y, _ = ctx.window_interface(W)
        t_limit = 18.0 if (len(X) <= 14 and k <= 5) else 8.0
        syn = ExactCegarSynthesizer(ctx, W)
        res = syn.synthesize(r=k - 1, max_fanin=6, max_cegar_iters=220, time_limit_s=t_limit)
        res["label"] = label
        res["k"] = k
        res["X"] = X
        res["Y"] = Y
        report["targeted_cegar_windows"].append(res)
        print(f"  [{label}] ({k}->{k-1}, |X|={len(X)}, |Y|={len(Y)}) => {res['status']} in {res['elapsed_s']}s (cex={res['num_cex']})")
        if res["status"] == "FOUND_REPLACEMENT" and best_found is None:
            best_found = {
                "type": "targeted_cegar",
                "remove_nodes": sorted(W),
                "luts": res["candidate"]["luts"],
                "outputs": res["candidate"]["outputs"],
                "detail": res,
            }

    # ------------------------------------------------------------------
    # 5. Exhaustive Connected 3-Node Windows (|X| <= 11, |Y| <= 2) -> 2 LUT-6s
    # ------------------------------------------------------------------
    print("\n[Phase 5] Enumerating all connected 3-node windows with |X| <= 11, |Y| <= 2 for exact 3->2 collapse...")
    seen_3: Set[frozenset[str]] = set()
    w3_candidates: List[Set[str]] = []
    for u in circ.topo_order:
        neighbors = set(fi for fi in circ.nodes[u].fanins if fi in circ.nodes) | set(circ.nodes[u].fanouts)
        for v in neighbors:
            nb2 = neighbors | set(fi for fi in circ.nodes[v].fanins if fi in circ.nodes) | set(circ.nodes[v].fanouts)
            for w in nb2:
                if w in (u, v):
                    continue
                fs = frozenset((u, v, w))
                if fs in seen_3:
                    continue
                seen_3.add(fs)
                W = set(fs)
                X, Y, Z = ctx.window_interface(W)
                if len(X) <= 11 and len(Y) <= 2 and not (set(X) & set(Z)):
                    w3_candidates.append(W)

    print(f"  Found {len(w3_candidates)} connected 3-node windows matching |X|<=11, |Y|<=2.")
    exh_stats = {"total_windows": len(w3_candidates), "unsat_proven": 0, "found": 0, "timeout_or_other": 0, "details": []}
    for idx_w, W in enumerate(w3_candidates):
        if best_found is not None:
            break
        syn = ExactCegarSynthesizer(ctx, W)
        res = syn.synthesize(r=2, max_fanin=6, max_cegar_iters=200, time_limit_s=10.0)
        if res["status"] == "UNSAT_PROVEN":
            exh_stats["unsat_proven"] += 1
        elif res["status"] == "FOUND_REPLACEMENT":
            exh_stats["found"] += 1
            exh_stats["details"].append({"window": sorted(W), "res": res})
            best_found = {
                "type": "exhaustive_3to2",
                "remove_nodes": sorted(W),
                "luts": res["candidate"]["luts"],
                "outputs": res["candidate"]["outputs"],
                "detail": res,
            }
            print(f"  [3->2 FOUND] {sorted(W)}")
        else:
            exh_stats["timeout_or_other"] += 1
            exh_stats["details"].append({"window": sorted(W), "status": res["status"], "X_size": res["n"]})

    report["exhaustive_3to2_windows"] = exh_stats
    print(
        f"  Exhaustive 3->2 summary: {exh_stats['unsat_proven']} UNSAT_PROVEN, "
        f"{exh_stats['found']} FOUND, {exh_stats['timeout_or_other']} timeout/other."
    )

    # ------------------------------------------------------------------
    # 6. If any <= 68 candidate was found, emit BLIF and verify with abc.exe
    # ------------------------------------------------------------------
    if best_found is not None:
        print(f"\n[Phase 6] Writing <=68 LUT candidate to {BEST_BLIF_PATH} and running abc.exe verification...")
        write_blif_with_replacement(
            circ,
            set(best_found["remove_nodes"]),
            best_found["luts"],
            best_found["outputs"],
            BEST_BLIF_PATH,
        )
        abc_res = run_abc_verify(BEST_BLIF_PATH)
        report["best_candidate"] = best_found
        report["abc_verification"] = abc_res
        print(abc_res["stdout"])
    else:
        print("\n[Phase 6] No <= 68 LUT-6 replacement found across all tested windows.")

    report["total_elapsed_s"] = round(time.time() - t_start, 3)
    RESULT_JSON_PATH.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Saved JSON report to {RESULT_JSON_PATH} ({report['total_elapsed_s']}s)")


if __name__ == "__main__":
    main()
