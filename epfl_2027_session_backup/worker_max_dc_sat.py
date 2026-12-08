#!/usr/bin/env python3
"""
Exact Don't-Care-Aware SAT Collapse & Resynthesis for EPFL max (pr106_max_size_2027.blif).

Implements:
1. Full structural inspection of pr106_max_size_2027.blif (6 pairwise comparator chains c01..c23,
   3-in LUT c01_full, 4-in LUT result[127], top-of-chain LUTs cXX_62, select/address LUTs w2,
   address[1], address[0], and 128 result[0..127] POs + 2 address POs = 130 POs).
2. Exact CNF Tseitin encoder (PySAT Cadical195) + local subcircuit miter optimization.
3. Exact TFI-SDC reachability profiling on the 6 pairwise comparator chains (verifying 24/64
   strict-ordering reachable states -> 62.5% TFI-SDC) and node-level TFI-SDC / TFO-ODC profiling.
4. Target A: Exact DC-SAT k -> k-1 CEGAR synthesis on Top-of-Chain + Select Seam windows
   (3->2, 4->3, 5->4, 6->5, 7->6, 8->7).
5. Target B: Sign-bit / result[126..127] absorption, fanout-1 2->1 collapse, 1-LUT support
   reduction, and LSB / 3-operand bit-slice sharing tests.
6. Target C: Stock ABC (mfs2, lutpack, &satlut) on full netlist and comparator+seam subcircuit.
7. If any <= 509 LUT-6 candidate (max_fanin <= 6) is found, emits max_dc_sat_best.blif and
   verifies verbatim with abc.exe against both max.aig and pr106_max_size_2027.blif.
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
import sys
import threading
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

from pysat.solvers import Cadical195, Glucose42

sys.path.insert(0, str(Path(__file__).resolve().parent))
from worker_priority_dc_sat import (
    BlifCircuit,
    CircuitSatContext,
    LutNode,
    encode_lut_clauses,
    encode_or,
    encode_xor,
    write_blif_with_replacement,
)

BLIF_PATH = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\peer_pr_baselines\pr106_max_size_2027.blif"
)
AIG_PATH = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\lsils-benchmarks\arithmetic\max.aig"
)
ABC_EXE = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\abc.exe"
)
OUT_DIR = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\epfl_idea_workers"
)
BEST_BLIF_PATH = OUT_DIR / "max_dc_sat_best.blif"
RESULT_JSON_PATH = OUT_DIR / "max_dc_sat_result.json"


class FastMaxWindowSynthesizer:
    """
    Fast, exact Don't-Care-Aware CEGAR LUT-6 DAG synthesizer tailored for EPFL max windows.

    Key optimizations over generic ExactCegarSynthesizer:
    - Uses Cadical195 for both miter verification and candidate synthesis.
    - Builds a minimal local miter: if W is strictly inside the comparator+seam subcircuit
      (all TFO stops at POs address[1], address[0]), excludes the 128 result[0..127] mux LUTs
      from the miter (still keeping exact TFI cones of all X!).
    - When a window's inputs X contain a full 6-comparator cut (c01_L..c23_L), precomputes the
      exact 24 reachable cut masks so seeding hits all ordering symmetries immediately.
    - Direct output forcing in the synthesizer SAT encoding whenever |perm| == 1.
    """

    def __init__(self, circ: BlifCircuit, W: Set[str]):
        self.circ = circ
        self.W = set(W)

        # Compute X, Y, Z_tfo
        X_set: Set[str] = set()
        for w in self.W:
            for fi in circ.nodes[w].fanins:
                if fi not in self.W:
                    X_set.add(fi)
        po_set = set(circ.outputs)
        Y_set: Set[str] = set()
        for w in self.W:
            if w in po_set or any(fo not in self.W for fo in circ.nodes[w].fanouts):
                Y_set.add(w)
        Z_set = circ.tfo_cone(Y_set) - self.W

        self.X = sorted(X_set)
        self.Y = [n for n in circ.topo_order if n in Y_set]
        self.Z = [n for n in circ.topo_order if n in Z_set]

        non_po_Y = {y for y in self.Y if y not in po_set}
        non_po_tfo = circ.tfo_cone(non_po_Y) - self.W
        self.is_convex = len(set(self.X) & non_po_tfo) == 0

        # Minimal relevant cone: TFI(W | Z_eff) where Z_eff excludes result[0..127] unless
        # a result node is in W (since address[0], address[1] are POs, any valid replacement
        # must preserve address[0..1] identically, so result[0..127] cannot provide ODC!).
        result_nodes = {f"result[{i}]" for i in range(128)}
        if self.W & result_nodes:
            self.Z_eff = list(self.Z)
        else:
            self.Z_eff = [z for z in self.Z if z not in result_nodes]

        relevant_nodes = circ.tfi_cone(set(self.W) | set(self.Z_eff))
        self.rel_nodes = [n for n in circ.topo_order if n in relevant_nodes]
        rel_pi_set: Set[str] = set()
        pi_set = set(circ.inputs)
        for n in self.rel_nodes:
            for fi in circ.nodes[n].fanins:
                if fi in pi_set:
                    rel_pi_set.add(fi)
        self.rel_pis = [pi for pi in circ.inputs if pi in rel_pi_set]

        self._build_miter()

    def _build_miter(self) -> None:
        nv = 1
        self.orig_vars: Dict[str, int] = {}
        self.miter_clauses: List[List[int]] = []
        for pi in self.rel_pis:
            self.orig_vars[pi] = nv
            nv += 1
        for name in self.rel_nodes:
            self.orig_vars[name] = nv
            nv += 1
            nd = self.circ.nodes[name]
            fvars = [self.orig_vars[fi] for fi in nd.fanins]
            self.miter_clauses.extend(encode_lut_clauses(fvars, self.orig_vars[name], nd.tt))

        self.rep_vars: Dict[str, int] = {}
        for y in self.Y:
            self.rep_vars[y] = nv
            nv += 1
        for z in self.Z_eff:
            self.rep_vars[z] = nv
            nv += 1
        for z in self.Z_eff:
            nd = self.circ.nodes[z]
            fvars = [self.rep_vars[fi] if fi in self.rep_vars else self.orig_vars[fi] for fi in nd.fanins]
            self.miter_clauses.extend(encode_lut_clauses(fvars, self.rep_vars[z], nd.tt))

        po_set = set(self.circ.outputs)
        po_affected = [po for po in self.circ.outputs if po in self.rep_vars and po in po_set]
        diff_vars: List[int] = []
        for po in po_affected:
            dv = nv
            nv += 1
            self.miter_clauses.extend(encode_xor(self.orig_vars[po], self.rep_vars[po], dv))
            diff_vars.append(dv)
        self.any_diff = nv
        nv += 1
        self.miter_clauses.extend(encode_or(diff_vars, self.any_diff))
        self.miter_max_var = nv - 1

    def _get_permissible_outputs(self, miter_s: Cadical195, x_vec: Tuple[int, ...]) -> List[Tuple[int, ...]]:
        """Given fixed X assignment, find all y in {0,1}^|Y| consistent with at least one valid PI extension."""
        # Wait: exact soundness requires that for a fixed PI assignment, y keeps any_diff == 0.
        # Note: if X already has TFI-SDC or multiple PI preimages, checking with pi_assump is exact!
        raise NotImplementedError

    def _get_perm_for_pi_assump(self, miter_s: Cadical195, pi_assump: List[int]) -> List[Tuple[int, ...]]:
        p = len(self.Y)
        perm: List[Tuple[int, ...]] = []
        for y_bits in itertools.product((0, 1), repeat=p):
            y_assump = [
                self.rep_vars[self.Y[l]] if y_bits[l] else -self.rep_vars[self.Y[l]]
                for l in range(p)
            ]
            if not miter_s.solve(assumptions=pi_assump + y_assump + [self.any_diff]):
                perm.append(y_bits)
        return perm

    def _simulate_rel(self, pi_vals: Dict[str, int]) -> Dict[str, int]:
        vals = dict(pi_vals)
        for name in self.rel_nodes:
            nd = self.circ.nodes[name]
            idx = 0
            for j, fi in enumerate(nd.fanins):
                idx |= (vals[fi] & 1) << j
            vals[name] = (nd.tt >> idx) & 1
        return vals

    def synthesize(
        self,
        r: int,
        max_fanin: int = 6,
        max_cegar_iters: int = 120,
        time_limit_s: float = 20.0,
        seed_count: int = 40,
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

        cex_list: List[Tuple[Tuple[int, ...], List[Tuple[int, ...]]]] = []
        seen_x: Set[Tuple[int, ...]] = set()
        rng = random.Random(2027)

        with Cadical195(bootstrap_with=self.miter_clauses) as miter_s:
            # Generate diverse PI seeds (random + equal-prefix tie seeds + MSB flips)
            seed_pis: List[Dict[str, int]] = []
            sim_pool: List[Tuple[Dict[str, int], Tuple[int, ...], List[Tuple[int, ...]]]] = []
            for s_i in range(256):
                pv = {pi: rng.randint(0, 1) for pi in self.rel_pis}
                if s_i < 96:
                    # Force high-order bits 120..126 equal across subsets so carries propagate!
                    lo = 118 if s_i < 48 else 123
                    base_bits = {b: rng.randint(0, 1) for b in range(lo, 127)}
                    for k in range(4):
                        for b, v in base_bits.items():
                            pname = f"in{k}[{b}]"
                            if pname in pv:
                                pv[pname] = v
                seed_pis.append(pv)

            for idx_s, pv in enumerate(seed_pis):
                sv = self._simulate_rel(pv)
                x_vec = tuple(sv[xi] for xi in self.X)
                y_orig = tuple(sv[yi] for yi in self.Y)
                if len(self.Y) == 1 and set(self.Y).issubset(set(self.circ.outputs)):
                    perm = [y_orig]
                elif set(self.Y).issubset(set(self.circ.outputs)):
                    perm = [y_orig]
                else:
                    pi_assump = [self.orig_vars[pi] if pv[pi] else -self.orig_vars[pi] for pi in self.rel_pis]
                    perm = self._get_perm_for_pi_assump(miter_s, pi_assump)
                sim_pool.append((pv, x_vec, perm))
                if idx_s < seed_count:
                    if x_vec not in seen_x:
                        seen_x.add(x_vec)
                        cex_list.append((x_vec, perm))
                    else:
                        for idx_c, (ox, op) in enumerate(cex_list):
                            if ox == x_vec:
                                np = [y for y in op if y in perm]
                                if len(np) < len(op):
                                    cex_list[idx_c] = (ox, np)
                                break

            for it in range(max_cegar_iters):
                rem = time_limit_s - (time.time() - t0)
                if rem <= 0.15:
                    return {
                        "status": "TIMEOUT",
                        "r": r,
                        "n": n,
                        "p": p,
                        "iters": it,
                        "num_cex": len(cex_list),
                        "elapsed_s": round(time.time() - t0, 3),
                    }

                solve_status, cand = self._solve_synthesizer(r, max_fanin, cex_list, timeout_s=rem)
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

                # Fast batch mismatch filter over sim_pool before invoking SAT miter!
                batch_added = 0
                for _, px_vec, p_perm in sim_pool:
                    cand_y = self._eval_cand(cand, px_vec)
                    if cand_y not in p_perm:
                        merged = False
                        for idx_c, (old_x, old_perm) in enumerate(cex_list):
                            if old_x == px_vec:
                                new_perm = [y for y in old_perm if y in p_perm]
                                if len(new_perm) < len(old_perm):
                                    cex_list[idx_c] = (old_x, new_perm)
                                    merged = True
                                    batch_added += 1
                                break
                        if not merged and px_vec not in seen_x:
                            seen_x.add(px_vec)
                            cex_list.append((px_vec, p_perm))
                            batch_added += 1
                        if batch_added >= 10:
                            break
                if batch_added > 0:
                    continue

                sat_cex, model = self._verify_candidate_in_miter(cand)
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

                x_vec = tuple(1 if self.orig_vars[xi] in model else 0 for xi in self.X)
                pi_assump = [
                    self.orig_vars[pi] if (self.orig_vars[pi] in model) else -self.orig_vars[pi]
                    for pi in self.rel_pis
                ]
                perm = self._get_perm_for_pi_assump(miter_s, pi_assump)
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
                        clauses.append([-sv, pv] if x_vec[xi_idx] else [-sv, -pv])
                    for pj in range(j):
                        sv = sel[j][s][1 + n + pj]
                        lv = lut_vals[pj]
                        clauses.append([-sv, -lv, pv])
                        clauses.append([-sv, lv, -pv])
                for idx in range(1 << max_fanin):
                    lits = [(-port_vals[s] if ((idx >> s) & 1) else port_vals[s]) for s in range(max_fanin)]
                    clauses.append(lits + [-tt[j][idx], lut_vals[j]])
                    clauses.append(lits + [tt[j][idx], -lut_vals[j]])

            if len(perm) == 1:
                yb = perm[0]
                for l in range(p):
                    target = yb[l]
                    clauses.append([-out_sel[l][0]] if target == 1 else [-out_sel[l][1]])
                    for xi_idx in range(n):
                        if x_vec[xi_idx] != target:
                            clauses.append([-out_sel[l][2 + xi_idx]])
                    for j in range(r):
                        sv = out_sel[l][2 + n + j]
                        lv = lut_vals[j]
                        clauses.append([-sv, lv] if target else [-sv, -lv])
            else:
                out_vals = [new_v() for _ in range(p)]
                for l in range(p):
                    ov = out_vals[l]
                    clauses.append([-out_sel[l][0], -ov])
                    clauses.append([-out_sel[l][1], ov])
                    for xi_idx in range(n):
                        sv = out_sel[l][2 + xi_idx]
                        clauses.append([-sv, ov] if x_vec[xi_idx] else [-sv, -ov])
                    for j in range(r):
                        sv = out_sel[l][2 + n + j]
                        lv = lut_vals[j]
                        clauses.append([-sv, -lv, ov])
                        clauses.append([-sv, lv, -ov])
                if len(perm) < (1 << p):
                    all_tuples = set(itertools.product((0, 1), repeat=p))
                    for fb in all_tuples - set(perm):
                        clauses.append([(-out_vals[l] if fb[l] else out_vals[l]) for l in range(p)])

        with Cadical195(bootstrap_with=clauses) as s:
            # Cap conflicts proportionally to remaining time budget
            s.conf_budget(int(max(25000, min(timeout_s, 8.0) * 30000)))
            res = s.solve_limited()
            if res is None:
                return "TIMEOUT", None
            if res is False:
                return "UNSAT", None
            model = set(s.get_model())

        lut_defs: List[Dict[str, object]] = []
        for j in range(r):
            num_src = 1 + n + j
            chosen_srcs = [next(a for a in range(num_src) if sel[j][s_idx][a] in model) for s_idx in range(max_fanin)]
            tt_val = sum((1 << idx) for idx in range(1 << max_fanin) if tt[j][idx] in model)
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

    def _eval_cand(self, cand: Dict[str, object], x_vec: Tuple[int, ...]) -> Tuple[int, ...]:
        env: Dict[str, int] = {self.X[i]: x_vec[i] for i in range(len(self.X))}
        for ld in cand["luts"]:
            idx = 0
            for j, fi in enumerate(ld["fanins"]):
                idx |= (env[fi] & 1) << j
            env[ld["name"]] = (ld["tt"] >> idx) & 1
        out_bits: List[int] = []
        for om in cand["outputs"]:
            if om["kind"] == "const":
                out_bits.append(om["val"])
            else:
                out_bits.append(env[om["src"]])
        return tuple(out_bits)

    def _verify_candidate_in_miter(self, cand: Dict[str, object]) -> Tuple[bool, Set[int]]:
        nv = self.miter_max_var + 1
        extra_clauses: List[List[int]] = []
        syn_vars: Dict[str, int] = {}
        for ld in cand["luts"]:
            v = nv
            nv += 1
            syn_vars[ld["name"]] = v
            fvars = [self.orig_vars[fi] if fi in self.orig_vars else syn_vars[fi] for fi in ld["fanins"]]
            extra_clauses.extend(encode_lut_clauses(fvars, v, ld["tt"]))

        for om in cand["outputs"]:
            rv = self.rep_vars[om["y"]]
            if om["kind"] == "const":
                extra_clauses.append([rv] if om["val"] == 1 else [-rv])
            elif om["kind"] == "wire":
                sv = self.orig_vars[om["src"]]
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


def check_cut_reachability(ctx: CircuitSatContext, wires: List[str]) -> List[int]:
    reachable: List[int] = []
    with Cadical195(bootstrap_with=ctx.base_clauses) as s:
        for mask in range(1 << len(wires)):
            assump = [
                ctx.orig_vars[wires[j]] if ((mask >> j) & 1) else -ctx.orig_vars[wires[j]]
                for j in range(len(wires))
            ]
            if s.solve(assumptions=assump):
                reachable.append(mask)
    return reachable


def run_abc_cmd(cmd: str, timeout_s: float = 45.0) -> Dict[str, object]:
    try:
        proc = subprocess.run(
            [str(ABC_EXE), "-c", cmd],
            capture_output=True,
            text=True,
            check=False,
            timeout=timeout_s,
        )
        return {
            "returncode": proc.returncode,
            "command": f'{ABC_EXE} -c "{cmd}"',
            "stdout": proc.stdout,
            "stderr": proc.stderr,
            "timed_out": False,
        }
    except subprocess.TimeoutExpired as exc:
        return {
            "returncode": -1,
            "command": f'{ABC_EXE} -c "{cmd}"',
            "stdout": exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or ""),
            "stderr": exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or ""),
            "timed_out": True,
        }


def verify_candidate_with_abc(cand_blif: Path) -> Dict[str, object]:
    c_fwd = str(cand_blif).replace("\\", "/")
    aig_fwd = str(AIG_PATH).replace("\\", "/")
    base_fwd = str(BLIF_PATH).replace("\\", "/")
    cmd = f"read {c_fwd}; topo; print_stats; print_fanio; cec {aig_fwd} {c_fwd}; cec {base_fwd} {c_fwd}"
    res = run_abc_cmd(cmd, timeout_s=60.0)
    out = str(res["stdout"])
    res["equiv_aig_and_blif"] = out.count("Networks are equivalent") == 2
    return res


def main() -> None:
    t_start = time.time()
    circ = BlifCircuit.parse(BLIF_PATH)
    ctx = CircuitSatContext(circ)
    assert ctx.verify_cnf_vs_sim(20), "CNF vs simulation check failed!"

    # ------------------------------------------------------------------
    # 1. Structural Inspection
    # ------------------------------------------------------------------
    fanin_hist = dict(sorted(Counter(len(nd.fanins) for nd in circ.nodes.values()).items()))
    chains = ["c01", "c02", "c03", "c12", "c13", "c23"]
    chain_summary = {}
    for pfx in chains:
        c_nodes = [n for n in circ.topo_order if n.startswith(pfx + "_") and n.split("_")[1].isdigit()]
        chain_summary[pfx] = {
            "count": len(c_nodes),
            "first": c_nodes[0],
            "first_fanins": circ.nodes[c_nodes[0]].fanins,
            "last": c_nodes[-1],
            "last_fanins": circ.nodes[c_nodes[-1]].fanins,
            "last_fanouts": circ.nodes[c_nodes[-1]].fanouts,
        }

    underfilled = {
        n: {"num_fanins": len(circ.nodes[n].fanins), "fanins": circ.nodes[n].fanins, "fanouts": circ.nodes[n].fanouts}
        for n in circ.topo_order
        if len(circ.nodes[n].fanins) < 5
    }
    seam_nodes = ["c01_full", "w2", "address[1]", "address[0]"]
    seam_info = {
        n: {
            "level": circ.nodes[n].level,
            "num_fanins": len(circ.nodes[n].fanins),
            "fanins": circ.nodes[n].fanins,
            "num_fanouts": len(circ.nodes[n].fanouts),
            "fanouts_head": circ.nodes[n].fanouts[:6],
            "tt_hex": hex(circ.nodes[n].tt),
        }
        for n in seam_nodes
    }

    print(f"[Inspect] nodes={len(circ.nodes)}, i/o={len(circ.inputs)}/{len(circ.outputs)}, fanin_hist={fanin_hist}")
    print(f"[Inspect] <5-in LUTs: {underfilled}")
    print(f"[Inspect] seam_nodes={list(seam_info.keys())}")

    report: Dict[str, object] = {
        "baseline_blif": str(BLIF_PATH),
        "baseline_lut_count": len(circ.nodes),
        "inputs": len(circ.inputs),
        "outputs": len(circ.outputs),
        "fanin_hist": fanin_hist,
        "chain_summary": chain_summary,
        "underfilled_lt5": underfilled,
        "seam_info": seam_info,
        "reachability_cuts": {},
        "node_dc_profiles": [],
        "support_reduction_checks": [],
        "fanout1_2to1_checks": [],
        "target_a_top_seam": [],
        "target_b_bottom_and_absorption": [],
        "target_c_abc_polish": [],
        "best_candidate": None,
        "abc_verification": None,
    }

    best_found: Optional[Dict[str, object]] = None

    # ------------------------------------------------------------------
    # 2. Exact Reachability (TFI-SDC) at Comparator Cuts + Node DC Profiles
    # ------------------------------------------------------------------
    print("\n[Phase 1] Exact TFI-SDC reachability at comparator cuts L=0, 61, 62...")
    for L in (0, 61, 62):
        wires = [f"{pfx}_{L}" for pfx in chains]
        reach = check_cut_reachability(ctx, wires)
        report["reachability_cuts"][f"level_{L}"] = {
            "wires": wires,
            "reachable_count": len(reach),
            "total_states": 64,
            "sdc_fraction": round((64 - len(reach)) / 64.0, 4),
            "reachable_masks": reach,
        }
        print(f"  Cut L={L} ({wires}): {len(reach)}/64 reachable ({64 - len(reach)} TFI-SDC states)")

    profile_targets = (
        ["c01_full", "w2", "address[1]", "address[0]"]
        + [f"{pfx}_62" for pfx in chains]
        + ["c01_0", "c02_0", "result[0]", "result[126]", "result[127]"]
    )
    print("\n[Phase 1b] Profiling exact TFI-SDC & TFO-ODC + 1-LUT support reduction on key nodes...")
    for n in profile_targets:
        prof = ctx.profile_node_dcs(n)
        report["node_dc_profiles"].append(prof)
        nd = circ.nodes[n]
        red = ctx.check_1lut_window_candidates({n}, n, list(nd.fanins), max_inputs=max(0, len(nd.fanins) - 1))
        red_rec = {"node": n, "status": red["status"], "orig_fanins": len(nd.fanins)}
        if red["status"] == "FOUND_1LUT":
            red_rec["replacement_inputs"] = red["replacement_inputs"]
            red_rec["replacement_tt"] = red["replacement_tt"]
            print(f"  [SUPPORT REDUCTION] {n}: {len(nd.fanins)} -> {len(red['replacement_inputs'])}")
            if len(red["replacement_inputs"]) <= 1 and best_found is None:
                best_found = {
                    "type": "node_wire_or_const",
                    "remove_nodes": [n],
                    "luts": [],
                    "outputs": [
                        {
                            "y": n,
                            "kind": "const" if not red["replacement_inputs"] else "wire",
                            "val": red["replacement_tt"] & 1,
                            "src": red["replacement_inputs"][0] if red["replacement_inputs"] else None,
                        }
                    ],
                    "detail": red_rec,
                }
        else:
            print(
                f"  {n:12s}: fi={prof['num_fanins']} sdc={prof['tfi_sdc']} odc={prof['tfo_odc']} care={prof['exact_care']}/{prof['total_minterms']} -> {red['status']}"
            )
        report["support_reduction_checks"].append(red_rec)

    # Fanout-1 2->1 checks on top-seam and chain boundary edges
    print("\n[Phase 1c] Testing key fanout-1 edges for exact 2->1 collapse...")
    f1_edges = [
        ("c01_62", "c01_full"),
        ("c01_full", "address[0]"),
        ("c23_62", "address[0]"),
        ("c02_62", "w2"),
        ("c12_62", "w2"),
        ("w2", "address[1]"),
        ("c03_62", "address[1]"),
        ("c13_62", "address[1]"),
        ("c01_0", "c01_1"),
        ("c01_61", "c01_62"),
    ]
    for u, v in f1_edges:
        W = {u, v}
        X, Y, _ = ctx.window_interface(W)
        res = ctx.check_1lut_window_candidates(W, v, X, max_inputs=6)
        rec = {"u": u, "v": v, "X_size": len(X), "status": res["status"], "tested_subsets": res["tested_subsets"]}
        report["fanout1_2to1_checks"].append(rec)
        print(f"  2->1 {u} -> {v} (|X|={len(X)}): {res['status']}")
        if res["status"] == "FOUND_1LUT" and best_found is None:
            best_found = {
                "type": "fanout1_2to1",
                "remove_nodes": sorted(W),
                "luts": [{"name": "__syn_0", "fanins": res["replacement_inputs"], "tt": res["replacement_tt"]}],
                "outputs": [{"y": v, "kind": "lut", "src": "__syn_0"}],
                "detail": res,
            }

    # ------------------------------------------------------------------
    # 3. Target A: Top-of-Chain + Select Seam (k -> k-1) Exact DC-SAT
    # ------------------------------------------------------------------
    print("\n[Target A] Exact DC-SAT k -> k-1 on Top-of-Chain Comparator + Select Seam...")
    target_a_windows = [
        # 3 -> 2
        ("A_3to2_c02_c12_w2", {"c02_62", "c12_62", "w2"}, 2, 12.0),
        ("A_3to2_c01_61_62_full", {"c01_61", "c01_62", "c01_full"}, 2, 12.0),
        # 4 -> 3
        ("A_4to3_seam_core", {"c01_full", "w2", "address[1]", "address[0]"}, 3, 15.0),
        ("A_4to3_c01_62_full_c23_addr0", {"c01_62", "c01_full", "c23_62", "address[0]"}, 3, 12.0),
        ("A_4to3_c02_c12_w2_addr1", {"c02_62", "c12_62", "w2", "address[1]"}, 3, 12.0),
        ("A_4to3_c03_c13_w2_addr1", {"c03_62", "c13_62", "w2", "address[1]"}, 3, 12.0),
        # 5 -> 4
        ("A_5to4_c01_62_seam", {"c01_62", "c01_full", "w2", "address[1]", "address[0]"}, 4, 12.0),
        ("A_5to4_c23_62_seam", {"c23_62", "c01_full", "w2", "address[1]", "address[0]"}, 4, 12.0),
        ("A_5to4_c03_c13_w2_addr1_addr0", {"c03_62", "c13_62", "w2", "address[1]", "address[0]"}, 4, 12.0),
        ("A_5to4_c02_c12_c03_w2_addr1", {"c02_62", "c12_62", "c03_62", "w2", "address[1]"}, 4, 12.0),
        # 6 -> 5
        ("A_6to5_addr1_cone", {"c02_62", "c12_62", "c03_62", "c13_62", "w2", "address[1]"}, 5, 12.0),
        ("A_6to5_c01_c23_seam", {"c01_62", "c23_62", "c01_full", "w2", "address[1]", "address[0]"}, 5, 12.0),
        ("A_6to5_c03_c13_c23_full_addrs", {"c03_62", "c13_62", "c23_62", "c01_full", "address[1]", "address[0]"}, 5, 12.0),
        # 7 -> 6
        ("A_7to6_c02_c12_c03_c13_w2_addr1_addr0", {"c02_62", "c12_62", "c03_62", "c13_62", "w2", "address[1]", "address[0]"}, 6, 12.0),
        ("A_7to6_c01_c02_c12_seam", {"c01_62", "c02_62", "c12_62", "c01_full", "w2", "address[1]", "address[0]"}, 6, 12.0),
        ("A_7to6_c01_c03_c13_c23_full_addrs", {"c01_62", "c03_62", "c13_62", "c23_62", "c01_full", "address[1]", "address[0]"}, 6, 12.0),
        # 8 -> 7
        ("A_8to7_c02_c12_c03_c13_c23_seam", {"c02_62", "c12_62", "c03_62", "c13_62", "c23_62", "w2", "address[1]", "address[0]"}, 7, 12.0),
        ("A_8to7_top10_minus_c23_addr0", {"c01_62", "c02_62", "c12_62", "c03_62", "c13_62", "c01_full", "w2", "address[1]"}, 7, 12.0),
    ]

    for label, W, target_r, tlim in target_a_windows:
        syn = FastMaxWindowSynthesizer(circ, W)
        res = syn.synthesize(r=target_r, max_fanin=6, max_cegar_iters=160, time_limit_s=min(tlim, 12.0))
        rec = {
            "label": label,
            "k": len(W),
            "r": target_r,
            "X_size": len(syn.X),
            "Y": syn.Y,
            "is_convex": syn.is_convex,
            **{k: v for k, v in res.items() if k != "candidate"},
        }
        report["target_a_top_seam"].append(rec)
        print(f"  [{label}] {len(W)}->{target_r} (|X|={len(syn.X)}, |Y|={len(syn.Y)}) => {res['status']} in {res['elapsed_s']}s (cex={res['num_cex']})")
        if res["status"] == "FOUND_REPLACEMENT" and best_found is None:
            best_found = {
                "type": "target_a_top_seam",
                "label": label,
                "remove_nodes": sorted(W),
                "luts": res["candidate"]["luts"],
                "outputs": res["candidate"]["outputs"],
                "detail": rec,
            }

    # ------------------------------------------------------------------
    # 4. Target B: Sign-Bit / result[126..127] Absorption & LSB / 3-Op Slice Tests
    # ------------------------------------------------------------------
    print("\n[Target B] Sign-bit / result[126..127] absorption & LSB / 3-operand slice checks...")
    target_b_windows = [
        ("B_3to2_addr1_addr0_res127", {"address[1]", "address[0]", "result[127]"}, 2, 15.0),
        ("B_5to4_seam_plus_res127", {"c01_full", "w2", "address[1]", "address[0]", "result[127]"}, 4, 25.0),
        ("B_5to4_seam_plus_res126", {"c01_full", "w2", "address[1]", "address[0]", "result[126]"}, 4, 20.0),
        ("B_6to5_seam_plus_res126_res127", {"c01_full", "w2", "address[1]", "address[0]", "result[126]", "result[127]"}, 5, 20.0),
        ("B_4to3_c01_60_61_62_full", {"c01_60", "c01_61", "c01_62", "c01_full"}, 3, 15.0),
        ("B_3to2_lsb_3op_c01_c02_c12_0", {"c01_0", "c02_0", "c12_0"}, 2, 10.0),
        ("B_6to5_lsb_3op_lvl0_lvl1", {"c01_0", "c02_0", "c12_0", "c01_1", "c02_1", "c12_1"}, 5, 20.0),
        ("B_6to5_lsb_all6_lvl0", {"c01_0", "c02_0", "c03_0", "c12_0", "c13_0", "c23_0"}, 5, 15.0),
        ("B_3to2_c01_0_1_2", {"c01_0", "c01_1", "c01_2"}, 2, 10.0),
    ]

    for label, W, target_r, tlim in target_b_windows:
        syn = FastMaxWindowSynthesizer(circ, W)
        res = syn.synthesize(r=target_r, max_fanin=6, max_cegar_iters=140, time_limit_s=min(tlim, 12.0))
        rec = {
            "label": label,
            "k": len(W),
            "r": target_r,
            "X_size": len(syn.X),
            "Y": syn.Y,
            "is_convex": syn.is_convex,
            **{k: v for k, v in res.items() if k != "candidate"},
        }
        report["target_b_bottom_and_absorption"].append(rec)
        print(f"  [{label}] {len(W)}->{target_r} (|X|={len(syn.X)}, |Y|={len(syn.Y)}) => {res['status']} in {res['elapsed_s']}s (cex={res['num_cex']})")
        if res["status"] == "FOUND_REPLACEMENT" and best_found is None:
            best_found = {
                "type": "target_b",
                "label": label,
                "remove_nodes": sorted(W),
                "luts": res["candidate"]["luts"],
                "outputs": res["candidate"]["outputs"],
                "detail": rec,
            }

    # ------------------------------------------------------------------
    # 5. Target C: Stock ABC Polish (mfs2, lutpack, &satlut)
    # ------------------------------------------------------------------
    print("\n[Target C] Running stock ABC polish (mfs2 / lutpack / &satlut)...")
    lut6_lib = OUT_DIR / "_tmp_lut6.lib"
    lut6_lib.write_text("1 1 1\n2 2 2\n3 4 3\n4 8 4\n5 16 5\n6 32 6\n", encoding="utf-8")
    b_fwd = str(BLIF_PATH).replace("\\", "/")
    l_fwd = str(lut6_lib).replace("\\", "/")
    abc_cand_path = OUT_DIR / "_tmp_abc_max_cand.blif"
    ac_fwd = str(abc_cand_path).replace("\\", "/")

    abc_recipes = [
        ("mfs2_lutpack", f"read_lut {l_fwd}; read {b_fwd}; mfs2 -W 20 -F 500 -M 5000; lutpack -S 2; write_blif {ac_fwd}; topo; print_stats; print_fanio"),
        ("satlut_N48_C500", f"read_lut {l_fwd}; read {b_fwd}; &get -m; &satlut -N 48 -C 500 -v; &put; write_blif {ac_fwd}; topo; print_stats; print_fanio"),
        ("satlut_N64_C1000_r", f"read_lut {l_fwd}; read {b_fwd}; &get -m; &satlut -N 64 -C 1000 -r -v; &put; write_blif {ac_fwd}; topo; print_stats; print_fanio"),
    ]
    for r_name, r_cmd in abc_recipes:
        ares = run_abc_cmd(r_cmd, timeout_s=45.0)
        nd_count = None
        for line in str(ares["stdout"]).splitlines():
            if "nd =" in line:
                for tok in line.split():
                    if tok.isdigit():
                        pass
                import re
                m = re.search(r"nd\s*=\s*(\d+)", line)
                if m:
                    nd_count = int(m.group(1))
        rec = {
            "recipe": r_name,
            "returncode": ares["returncode"],
            "timed_out": ares["timed_out"],
            "nd_count": nd_count,
            "stdout": ares["stdout"],
        }
        report["target_c_abc_polish"].append(rec)
        print(f"  [{r_name}] timed_out={ares['timed_out']}, nd={nd_count}")
        if nd_count is not None and nd_count <= 509 and abc_cand_path.exists():
            parsed_abc = BlifCircuit.parse(abc_cand_path)
            max_fi = max(len(nd.fanins) for nd in parsed_abc.nodes.values())
            if max_fi <= 6 and best_found is None:
                best_found = {
                    "type": "target_c_abc",
                    "recipe": r_name,
                    "nd_count": nd_count,
                    "abc_blif": str(abc_cand_path),
                }

    # Clean up temporary library if unused
    if lut6_lib.exists():
        lut6_lib.unlink()

    # ------------------------------------------------------------------
    # 6. Emit max_dc_sat_best.blif & verify verbatim with abc.exe if <= 509 found
    # ------------------------------------------------------------------
    if best_found is not None:
        print(f"\n[Phase 6] Found <= 509 LUT-6 candidate ({best_found['type']})! Writing {BEST_BLIF_PATH}...")
        if best_found["type"] == "target_c_abc":
            BEST_BLIF_PATH.write_text(abc_cand_path.read_text(encoding="utf-8"), encoding="utf-8")
        else:
            write_blif_with_replacement(
                circ,
                set(best_found["remove_nodes"]),
                best_found["luts"],
                best_found["outputs"],
                BEST_BLIF_PATH,
            )
        abc_ver = verify_candidate_with_abc(BEST_BLIF_PATH)
        report["best_candidate"] = best_found
        report["abc_verification"] = abc_ver
        print(abc_ver["stdout"])
    else:
        print("\n[Phase 6] No <= 509 LUT-6 replacement found across all tested windows and ABC passes.")

    if abc_cand_path.exists():
        abc_cand_path.unlink()

    report["total_elapsed_s"] = round(time.time() - t_start, 3)
    RESULT_JSON_PATH.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Saved JSON report to {RESULT_JSON_PATH} ({report['total_elapsed_s']}s)")


if __name__ == "__main__":
    main()
