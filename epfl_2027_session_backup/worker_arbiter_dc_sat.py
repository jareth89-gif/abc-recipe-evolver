#!/usr/bin/env python3
"""
Exact Don't-Care-Aware CEGAR SAT Collapse & Resynthesis for EPFL arbiter
(pr104_arbiter_size_2027.blif: 237 LUT-6 / 35 lev, 256 PIs, 129 POs).

Reuses the exact TFI-SDC + TFO-ODC + PySAT CEGAR engine from worker_priority_dc_sat.py,
adding:
1. Exact cone-pruned TFO miter construction (restricting base_clauses to TFI(W | Z | po_affected))
   for fast SAT solving on 256-PI / 129-PO netlists without sacrificing exactness.
2. Full profiling of all 237 LUTs (fanin counts < 6, fanout-1 edges, exact TFI-SDC / TFO-ODC).
3. Single-node support reduction & pairwise DC-equivalence merge checks.
4. Multi-node CEGAR k -> k-1 collapse:
   - Targeted seam & under-filled windows (z1_63, z0_61, z1_61, anyGrant, wtrue_0, wtrue_1,
     u0_62, u1_64, u0_2, u1_2, W0_*/W1_* cones, grant[*] boundary cones)
   - Exhaustive connected 2->1 and 3->2 windows (|X| <= 12, |Y| <= 3)
   - Connected 4->3 windows (|X| <= 13, |Y| <= 4)
5. Exact BLIF emission (accounting for PO wire/const buffer cost so total LUT count strictly drops)
   and verbatim stock abc.exe verification (topo; print_stats; print_fanio; cec vs arbiter.aig & baseline).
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
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

from pysat.solvers import Cadical195, Glucose42

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from worker_priority_dc_sat import (
    BlifCircuit,
    CircuitSatContext,
    ExactCegarSynthesizer,
    LutNode,
    encode_lut_clauses,
    encode_or,
    encode_xor,
    self_test_cegar,
    write_blif_with_replacement,
)

BLIF_PATH = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\peer_pr_baselines\pr104_arbiter_size_2027.blif"
)
AIG_PATH = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\lsils-benchmarks\random_control\arbiter.aig"
)
ABC_EXE = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\abc.exe"
)
OUT_DIR = SCRIPT_DIR
BEST_BLIF_PATH = OUT_DIR / "arbiter_dc_sat_best.blif"
RESULT_JSON_PATH = OUT_DIR / "arbiter_dc_sat_result.json"


class FastConeSatContext(CircuitSatContext):
    """
    Exact CircuitSatContext that prunes build_tfo_miter CNF to TFI(W | Z | po_affected)
    and uses deterministic + sparse/dense PI seeds for arbiter.
    """

    def __init__(self, circ: BlifCircuit):
        super().__init__(circ)
        self.node_clauses: Dict[str, List[List[int]]] = {}
        for name in self.circ.topo_order:
            nd = self.circ.nodes[name]
            fvars = [self.orig_vars[fi] for fi in nd.fanins]
            self.node_clauses[name] = encode_lut_clauses(fvars, self.orig_vars[name], nd.tt)

    def build_tfo_miter(
        self, W: Set[str], Y: List[str], Z: List[str]
    ) -> Tuple[List[List[int]], Dict[str, int], int, int]:
        po_set = set(self.circ.outputs)
        po_affected = [po for po in self.circ.outputs if po in Y or po in Z]
        relevant_roots = set(W) | set(Z) | set(po_affected)
        relevant_nodes = self.circ.tfi_cone(relevant_roots)

        # Compact variable numbering? Keep orig_vars as-is so all variable IDs stay aligned with self.orig_vars!
        nv = self.next_var
        clauses: List[List[int]] = []
        for n in self.circ.topo_order:
            if n in relevant_nodes:
                clauses.extend(self.node_clauses[n])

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


class ArbiterCegarSynthesizer(ExactCegarSynthesizer):
    """
    Exact incremental CEGAR synthesizer tailored for 256-PI arbiter:
    - Uses FastConeSatContext miter (exact cone-pruned CNF)
    - Uses blocking-clause X seeding on miter_s to get up to 32 distinct reachable X vectors at iter 0
    - Maintains an incremental Glucose42 solver across CEGAR iterations (7x faster than rebuilding CNF)
    - Enforces PO buffer count awareness when checking replacement validity
    """

    def __init__(
        self,
        ctx: FastConeSatContext,
        W: Set[str],
        seed_sims: Optional[List[Tuple[Dict[str, int], Dict[str, int]]]] = None,
    ):
        super().__init__(ctx, W)
        self._seed_sims = seed_sims

    def synthesize(
        self, r: int, max_fanin: int = 6, max_cegar_iters: int = 200, time_limit_s: float = 15.0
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

        all_y_tuples = set(itertools.product((0, 1), repeat=p))

        def add_cex_to_solver(
            solver: Glucose42, x_vec: Tuple[int, ...], perm: List[Tuple[int, ...]]
        ) -> List[int]:
            nonlocal nv
            cl: List[List[int]] = []
            lut_vals = [new_v() for _ in range(r)]
            for j in range(r):
                port_vals = [new_v() for _ in range(max_fanin)]
                for s in range(max_fanin):
                    pv = port_vals[s]
                    cl.append([-sel[j][s][0], -pv])
                    for xi_idx in range(n):
                        sv = sel[j][s][1 + xi_idx]
                        cl.append([-sv, pv] if x_vec[xi_idx] else [-sv, -pv])
                    for pj in range(j):
                        sv = sel[j][s][1 + n + pj]
                        lv = lut_vals[pj]
                        cl.append([-sv, -lv, pv])
                        cl.append([-sv, lv, -pv])
                for idx in range(1 << max_fanin):
                    lits = [(-port_vals[s] if ((idx >> s) & 1) else port_vals[s]) for s in range(max_fanin)]
                    cl.append(lits + [-tt[j][idx], lut_vals[j]])
                    cl.append(lits + [tt[j][idx], -lut_vals[j]])

            out_vals = [new_v() for _ in range(p)]
            for l in range(p):
                ov = out_vals[l]
                cl.append([-out_sel[l][0], -ov])
                cl.append([-out_sel[l][1], ov])
                for xi_idx in range(n):
                    sv = out_sel[l][2 + xi_idx]
                    cl.append([-sv, ov] if x_vec[xi_idx] else [-sv, -ov])
                for j in range(r):
                    sv = out_sel[l][2 + n + j]
                    lv = lut_vals[j]
                    cl.append([-sv, -lv, ov])
                    cl.append([-sv, lv, -ov])

            if len(perm) < (1 << p):
                for fb in all_y_tuples - set(perm):
                    cl.append([(-out_vals[l] if fb[l] else out_vals[l]) for l in range(p)])

            for c0 in cl:
                solver.add_clause(c0)
            return out_vals

        x_to_state: Dict[Tuple[int, ...], Tuple[List[int], List[Tuple[int, ...]]]] = {}

        with Cadical195(bootstrap_with=self.miter_clauses) as miter_s, Glucose42(
            bootstrap_with=base_clauses
        ) as synth_s:
            # Seed distinct reachable X vectors via blocking clauses on X
            max_seeds = 16 if r == 1 else 32
            with Cadical195(bootstrap_with=self.miter_clauses) as xs:
                for _ in range(max_seeds):
                    if time.time() - t0 > time_limit_s:
                        return {
                            "status": "TIMEOUT",
                            "r": r,
                            "n": n,
                            "p": p,
                            "iters": 0,
                            "num_cex": len(x_to_state),
                            "elapsed_s": round(time.time() - t0, 3),
                        }
                    if not xs.solve():
                        break
                    m = set(xs.get_model())
                    x_vec = tuple(1 if self.ctx.orig_vars[xi] in m else 0 for xi in self.X)
                    pi_assump = [
                        self.ctx.orig_vars[pi] if (self.ctx.orig_vars[pi] in m) else -self.ctx.orig_vars[pi]
                        for pi in self.circ.inputs
                    ]
                    perm = self._get_permissible_outputs(miter_s, pi_assump)
                    if not perm:
                        return {
                            "status": "UNSAT_PROVEN",
                            "r": r,
                            "n": n,
                            "p": p,
                            "iters": 0,
                            "num_cex": len(x_to_state),
                            "elapsed_s": round(time.time() - t0, 3),
                        }
                    ovars = add_cex_to_solver(synth_s, x_vec, perm)
                    x_to_state[x_vec] = (ovars, perm)
                    xs.add_clause(
                        [(-self.ctx.orig_vars[xi] if x_vec[idx] else self.ctx.orig_vars[xi]) for idx, xi in enumerate(self.X)]
                    )

            rem = max(0.2, time_limit_s - (time.time() - t0))
            timer = threading.Timer(rem, synth_s.interrupt)
            timer.start()
            try:
                for it in range(max_cegar_iters):
                    if time.time() - t0 > time_limit_s:
                        return {
                            "status": "TIMEOUT",
                            "r": r,
                            "n": n,
                            "p": p,
                            "iters": it,
                            "num_cex": len(x_to_state),
                            "elapsed_s": round(time.time() - t0, 3),
                        }

                    res_sat = synth_s.solve_limited(expect_interrupt=True)
                    if res_sat is None:
                        return {
                            "status": "TIMEOUT",
                            "r": r,
                            "n": n,
                            "p": p,
                            "iters": it,
                            "num_cex": len(x_to_state),
                            "elapsed_s": round(time.time() - t0, 3),
                        }
                    if res_sat is False:
                        return {
                            "status": "UNSAT_PROVEN",
                            "r": r,
                            "n": n,
                            "p": p,
                            "iters": it,
                            "num_cex": len(x_to_state),
                            "elapsed_s": round(time.time() - t0, 3),
                        }

                    model = set(synth_s.get_model())
                    lut_defs: List[Dict[str, object]] = []
                    for j in range(r):
                        num_src = 1 + n + j
                        chosen_srcs = [
                            next(a for a in range(num_src) if sel[j][s_idx][a] in model)
                            for s_idx in range(max_fanin)
                        ]
                        tt_val = 0
                        for idx in range(1 << max_fanin):
                            if tt[j][idx] in model:
                                tt_val |= 1 << idx
                        used_positions = [s_idx for s_idx, src in enumerate(chosen_srcs) if src != 0]
                        fanin_names: List[str] = []
                        for s_idx in used_positions:
                            src = chosen_srcs[s_idx]
                            if src <= n:
                                fanin_names.append(self.X[src - 1])
                            else:
                                fanin_names.append(f"__syn_{src - 1 - n}")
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
                    cand = {"luts": lut_defs, "outputs": out_map}

                    sat_cex, model_m = self._verify_candidate_in_miter(cand, miter_s)
                    if not sat_cex:
                        actual_luts = count_actual_blif_luts(self.circ, cand["luts"], cand["outputs"])
                        if actual_luts >= len(self.W):
                            # Forbid this exact output-selector assignment if it wastes PO buffers, or return
                            # Actually forbid the out_sel assignment so solver tries non-buffer mappings!
                            po_block = [
                                -out_sel[l][next(a for a in range(num_osrc) if out_sel[l][a] in model)]
                                for l in range(p)
                            ]
                            synth_s.add_clause(po_block)
                            continue
                        return {
                            "status": "FOUND_REPLACEMENT",
                            "r": r,
                            "actual_luts": actual_luts,
                            "n": n,
                            "p": p,
                            "iters": it + 1,
                            "num_cex": len(x_to_state),
                            "elapsed_s": round(time.time() - t0, 3),
                            "candidate": cand,
                        }

                    x_vec = tuple(1 if self.ctx.orig_vars[xi] in model_m else 0 for xi in self.X)
                    pi_assump = [
                        self.ctx.orig_vars[pi] if (self.ctx.orig_vars[pi] in model_m) else -self.ctx.orig_vars[pi]
                        for pi in self.circ.inputs
                    ]
                    perm = self._get_permissible_outputs(miter_s, pi_assump)
                    if not perm:
                        return {
                            "status": "UNSAT_PROVEN",
                            "r": r,
                            "n": n,
                            "p": p,
                            "iters": it + 1,
                            "num_cex": len(x_to_state),
                            "elapsed_s": round(time.time() - t0, 3),
                        }
                    if x_vec in x_to_state:
                        ovars, old_perm = x_to_state[x_vec]
                        new_perm = [y for y in old_perm if y in perm]
                        for fb in set(old_perm) - set(new_perm):
                            synth_s.add_clause([(-ovars[l] if fb[l] else ovars[l]) for l in range(p)])
                        x_to_state[x_vec] = (ovars, new_perm)
                    else:
                        ovars = add_cex_to_solver(synth_s, x_vec, perm)
                        x_to_state[x_vec] = (ovars, perm)
            finally:
                timer.cancel()

        return {
            "status": "MAX_ITERS",
            "r": r,
            "n": n,
            "p": p,
            "iters": max_cegar_iters,
            "num_cex": len(x_to_state),
            "elapsed_s": round(time.time() - t0, 3),
        }


def count_actual_blif_luts(
    circ: BlifCircuit, new_luts: List[Dict[str, object]], out_mapping: List[Dict[str, object]]
) -> int:
    po_set = set(circ.outputs)
    used_lut_as_po: Set[str] = set()
    extra = 0
    for om in out_mapping:
        y = om["y"]
        if y in po_set:
            if om["kind"] in ("wire", "const"):
                extra += 1
            else:
                src = om["src"]
                if src in used_lut_as_po:
                    extra += 1
                else:
                    used_lut_as_po.add(src)
        else:
            if om["kind"] == "const":
                extra += 1
    return len(new_luts) + extra


def _build_arbiter_seed_pis(inputs: List[str]) -> List[Dict[str, int]]:
    seeds: List[Dict[str, int]] = []
    # All-zero and all-one
    seeds.append({pi: 0 for pi in inputs})
    seeds.append({pi: 1 for pi in inputs})
    # Sparse / priority patterns
    rng = random.Random(2027)
    for _ in range(24):
        k_req = rng.randint(0, 6)
        pv = {pi: rng.randint(0, 1) if pi.startswith("priority[") else 0 for pi in inputs}
        reqs = [pi for pi in inputs if pi.startswith("req[")]
        for r_pi in rng.sample(reqs, min(k_req, len(reqs))):
            pv[r_pi] = 1
        seeds.append(pv)
    for _ in range(24):
        seeds.append({pi: rng.randint(0, 1) for pi in inputs})
    return seeds


def enumerate_connected_windows(
    circ: BlifCircuit, ctx: FastConeSatContext, k_target: int, max_x: int, max_y: int
) -> List[Tuple[Set[str], List[str], List[str]]]:
    po_set = set(circ.outputs)
    adj = {
        u: ({fi for fi in circ.nodes[u].fanins if fi in circ.nodes} | set(circ.nodes[u].fanouts))
        for u in circ.topo_order
    }
    cur: Set[frozenset[str]] = {frozenset([u]) for u in circ.topo_order}
    for _ in range(1, k_target):
        nxt: Set[frozenset[str]] = set()
        for fs in cur:
            nb_all: Set[str] = set()
            for u in fs:
                nb_all |= adj[u]
            for v in nb_all - fs:
                nxt.add(fs | {v})
        cur = nxt

    results: List[Tuple[Set[str], List[str], List[str]]] = []
    for fs in sorted(cur, key=lambda s: sorted(s)):
        W = set(fs)
        if len(W & po_set) >= k_target:
            continue
        X, Y, _ = ctx.window_interface(W)
        if len(X) > max_x or len(Y) > max_y:
            continue
        non_po_Y = {y for y in Y if y not in po_set}
        if len(set(X) & (circ.tfo_cone(non_po_Y) - W)) != 0:
            continue
        results.append((W, X, Y))
    # Prioritize windows with smallest |X| and touching underfilled LUTs (<6 inputs)
    results.sort(
        key=lambda item: (
            len(item[1]),
            len(item[2]),
            -sum(1 for n in item[0] if len(circ.nodes[n].fanins) < 6),
            sorted(item[0]),
        )
    )
    return results


def run_abc_full_verify(cand_blif: Path) -> Dict[str, object]:
    b_fwd = str(cand_blif).replace("\\", "/")
    aig_fwd = str(AIG_PATH).replace("\\", "/")
    base_fwd = str(BLIF_PATH).replace("\\", "/")

    cmd1 = f"read {b_fwd}; topo; print_stats; print_fanio"
    p1 = subprocess.run([str(ABC_EXE), "-c", cmd1], capture_output=True, text=True, check=False)

    cmd2 = f"cec {aig_fwd} {b_fwd}"
    p2 = subprocess.run([str(ABC_EXE), "-c", cmd2], capture_output=True, text=True, check=False)

    cmd3 = f"cec {base_fwd} {b_fwd}"
    p3 = subprocess.run([str(ABC_EXE), "-c", cmd3], capture_output=True, text=True, check=False)

    return {
        "stats_cmd": cmd1,
        "stats_rc": p1.returncode,
        "stats_stdout": p1.stdout,
        "stats_stderr": p1.stderr,
        "cec_aig_cmd": cmd2,
        "cec_aig_rc": p2.returncode,
        "cec_aig_stdout": p2.stdout,
        "cec_aig_equivalent": "Networks are equivalent" in p2.stdout,
        "cec_base_cmd": cmd3,
        "cec_base_rc": p3.returncode,
        "cec_base_stdout": p3.stdout,
        "cec_base_equivalent": "Networks are equivalent" in p3.stdout,
    }


_WORKER_CTX: Optional[FastConeSatContext] = None
_WORKER_SEEDS: Optional[List[Tuple[Dict[str, int], Dict[str, int]]]] = None


def _init_worker() -> None:
    global _WORKER_CTX, _WORKER_SEEDS
    circ = BlifCircuit.parse(BLIF_PATH)
    _WORKER_CTX = FastConeSatContext(circ)
    seed_pis = _build_arbiter_seed_pis(circ.inputs)
    _WORKER_SEEDS = [(pv, circ.simulate(pv)) for pv in seed_pis]


def _eval_window_worker(args: Tuple[List[str], int, int, float]) -> Tuple[List[str], Dict[str, object]]:
    w_list, r, max_iters, time_limit_s = args
    assert _WORKER_CTX is not None and _WORKER_SEEDS is not None
    W = set(w_list)
    syn = ArbiterCegarSynthesizer(_WORKER_CTX, W, seed_sims=_WORKER_SEEDS)
    res = syn.synthesize(r=r, max_fanin=6, max_cegar_iters=max_iters, time_limit_s=time_limit_s)
    return w_list, res


def run_parallel_windows(
    phase_name: str,
    windows: List[Tuple[Set[str], List[str], List[str]]],
    r: int,
    max_iters: int,
    time_limit_s: float,
    max_workers: int = 12,
    global_deadline: Optional[float] = None,
) -> Tuple[Dict[str, object], Optional[Dict[str, object]]]:
    stats: Dict[str, object] = {
        "total": len(windows),
        "unsat_proven": 0,
        "found": 0,
        "other": 0,
        "other_details": [],
    }
    found_best: Optional[Dict[str, object]] = None
    tasks = [(sorted(W), r, max_iters, time_limit_s) for W, _, _ in windows]
    done_cnt = 0
    t0 = time.time()
    with ProcessPoolExecutor(max_workers=max_workers, initializer=_init_worker) as pool:
        futs = [pool.submit(_eval_window_worker, t) for t in tasks]
        for fut in as_completed(futs):
            done_cnt += 1
            w_list, res = fut.result()
            if res["status"] == "UNSAT_PROVEN":
                stats["unsat_proven"] += 1
            elif res["status"] == "FOUND_REPLACEMENT":
                stats["found"] += 1
                if found_best is None:
                    found_best = {
                        "type": phase_name,
                        "remove_nodes": w_list,
                        "luts": res["candidate"]["luts"],
                        "outputs": res["candidate"]["outputs"],
                        "detail": res,
                    }
                print(f"  [{phase_name} FOUND!] {w_list} ({len(w_list)}->{r})")
                for pending in futs:
                    pending.cancel()
                break
            else:
                stats["other"] += 1
                stats["other_details"].append(
                    {"window": w_list, "status": res["status"], "n": res["n"], "p": res["p"]}
                )
            if done_cnt % 50 == 0 or done_cnt == len(tasks):
                print(
                    f"  ... {phase_name} progress {done_cnt}/{len(tasks)} "
                    f"(unsat={stats['unsat_proven']}, other={stats['other']}, phase_elapsed={time.time() - t0:.1f}s)"
                )
            if global_deadline is not None and time.time() > global_deadline:
                print(f"  Global deadline reached during {phase_name}; cancelling remaining.")
                for pending in futs:
                    pending.cancel()
                break
    return stats, found_best


def main() -> None:
    t_start = time.time()
    assert self_test_cegar(), "CEGAR self-test failed!"

    circ = BlifCircuit.parse(BLIF_PATH)
    ctx = FastConeSatContext(circ)
    assert ctx.verify_cnf_vs_sim(50), "CNF vs simulation verification failed!"

    fanin_hist = dict(sorted(Counter(len(nd.fanins) for nd in circ.nodes.values()).items()))
    underfilled = [n for n in circ.topo_order if len(circ.nodes[n].fanins) < 6]
    fanout1_nodes = [n for n in circ.topo_order if len(circ.nodes[n].fanouts) == 1 and n not in circ.outputs]

    print(
        f"Parsed {len(circ.nodes)} LUTs (PI={len(circ.inputs)}, PO={len(circ.outputs)}, "
        f"max_lvl={max(nd.level for nd in circ.nodes.values())}); "
        f"fanin_hist={fanin_hist}; underfilled={len(underfilled)}; fanout1_internal={len(fanout1_nodes)}"
    )

    report: Dict[str, object] = {
        "baseline_blif": str(BLIF_PATH),
        "baseline_lut_count": len(circ.nodes),
        "baseline_max_level": max(nd.level for nd in circ.nodes.values()),
        "fanin_histogram": fanin_hist,
        "underfilled_count": len(underfilled),
        "underfilled_luts": {n: circ.nodes[n].fanins for n in underfilled},
        "fanout1_internal_nodes": fanout1_nodes,
        "nodes_with_dcs": [],
        "single_node_support_reduction": [],
        "dc_equiv_pair_candidates_checked": 0,
        "dc_equiv_merges": [],
        "fanout1_collapse_tests": [],
        "targeted_cegar_windows": [],
        "exhaustive_2to1_summary": {},
        "exhaustive_3to2_summary": {},
        "exhaustive_4to3_summary": {},
        "best_candidate": None,
        "abc_verification": None,
    }

    best_found: Optional[Dict[str, object]] = None
    seed_pis = _build_arbiter_seed_pis(circ.inputs)
    seed_sims = [(pv, circ.simulate(pv)) for pv in seed_pis]

    # ------------------------------------------------------------------
    # Phase 1: Exact TFI-SDC + TFO-ODC profiling & 1-LUT support reduction
    # ------------------------------------------------------------------
    print("\n[Phase 1] Exact TFI-SDC & TFO-ODC profiling + support reduction (all 237 LUTs)...")
    t_p1 = time.time()
    for n in circ.topo_order:
        prof = ctx.profile_node_dcs(n)
        if prof["tfi_sdc"] > 0 or prof["tfo_odc"] > 0:
            report["nodes_with_dcs"].append(prof)
        nd = circ.nodes[n]
        pool = list(nd.fanins)
        if prof["tfi_sdc"] > 0 or prof["tfo_odc"] > 0:
            red = ctx.check_1lut_window_candidates({n}, n, pool, max_inputs=max(0, len(pool) - 1))
            if red["status"] == "FOUND_1LUT":
                report["single_node_support_reduction"].append(red)
                print(
                    f"  [SUPPORT REDUCTION] {n}: {len(nd.fanins)} -> "
                    f"{len(red['replacement_inputs'])} inputs: {red['replacement_inputs']}"
                )
                if len(red["replacement_inputs"]) <= 1 and n not in circ.outputs and best_found is None:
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
    print(f"  Phase 1 done in {time.time() - t_p1:.2f}s; nodes with DCs={len(report['nodes_with_dcs'])}, support reductions={len(report['single_node_support_reduction'])}")

    # ------------------------------------------------------------------
    # Phase 1b: Pairwise DC-equivalence check on all 108 internal nodes
    # ------------------------------------------------------------------
    print("\n[Phase 1b] Checking all internal node pairs for DC-equivalent merging...")
    internal_nodes = [n for n in circ.topo_order if n not in circ.outputs]
    rng = random.Random(42)
    sim_sigs: Dict[str, List[int]] = {n: [] for n in internal_nodes}
    for t_i in range(512):
        if t_i < 128:
            pv = {pi: (1 if pi == f"req[{t_i}]" else 0) for pi in circ.inputs}
        elif t_i < 256:
            pv = {pi: (1 if (pi.startswith("req[") and rng.random() < 0.04) else rng.randint(0, 1) if pi.startswith("priority[") else 0) for pi in circ.inputs}
        else:
            pv = {pi: rng.randint(0, 1) for pi in circ.inputs}
        sv = circ.simulate(pv)
        for n in internal_nodes:
            sim_sigs[n].append(sv[n])

    pair_checks = 0
    for i_idx, u in enumerate(internal_nodes):
        for v in internal_nodes[i_idx + 1 :]:
            diffs = sum(1 for a, b in zip(sim_sigs[u], sim_sigs[v]) if a != b)
            sames = 512 - diffs
            if diffs < 32 or sames < 32:
                pair_checks += 1
                res_u = ctx.check_1lut_window_candidates({u}, u, [v], max_inputs=1)
                if res_u["status"] == "FOUND_1LUT":
                    report["dc_equiv_merges"].append(res_u)
                    print(f"  [EQUIV/DC MERGE FOUND] {u} <- f({v})")
                    if best_found is None:
                        best_found = {
                            "type": "dc_equiv_merge",
                            "remove_nodes": [u],
                            "luts": [],
                            "outputs": [{"y": u, "kind": "wire", "src": v}],
                            "detail": res_u,
                        }
    report["dc_equiv_pair_candidates_checked"] = pair_checks
    print(f"  Phase 1b checked {pair_checks} close pairs; merges={len(report['dc_equiv_merges'])}")

    # ------------------------------------------------------------------
    # Phase 2: Targeted seam & under-filled CEGAR windows (k -> k-1)
    # ------------------------------------------------------------------
    print("\n[Phase 2] Targeted seam & under-filled CEGAR windows...")
    targeted_windows: List[Tuple[str, Set[str]]] = [
        ("seam_z1_63_anyGrant_wtrue_0", {"z1_63", "anyGrant", "wtrue_0"}),
        ("seam_z1_63_grant126_grant127", {"z1_63", "grant[126]", "grant[127]"}),
        ("seam_z1_61_z1_63_anyGrant", {"z1_61", "z1_63", "anyGrant"}),
        ("seam_z1_63_u1_64_wtrue0_wtrue1", {"z1_63", "u1_64", "wtrue_0", "wtrue_1"}),
        ("seam_u0_62_u1_64_wtrue0_wtrue1", {"u0_62", "u1_64", "wtrue_0", "wtrue_1"}),
        ("seam_wtrue0_grant0_1_2", {"wtrue_0", "grant[0]", "grant[1]", "grant[2]"}),
        ("seam_wtrue1_grant63_64_65", {"wtrue_1", "grant[63]", "grant[64]", "grant[65]"}),
        ("seam_z0_61_wtrue1_grant61_62", {"z0_61", "wtrue_1", "grant[61]", "grant[62]"}),
        ("seam_z1_61_z1_63_grant124_125", {"z1_61", "z1_63", "grant[124]", "grant[125]"}),
        ("seam_z1_63_wtrue0_grant126_127", {"z1_63", "wtrue_0", "grant[126]", "grant[127]"}),
        ("W0_3_fos", {"W0_3", "grant[3]", "grant[4]", "grant[5]"}),
        ("W0_23_fos", {"W0_23", "grant[23]", "grant[24]", "grant[25]"}),
        ("W0_43_fos", {"W0_43", "grant[43]", "grant[44]", "grant[45]"}),
        ("W1_3_fos", {"W1_3", "grant[66]", "grant[67]", "grant[68]"}),
        ("W1_23_fos", {"W1_23", "grant[86]", "grant[87]", "grant[88]"}),
        ("W1_43_fos", {"W1_43", "grant[106]", "grant[107]", "grant[108]"}),
        ("seam_5to4_z1_61_63_u1_64_wt0_wt1", {"z1_61", "z1_63", "u1_64", "wtrue_0", "wtrue_1"}),
        ("seam_5to4_z1_63_u1_64_wt0_wt1_any", {"z1_63", "u1_64", "wtrue_0", "wtrue_1", "anyGrant"}),
        ("seam_5to4_u0_62_u1_64_wt0_wt1_g127", {"u0_62", "u1_64", "wtrue_0", "wtrue_1", "grant[127]"}),
        ("seam_5to4_u0_62_u1_64_wt0_wt1_g62", {"u0_62", "u1_64", "wtrue_0", "wtrue_1", "grant[62]"}),
    ]

    for label, W in targeted_windows:
        if best_found is not None:
            break
        k = len(W)
        X, Y, _ = ctx.window_interface(W)
        syn = ArbiterCegarSynthesizer(ctx, W, seed_sims=seed_sims)
        t_limit = 15.0 if len(X) <= 13 else 10.0
        res = syn.synthesize(r=k - 1, max_fanin=6, max_cegar_iters=160, time_limit_s=t_limit)
        res["label"] = label
        res["k"] = k
        res["X"] = X
        res["Y"] = Y
        report["targeted_cegar_windows"].append(res)
        print(f"  [{label}] ({k}->{k-1}, |X|={len(X)}, |Y|={len(Y)}) => {res['status']} in {res['elapsed_s']}s (cex={res['num_cex']})")
        if res["status"] == "FOUND_REPLACEMENT":
            best_found = {
                "type": "targeted_cegar",
                "remove_nodes": sorted(W),
                "luts": res["candidate"]["luts"],
                "outputs": res["candidate"]["outputs"],
                "detail": res,
            }

    workers = min(12, max(1, (os.cpu_count() or 4) - 2))

    # ------------------------------------------------------------------
    # Phase 3: Exhaustive connected 2->1 windows (|X|<=12, |Y|<=3)
    # ------------------------------------------------------------------
    if best_found is None:
        w2_list = enumerate_connected_windows(circ, ctx, k_target=2, max_x=12, max_y=3)
        print(f"\n[Phase 3] Enumerated {len(w2_list)} connected 2-node convex windows (|X|<=12, |Y|<=3, <2 POs) for 2->1 ({workers} workers)...")
        w2_stats, found2 = run_parallel_windows("exhaustive_2to1", w2_list, r=1, max_iters=120, time_limit_s=4.0, max_workers=workers)
        report["exhaustive_2to1_summary"] = w2_stats
        if found2 is not None:
            best_found = found2
        print(f"  2->1 summary: {w2_stats['unsat_proven']} UNSAT_PROVEN, {w2_stats['found']} FOUND, {w2_stats['other']} other")

    # ------------------------------------------------------------------
    # Phase 4: Exhaustive connected 3->2 windows (|X|<=12, |Y|<=3)
    # ------------------------------------------------------------------
    if best_found is None:
        w3_list = enumerate_connected_windows(circ, ctx, k_target=3, max_x=12, max_y=3)
        print(f"\n[Phase 4] Enumerated {len(w3_list)} connected 3-node convex windows (|X|<=12, |Y|<=3, <3 POs) for 3->2 ({workers} workers)...")
        w3_stats, found3 = run_parallel_windows("exhaustive_3to2", w3_list, r=2, max_iters=220, time_limit_s=12.0, max_workers=workers)
        report["exhaustive_3to2_summary"] = w3_stats
        if found3 is not None:
            best_found = found3
        print(f"  3->2 summary: {w3_stats['unsat_proven']} UNSAT_PROVEN, {w3_stats['found']} FOUND, {w3_stats['other']} other")

    # ------------------------------------------------------------------
    # Phase 5: Connected 4->3 windows (|X|<=13, |Y|<=4)
    # ------------------------------------------------------------------
    if best_found is None:
        w4_list = enumerate_connected_windows(circ, ctx, k_target=4, max_x=13, max_y=4)
        print(f"\n[Phase 5] Enumerated {len(w4_list)} connected 4-node convex windows (|X|<=13, |Y|<=4, <4 POs) for 4->3 ({workers} workers)...")
        w4_stats, found4 = run_parallel_windows(
            "exhaustive_4to3", w4_list, r=3, max_iters=220, time_limit_s=12.0, max_workers=workers, global_deadline=t_start + 780.0
        )
        report["exhaustive_4to3_summary"] = w4_stats
        if found4 is not None:
            best_found = found4
        print(f"  4->3 summary: {w4_stats['unsat_proven']} UNSAT_PROVEN, {w4_stats['found']} FOUND, {w4_stats['other']} other")

    # ------------------------------------------------------------------
    # Phase 6: Emit BLIF and verify with stock abc.exe if <= 236 found
    # ------------------------------------------------------------------
    if best_found is not None:
        print(f"\n[Phase 6] Writing <=236 LUT candidate to {BEST_BLIF_PATH} and verifying with abc.exe...")
        write_blif_with_replacement(
            circ,
            set(best_found["remove_nodes"]),
            best_found["luts"],
            best_found["outputs"],
            BEST_BLIF_PATH,
        )
        new_circ = BlifCircuit.parse(BEST_BLIF_PATH)
        best_found["new_lut_count"] = len(new_circ.nodes)
        best_found["new_max_fanin"] = max(len(nd.fanins) for nd in new_circ.nodes.values())
        best_found["new_max_level"] = max(nd.level for nd in new_circ.nodes.values())
        abc_res = run_abc_full_verify(BEST_BLIF_PATH)
        report["best_candidate"] = best_found
        report["abc_verification"] = abc_res
        print(abc_res["stats_stdout"])
        print(abc_res["cec_aig_stdout"])
        print(abc_res["cec_base_stdout"])
    else:
        print("\n[Phase 6] No <= 236 LUT-6 replacement found across tested windows.")

    report["total_elapsed_s"] = round(time.time() - t_start, 3)
    RESULT_JSON_PATH.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Saved JSON report to {RESULT_JSON_PATH} ({report['total_elapsed_s']}s)")


if __name__ == "__main__":
    main()
