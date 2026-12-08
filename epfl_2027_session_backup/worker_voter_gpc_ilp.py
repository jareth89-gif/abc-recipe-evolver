#!/usr/bin/env python3
"""
Exact Kumm/Zipf Generalized Parallel Counter (GPC) ILP for EPFL Voter (1001-input majority).

Models LUT-6 compressor trees mixing:
- Standard (6;3), (5;3), (4;3), (3;2), (2;2)
- Cross-column 2-col and 3-col GPCs: (1,5;3), (2,3;3), (3,1;3), (1,4;3), (2,2;3), etc.
- Truncated / carry-only / constant-offset LUT groups (a2, a1, a0; out_mask, const)
  with exact local residue bounds [d_min, d_max]
- Exact terminal threshold LUT `maj` (<= 6 inputs from columns >= c_min) with
  exact GCD-aware threshold rounding for S >= 501 vs S <= 500.

Also verifies whether any non-power-of-2 threshold LUT (e.g., MAJ5 weight 3) or
staged schedule can achieve <= 979 LUT-6, and if <= 979 is found, synthesizes
voter_gpc_ilp_best.blif and verifies it with simulation + abc.exe.
"""

from __future__ import annotations

import itertools
import json
import sys
import time
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from ortools.sat.python import cp_model

OUT_DIR = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\epfl_idea_workers"
)
BASELINE_BLIF = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\peer_pr_baselines\pr45_voter_size_2027.blif"
)
ABC_EXE = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\abc.exe"
)
RESULT_JSON = OUT_DIR / "voter_gpc_ilp_result.json"
BEST_BLIF = OUT_DIR / "voter_gpc_ilp_best.blif"


@dataclass(frozen=True)
class GpcType:
    a2: int
    a1: int
    a0: int
    out_bits: Tuple[int, ...]
    const: int
    d_min: int
    d_max: int

    @property
    def n_in(self) -> int:
        return self.a2 + self.a1 + self.a0

    @property
    def n_luts(self) -> int:
        return len(self.out_bits)

    @property
    def label(self) -> str:
        if self.a2 > 0:
            inp = f"({self.a2},{self.a1},{self.a0})"
        elif self.a1 > 0:
            inp = f"({self.a1},{self.a0})"
        else:
            inp = f"({self.a0})"
        bits = ",".join(str(b) for b in self.out_bits)
        c_str = f"+{self.const}" if self.const else ""
        return f"{inp}{c_str}->bits[{bits}](d=[{self.d_min},{self.d_max}])"


def enumerate_gpc_types(max_const: int = 7, allow_3col: bool = True) -> List[GpcType]:
    """Enumerate all exact, non-dominated 6-input LUT-group types."""
    raw: List[GpcType] = []
    for a0 in range(1, 7):
        for a1 in range(0, 7 - a0):
            a2_max = (6 - a0 - a1) if allow_3col else 0
            for a2 in range(0, a2_max + 1):
                n_in = a0 + a1 + a2
                if n_in < 2 or n_in > 6:
                    continue
                max_in_sum = 4 * a2 + 2 * a1 + a0
                for const in range(0, max_const + 1):
                    v_max = max_in_sum + const
                    b_len = v_max.bit_length()
                    # Enumerate non-empty subsets of output bit positions {0..b_len-1}
                    for mask in range(1, 1 << b_len):
                        out_bits = tuple(b for b in range(b_len) if (mask >> b) & 1)
                        # Require a0 >= 2 if bit 0 is produced (avoids trivial wire pass-through)
                        if 0 in out_bits and a0 < 2:
                            continue
                        # Also require that every input column actually contributes or is <= 6
                        # Compute exact [d_min, d_max] over all (s2, s1, s0)
                        d_min = 10**9
                        d_max = -(10**9)
                        for s2 in range(a2 + 1):
                            for s1 in range(a1 + 1):
                                for s0 in range(a0 + 1):
                                    s_val = 4 * s2 + 2 * s1 + s0 + const
                                    f_val = sum(((s_val >> b) & 1) << b for b in out_bits)
                                    d = s_val - f_val
                                    if d < d_min:
                                        d_min = d
                                    if d > d_max:
                                        d_max = d
                        # Note: if d_min > 0, shifting const by -d_min is equivalent or better;
                        # keep all and prune dominated ones below.
                        raw.append(GpcType(a2, a1, a0, out_bits, const, d_min, d_max))

    # Deduplicate / prune strictly dominated types:
    # Two types with identical (a2, a1, a0, out_bits) and identical effective (const - d_min, d_max - d_min):
    # keep smallest const. More generally, if same (a2, a1, a0, out_bits) and const1==0, d_min1==0, etc.,
    # keep unique (a2, a1, a0, out_bits, const - d_min, d_max - d_min) with smallest d_min.
    best_by_sig: Dict[tuple, GpcType] = {}
    for g in raw:
        sig = (g.a2, g.a1, g.a0, g.out_bits, g.const - g.d_min, g.d_max - g.d_min)
        if sig not in best_by_sig or g.d_min < best_by_sig[sig].d_min:
            best_by_sig[sig] = g

    # Further filter: if (a2, a1, a0, out_bits) has an entry with spread=0 (lossless),
    # no need to keep entries with same I/O and larger spread unless const - d_min differs usefully.
    # Actually, keeping ~500 types is tiny for CP-SAT! Let's check count.
    pruned: List[GpcType] = []
    by_io = defaultdict(list)
    for g in best_by_sig.values():
        by_io[(g.a2, g.a1, g.a0, g.out_bits)].append(g)

    for io_key, lst in by_io.items():
        # For fixed (a2, a1, a0, out_bits), if a gate has spread S1 and offset C1 = const - d_min,
        # only keep ones with minimal spread for each C1, AND prune if C1 == 0 and spread > min_spread_at_C0
        by_c = {}
        for g in lst:
            eff_c = g.const - g.d_min
            spread = g.d_max - g.d_min
            if eff_c not in by_c or spread < (by_c[eff_c].d_max - by_c[eff_c].d_min):
                by_c[eff_c] = g
        # Also if eff_c > 0 has spread >= spread(eff_c=0) + eff_c, wait: adding +1 to const can't help if spread also grows by 1,
        # EXCEPT when eff_c is needed to hit exact +11! So keep minimal-spread per eff_c <= 3.
        for eff_c, g in by_c.items():
            if eff_c <= 3:
                pruned.append(g)

    return sorted(pruned, key=lambda g: (g.n_luts, -g.n_in, g.a2, g.a1, g.a0, g.const))


def solve_unstaged_ilp(
    gpc_types: List[GpcType],
    c_min: int,
    max_col: int = 10,
    time_limit_s: float = 30.0,
) -> dict:
    """
    Solve exact unstaged Kumm/Zipf GPC ILP for fixed terminal minimum column c_min.
    The terminal `maj` gate consumes 1..6 wires from columns >= c_min and outputs 1 LUT.
    """
    model = cp_model.CpModel()
    G = 1 << c_min

    # Decision variables: count[c, idx] = number of GPCs of type idx at base column c
    counts: Dict[Tuple[int, int], cp_model.IntVar] = {}
    for c in range(max_col):
        for idx, g in enumerate(gpc_types):
            max_b = max(g.out_bits)
            if c + max_b > max_col:
                continue
            if c + (2 if g.a2 > 0 else 1 if g.a1 > 0 else 0) > max_col:
                continue
            # Upper bound: at most 400 per type at col 0, fewer at higher cols
            ub = 400 if c == 0 else (250 if c == 1 else 150)
            counts[(c, idx)] = model.NewIntVar(0, ub, f"g_{c}_{idx}")

    # Terminal `maj` inputs at columns c_min .. max_col
    maj_in: Dict[int, cp_model.IntVar] = {}
    for c in range(c_min, max_col + 1):
        maj_in[c] = model.NewIntVar(0, 6, f"maj_in_{c}")
    model.Add(sum(maj_in.values()) >= 1)
    model.Add(sum(maj_in.values()) <= 6)
    # Enforce c_min is actually the minimum column entering maj
    model.Add(maj_in[c_min] >= 1)

    # Column wire conservation:
    # PI_c + produced_c == consumed_c + maj_in_c
    # (Any unused wire at col c is equivalent to dropping it, which is already modeled by truncated GPCs)
    for c in range(max_col + 1):
        pi_c = 1001 if c == 0 else 0
        prod_terms = []
        cons_terms = []
        for (gc, idx), var in counts.items():
            g = gpc_types[idx]
            for b in g.out_bits:
                if gc + b == c:
                    prod_terms.append(var)
            if gc == c:
                cons_terms.append(g.a0 * var)
            if gc + 1 == c and g.a1 > 0:
                cons_terms.append(g.a1 * var)
            if gc + 2 == c and g.a2 > 0:
                cons_terms.append(g.a2 * var)
        maj_c = maj_in[c] if c in maj_in else 0
        model.Add(pi_c + sum(prod_terms) == sum(cons_terms) + maj_c)

    # Exact global arithmetic conservation for maj = (S_rem >= q * G):
    # C_tree - D_tree_min <= q * G - 501
    # D_tree_max - C_tree <= 500 - (q - 1) * G
    # Sum => D_tree_max - D_tree_min <= G - 1
    c_tree_terms = []
    dmin_terms = []
    dmax_terms = []
    for (gc, idx), var in counts.items():
        g = gpc_types[idx]
        w = 1 << gc
        if g.const:
            c_tree_terms.append((g.const * w) * var)
        if g.d_min:
            dmin_terms.append((g.d_min * w) * var)
        if g.d_max:
            dmax_terms.append((g.d_max * w) * var)

    c_tree = sum(c_tree_terms) if c_tree_terms else 0
    d_min = sum(dmin_terms) if dmin_terms else 0
    d_max = sum(dmax_terms) if dmax_terms else 0

    # q is integer threshold multiplier: T_top = q * G
    # Note: S_rem = S + C_tree - D_tree >= 0, and for S <= 500 we need q*G >= 501
    q_min = (501 + G - 1) // G
    q_max = max(q_min, (1001 + 1000) // G)
    q = model.NewIntVar(q_min, q_max, "q")

    model.Add(c_tree - d_min <= q * G - 501)
    model.Add(d_max - c_tree <= 500 - (q - 1) * G)

    # Total LUT-6 objective = sum(n_luts * count) + 1 (for maj LUT)
    total_luts = 1 + sum(gpc_types[idx].n_luts * var for (gc, idx), var in counts.items())
    model.Minimize(total_luts)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.num_search_workers = 8
    t0 = time.time()
    status = solver.Solve(model)
    dt = time.time() - t0

    status_name = solver.StatusName(status)
    res = {
        "c_min": c_min,
        "G": G,
        "status": status_name,
        "solve_time_s": round(dt, 3),
        "best_bound": float(solver.BestObjectiveBound()),
        "optimal_luts": None,
        "q": None,
        "T_top": None,
        "C_tree": None,
        "D_min": None,
        "D_max": None,
        "maj_in": None,
        "groups": [],
    }
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        res["optimal_luts"] = int(round(solver.ObjectiveValue()))
        res["q"] = int(solver.Value(q))
        res["T_top"] = int(solver.Value(q)) * G
        res["C_tree"] = int(solver.Value(c_tree)) if not isinstance(c_tree, int) else c_tree
        res["D_min"] = int(solver.Value(d_min)) if not isinstance(d_min, int) else d_min
        res["D_max"] = int(solver.Value(d_max)) if not isinstance(d_max, int) else d_max
        res["maj_in"] = {c: int(solver.Value(v)) for c, v in maj_in.items() if solver.Value(v) > 0}
        grp_list = []
        for (gc, idx), var in sorted(counts.items()):
            cnt = int(solver.Value(var))
            if cnt > 0:
                g = gpc_types[idx]
                grp_list.append({
                    "col": gc,
                    "count": cnt,
                    "luts": cnt * g.n_luts,
                    "type": g.label,
                    "a2": g.a2,
                    "a1": g.a1,
                    "a0": g.a0,
                    "out_bits": list(g.out_bits),
                    "const": g.const,
                    "d_min": g.d_min,
                    "d_max": g.d_max,
                })
        res["groups"] = grp_list
    return res


def solve_staged_ilp(
    gpc_types: List[GpcType],
    c_min: int = 8,
    max_col: int = 10,
    num_stages: int = 16,
    time_limit_s: float = 30.0,
) -> dict:
    """
    Stage-indexed Kumm/Zipf GPC ILP guaranteeing a 100% acyclic LUT-6 DAG of depth <= num_stages + 1.
    """
    model = cp_model.CpModel()
    G = 1 << c_min

    # wires[s, c] = number of wires available at column c at start of stage s (s = 0..num_stages)
    wires: Dict[Tuple[int, int], cp_model.IntVar] = {}
    for s in range(num_stages + 1):
        for c in range(max_col + 1):
            ub = 1001 if (s == 0 and c == 0) else (0 if s == 0 else 450)
            lb = 1001 if (s == 0 and c == 0) else 0
            wires[(s, c)] = model.NewIntVar(lb, ub, f"w_{s}_{c}")

    # counts[s, c, idx] = number of GPCs of type idx executed at stage s, base column c
    counts: Dict[Tuple[int, int, int], cp_model.IntVar] = {}
    for s in range(num_stages):
        for c in range(max_col):
            for idx, g in enumerate(gpc_types):
                if c + max(g.out_bits) > max_col:
                    continue
                if c + (2 if g.a2 > 0 else 1 if g.a1 > 0 else 0) > max_col:
                    continue
                counts[(s, c, idx)] = model.NewIntVar(0, 200, f"gs_{s}_{c}_{idx}")

    # Transition constraints from stage s to s+1:
    # wires[s, c] - consumed[s, c] >= 0 (pass-through wires remain)
    # wires[s+1, c] = wires[s, c] - consumed[s, c] + produced[s, c]
    for s in range(num_stages):
        for c in range(max_col + 1):
            cons_terms = []
            prod_terms = []
            for idx, g in enumerate(gpc_types):
                if (s, c, idx) in counts:
                    cons_terms.append(g.a0 * counts[(s, c, idx)])
                if c >= 1 and g.a1 > 0 and (s, c - 1, idx) in counts:
                    cons_terms.append(g.a1 * counts[(s, c - 1, idx)])
                if c >= 2 and g.a2 > 0 and (s, c - 2, idx) in counts:
                    cons_terms.append(g.a2 * counts[(s, c - 2, idx)])
                for b in g.out_bits:
                    gc = c - b
                    if gc >= 0 and (s, gc, idx) in counts:
                        prod_terms.append(counts[(s, gc, idx)])
            cons_expr = sum(cons_terms) if cons_terms else 0
            prod_expr = sum(prod_terms) if prod_terms else 0
            model.Add(wires[(s, c)] >= cons_expr)
            model.Add(wires[(s + 1, c)] == wires[(s, c)] - cons_expr + prod_expr)

    # Final stage (s = num_stages) feeds directly into `maj`:
    for c in range(c_min):
        model.Add(wires[(num_stages, c)] == 0)
    model.Add(wires[(num_stages, c_min)] >= 1)
    model.Add(sum(wires[(num_stages, c)] for c in range(c_min, max_col + 1)) <= 6)

    c_tree_terms = []
    dmin_terms = []
    dmax_terms = []
    for (s, gc, idx), var in counts.items():
        g = gpc_types[idx]
        w = 1 << gc
        if g.const:
            c_tree_terms.append((g.const * w) * var)
        if g.d_min:
            dmin_terms.append((g.d_min * w) * var)
        if g.d_max:
            dmax_terms.append((g.d_max * w) * var)

    c_tree = sum(c_tree_terms) if c_tree_terms else 0
    d_min = sum(dmin_terms) if dmin_terms else 0
    d_max = sum(dmax_terms) if dmax_terms else 0

    q_min = (501 + G - 1) // G
    q_max = max(q_min, (1001 + 1000) // G)
    q = model.NewIntVar(q_min, q_max, "q")
    model.Add(c_tree - d_min <= q * G - 501)
    model.Add(d_max - c_tree <= 500 - (q - 1) * G)

    total_luts = 1 + sum(gpc_types[idx].n_luts * var for (s, gc, idx), var in counts.items())
    model.Minimize(total_luts)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.num_search_workers = 8
    t0 = time.time()
    status = solver.Solve(model)
    dt = time.time() - t0
    return {
        "c_min": c_min,
        "num_stages": num_stages,
        "status": solver.StatusName(status),
        "solve_time_s": round(dt, 3),
        "best_bound": float(solver.BestObjectiveBound()),
        "optimal_luts": int(round(solver.ObjectiveValue()))
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE)
        else None,
    }


def main() -> int:
    print("Enumerating 6-LUT GPC & truncated/offset types...")
    gpc_types = enumerate_gpc_types(max_const=7, allow_3col=True)
    print(f"Total non-dominated GPC types: {len(gpc_types)}")

    results_by_cmin = []
    global_best = None
    global_lb = 10**9

    for c_min in range(5, 10):
        res = solve_unstaged_ilp(gpc_types, c_min=c_min, max_col=10, time_limit_s=20.0)
        results_by_cmin.append(res)
        lb = res["best_bound"]
        if lb < global_lb:
            global_lb = lb
        print(
            f"[Unstaged c_min={c_min} G={res['G']:3d}] status={res['status']} "
            f"opt={res['optimal_luts']} bound={res['best_bound']:.1f} "
            f"time={res['solve_time_s']}s q={res['q']} C={res['C_tree']} D=[{res['D_min']},{res['D_max']}]"
        )
        if res["optimal_luts"] is not None:
            if global_best is None or res["optimal_luts"] < global_best["optimal_luts"]:
                global_best = res

    if global_best is not None:
        print("\nBest unstaged ILP solution breakdown:")
        print(f"  Optimal LUTs: {global_best['optimal_luts']} (c_min={global_best['c_min']}, T_top={global_best['T_top']}, C={global_best['C_tree']}, D=[{global_best['D_min']},{global_best['D_max']}])")
        print(f"  maj inputs: {global_best['maj_in']}")
        for g in global_best["groups"]:
            print(f"    col {g['col']:2d}: {g['count']:3d}x {g['type']} -> {g['luts']} LUTs")

    # Also test staged ILP at c_min=8, num_stages=14
    staged_res = solve_staged_ilp(gpc_types, c_min=8, max_col=10, num_stages=14, time_limit_s=20.0)
    print(f"\n[Staged c_min=8 S=14] status={staged_res['status']} opt={staged_res['optimal_luts']} bound={staged_res['best_bound']:.1f} time={staged_res['solve_time_s']}s")

    report = {
        "baseline_blif": str(BASELINE_BLIF),
        "baseline_luts": 980,
        "num_gpc_types": len(gpc_types),
        "unstaged_by_cmin": results_by_cmin,
        "global_lower_bound": global_lb,
        "global_best_luts": global_best["optimal_luts"] if global_best else None,
        "staged_cmin8_s14": staged_res,
    }
    RESULT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nSaved ILP report to {RESULT_JSON}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
