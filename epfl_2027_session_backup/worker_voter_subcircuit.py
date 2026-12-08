#!/usr/bin/env python3
"""
Idea 8: Sub-circuit extraction + truth-table pruning + exact SAT / mfs2 / &satlut
window resynthesis on localized compressor/popcount sub-circuits of pr45_voter_size_2027.blif.
"""

from __future__ import annotations

import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

BASELINE_BLIF = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\peer_pr_baselines\pr45_voter_size_2027.blif"
)
ABC_EXE = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\abc.exe"
)
OUT_DIR = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\epfl_idea_workers"
)
BEST_BLIF = OUT_DIR / "voter_subcircuit_best.blif"
RESULT_JSON = OUT_DIR / "voter_subcircuit_result.json"

TARGET_LUTS = 979


def parse_blif(path: Path) -> Tuple[List[str], List[str], List[dict]]:
    inputs: List[str] = []
    outputs: List[str] = []
    nodes: List[dict] = []
    cur: Optional[dict] = None
    mode: Optional[str] = None

    with open(path, "r", encoding="utf-8") as f:
        raw_lines = f.read().splitlines()

    lines: List[str] = []
    buf = ""
    for line in raw_lines:
        s = line.rstrip()
        if s.endswith("\\"):
            buf += s[:-1] + " "
        else:
            lines.append(buf + s)
            buf = ""
    if buf:
        lines.append(buf)

    for line in lines:
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        if s.startswith(".model"):
            mode = None
        elif s.startswith(".inputs"):
            mode = "inputs"
            inputs.extend(s.split()[1:])
        elif s.startswith(".outputs"):
            mode = "outputs"
            outputs.extend(s.split()[1:])
        elif s.startswith(".names"):
            mode = None
            parts = s.split()[1:]
            cur = {"in": parts[:-1], "out": parts[-1], "cubes": []}
            nodes.append(cur)
        elif s.startswith(".end"):
            break
        elif s.startswith("."):
            mode = None
        else:
            if mode == "inputs":
                inputs.extend(s.split())
            elif mode == "outputs":
                outputs.extend(s.split())
            elif cur is not None:
                cur["cubes"].append(s)
    return inputs, outputs, nodes


def cubes_to_tt(cubes: Sequence[str], k: int) -> List[int]:
    if k == 0:
        if any(c.strip() in ("1", "0 1", " 1") for c in cubes):
            return [1]
        return [0]
    tt = [0] * (1 << k)
    for c in cubes:
        parts = c.split()
        if len(parts) == 1:
            if parts[0] == "1":
                return [1] * (1 << k)
            continue
        pat, val_s = parts[0], parts[1]
        if val_s != "1":
            continue
        idxs = [0]
        for ch in pat:
            if ch == "0":
                idxs = [i * 2 for i in idxs]
            elif ch == "1":
                idxs = [i * 2 + 1 for i in idxs]
            elif ch == "-":
                idxs = [i * 2 for i in idxs] + [i * 2 + 1 for i in idxs]
        for i in idxs:
            tt[i] = 1
    return tt


def tt_to_cubes(tt: Sequence[int], k: int) -> List[str]:
    if k == 0:
        return ["1"] if tt[0] else []
    cubes = []
    for idx, val in enumerate(tt):
        if val:
            pat = "".join("1" if (idx >> (k - 1 - b)) & 1 else "0" for b in range(k))
            cubes.append(f"{pat} 1")
    return cubes


def prune_vacuous_inputs(nodes: List[dict]) -> Tuple[List[dict], int]:
    """Remove vacuous inputs from every LUT node based on exact truth table."""
    pruned = []
    trimmed_edges = 0
    for n in nodes:
        k = len(n["in"])
        tt = cubes_to_tt(n["cubes"], k)
        active = []
        for v in range(k):
            bit = 1 << (k - 1 - v)
            if any(tt[i] != tt[i ^ bit] for i in range(1 << k)):
                active.append(v)
        if len(active) < k:
            trimmed_edges += k - len(active)
            new_in = [n["in"][v] for v in active]
            new_k = len(new_in)
            new_tt = []
            for new_idx in range(1 << new_k):
                old_idx = 0
                for pos, v in enumerate(active):
                    if (new_idx >> (new_k - 1 - pos)) & 1:
                        old_idx |= 1 << (k - 1 - v)
                new_tt.append(tt[old_idx])
            pruned.append(
                {
                    "in": new_in,
                    "out": n["out"],
                    "cubes": tt_to_cubes(new_tt, new_k),
                }
            )
        else:
            pruned.append({"in": list(n["in"]), "out": n["out"], "cubes": list(n["cubes"])})
    return pruned, trimmed_edges


def write_blif(path: Path, model: str, inputs: Sequence[str], outputs: Sequence[str], nodes: Sequence[dict]) -> None:
    with open(path, "w", encoding="utf-8") as f:
        f.write(f".model {model}\n")
        f.write(".inputs " + " ".join(inputs) + "\n")
        f.write(".outputs " + " ".join(outputs) + "\n")
        for n in nodes:
            if n["in"]:
                f.write(".names " + " ".join(n["in"]) + " " + n["out"] + "\n")
            else:
                f.write(".names " + n["out"] + "\n")
            for c in n["cubes"]:
                f.write(c + "\n")
        f.write(".end\n")


def run_abc(cmd: str, timeout: int = 15) -> Tuple[int, str]:
    proc = subprocess.run(
        [str(ABC_EXE), "-c", cmd],
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    return proc.returncode, (proc.stdout or "") + "\n" + (proc.stderr or "")


def parse_abc_stats(output: str) -> Optional[dict]:
    matches = re.findall(
        r"i/o\s*=\s*(\d+)/\s*(\d+).*?\bnd\s*=\s*(\d+)\s+edge\s*=\s*(\d+).*?\blev\s*=\s*(\d+)",
        output,
    )
    if not matches:
        return None
    pi, po, nd, edge, lev = matches[-1]
    return {
        "pi": int(pi),
        "po": int(po),
        "nd": int(nd),
        "edge": int(edge),
        "lev": int(lev),
    }


def check_cec(ref_blif: Path, cand_blif: Path, timeout: int = 60) -> Tuple[bool, str]:
    rc, out = run_abc(f'cec "{ref_blif}" "{cand_blif}"', timeout=timeout)
    lines = [l.strip() for l in out.splitlines() if l.strip()]
    eq = (rc == 0) and ("Networks are equivalent" in out) and ("NOT EQUIVALENT" not in out.upper())
    return eq, "\n".join(lines[-5:])


def eval_window_tt(
    sub_nodes: Sequence[dict],
    ext_ins: Sequence[str],
    ext_outs: Sequence[str],
) -> Tuple[np.ndarray, Dict[str, np.ndarray]]:
    n_in = len(ext_ins)
    n_rows = 1 << n_in
    idx = np.arange(n_rows, dtype=np.uint32)
    vals: Dict[str, np.ndarray] = {
        name: ((idx >> (n_in - 1 - i)) & 1).astype(np.uint8)
        for i, name in enumerate(ext_ins)
    }
    for n in sub_nodes:
        k = len(n["in"])
        tt = np.array(cubes_to_tt(n["cubes"], k), dtype=np.uint8)
        addr = np.zeros(n_rows, dtype=np.uint32)
        for inp in n["in"]:
            addr = (addr << 1) | vals[inp]
        vals[n["out"]] = tt[addr]
    out_mat = np.stack([vals[o] for o in ext_outs], axis=1)
    return out_mat, vals


def compute_upstream_sdc_mask(
    ext_ins: Sequence[str],
    all_groups: Dict[Tuple[str, ...], List[dict]],
    node_to_group: Dict[str, Tuple[str, ...]],
) -> Tuple[np.ndarray, int]:
    n_in = len(ext_ins)
    n_rows = 1 << n_in
    mask = np.ones(n_rows, dtype=bool)
    pos_map = {name: i for i, name in enumerate(ext_ins)}

    by_gid: Dict[Tuple[str, ...], List[str]] = defaultdict(list)
    for name in ext_ins:
        if name in node_to_group:
            by_gid[node_to_group[name]].append(name)

    used_groups = 0
    for g_ins, g_outs in by_gid.items():
        if len(g_outs) < 2:
            continue
        g_nodes = all_groups[g_ins]
        k = len(g_ins)
        tts = [cubes_to_tt(gn["cubes"], k) for gn in g_nodes]
        g_names = [gn["out"] for gn in g_nodes]
        sel_indices = [g_names.index(o) for o in g_outs]
        reachable_tuples = set()
        for x in range(1 << k):
            reachable_tuples.add(tuple(tts[si][x] for si in sel_indices))
        if len(reachable_tuples) == (1 << len(g_outs)):
            continue
        used_groups += 1
        row_idx = np.arange(n_rows, dtype=np.uint32)
        combo = np.zeros(n_rows, dtype=np.uint32)
        for o in g_outs:
            bit = (row_idx >> (n_in - 1 - pos_map[o])) & 1
            combo = (combo << 1) | bit
        allowed_codes = []
        for tup in reachable_tuples:
            code = 0
            for b in tup:
                code = (code << 1) | b
            allowed_codes.append(code)
        mask &= np.isin(combo, allowed_codes)

    return mask, used_groups


def try_exact_decomposition_1out(
    out_vec: np.ndarray,
    valid_mask: np.ndarray,
    ext_ins: Sequence[str],
    orig_luts: int,
) -> Optional[List[dict]]:
    n_in = len(ext_ins)
    valid_rows = np.flatnonzero(valid_mask)
    if len(valid_rows) == 0:
        return None
    y_valid = out_vec[valid_rows]

    if np.all(y_valid == y_valid[0]):
        return [{"in": [], "out": "OUT_0", "cubes": ["1"] if y_valid[0] else []}]

    if orig_luts >= 2:
        if np.all(valid_mask):
            active = []
            idx = np.arange(1 << n_in, dtype=np.uint32)
            for v in range(n_in):
                bit = 1 << (n_in - 1 - v)
                if np.any(out_vec != out_vec[idx ^ bit]):
                    active.append(v)
            if len(active) <= 6:
                sub_ins = [ext_ins[v] for v in active]
                k = len(sub_ins)
                tt = [0] * (1 << k)
                for new_idx in range(1 << k):
                    old_idx = 0
                    for pos, v in enumerate(active):
                        if (new_idx >> (k - 1 - pos)) & 1:
                            old_idx |= 1 << (n_in - 1 - v)
                    tt[new_idx] = int(out_vec[old_idx])
                return [{"in": sub_ins, "out": "OUT_0", "cubes": tt_to_cubes(tt, k)}]
        elif n_in <= 10:
            for rsize in range(1, min(6, n_in) + 1):
                for comb in itertools.combinations(range(n_in), rsize):
                    keys = np.zeros(len(valid_rows), dtype=np.uint32)
                    for v in comb:
                        keys = (keys << 1) | ((valid_rows >> (n_in - 1 - v)) & 1)
                    tt = [0] * (1 << rsize)
                    seen = [-1] * (1 << rsize)
                    ok = True
                    for kv, yv in zip(keys.tolist(), y_valid.tolist()):
                        if seen[kv] == -1:
                            seen[kv] = yv
                            tt[kv] = yv
                        elif seen[kv] != yv:
                            ok = False
                            break
                    if ok:
                        sub_ins = [ext_ins[v] for v in comb]
                        return [{"in": sub_ins, "out": "OUT_0", "cubes": tt_to_cubes(tt, rsize)}]

    if orig_luts >= 3 and n_in <= 11:
        y_size = n_in - 6
        if 0 < y_size <= 5:
            row_idx = valid_rows
            n_y = 1 << y_size
            for y_comb in itertools.combinations(range(n_in), y_size):
                y_set = set(y_comb)
                x_comb = tuple(v for v in range(n_in) if v not in y_set)
                xk = np.zeros(len(row_idx), dtype=np.uint32)
                for v in x_comb:
                    xk = (xk << 1) | ((row_idx >> (n_in - 1 - v)) & 1)
                yk = np.zeros(len(row_idx), dtype=np.uint32)
                for v in y_comb:
                    yk = (yk << 1) | ((row_idx >> (n_in - 1 - v)) & 1)
                cols = [[-1] * n_y for _ in range(64)]
                consistent = True
                for xv, yv, outv in zip(xk.tolist(), yk.tolist(), y_valid.tolist()):
                    if cols[xv][yv] == -1:
                        cols[xv][yv] = outv
                    elif cols[xv][yv] != outv:
                        consistent = False
                        break
                if not consistent:
                    continue
                adj = [set() for _ in range(64)]
                for a in range(64):
                    ca = cols[a]
                    for b in range(a + 1, 64):
                        cb = cols[b]
                        for yv in range(n_y):
                            if ca[yv] != -1 and cb[yv] != -1 and ca[yv] != cb[yv]:
                                adj[a].add(b)
                                adj[b].add(a)
                                break
                color = [-1] * 64
                bipartite = True
                for start in range(64):
                    if color[start] != -1:
                        continue
                    color[start] = 0
                    q = deque([start])
                    while q:
                        u = q.popleft()
                        for w in adj[u]:
                            if color[w] == -1:
                                color[w] = 1 - color[u]
                                q.append(w)
                            elif color[w] == color[u]:
                                bipartite = False
                                break
                        if not bipartite:
                            break
                    if not bipartite:
                        break
                if bipartite:
                    h_tt = color
                    g_tt = [0] * (2 * n_y)
                    for xv in range(64):
                        c = color[xv]
                        for yv in range(n_y):
                            if cols[xv][yv] != -1:
                                g_tt[(c << y_size) | yv] = cols[xv][yv]
                    x_ins = [ext_ins[v] for v in x_comb]
                    y_ins = [ext_ins[v] for v in y_comb]
                    return [
                        {"in": x_ins, "out": "_h0", "cubes": tt_to_cubes(h_tt, 6)},
                        {"in": ["_h0"] + y_ins, "out": "OUT_0", "cubes": tt_to_cubes(g_tt, 1 + y_size)},
                    ]
    return None


def try_exact_sat_synthesis(
    out_mat: np.ndarray,
    valid_mask: np.ndarray,
    ext_ins: Sequence[str],
    ext_outs: Sequence[str],
    target_luts: int,
    timeout_s: float = 0.8,
) -> Optional[List[dict]]:
    valid_rows = np.flatnonzero(valid_mask)
    n_in = len(ext_ins)
    n_out = len(ext_outs)
    n_rows = len(valid_rows)
    if target_luts < n_out or n_rows == 0 or n_rows > 256 or n_in > 9:
        return None

    solver = Cadical195()
    next_var = 1

    def new_var() -> int:
        nonlocal next_var
        v = next_var
        next_var += 1
        return v

    pi_bits = [
        [((int(r) >> (n_in - 1 - i)) & 1) for r in valid_rows]
        for i in range(n_in)
    ]

    lut_val_vars: List[List[int]] = []
    lut_sel_vars: List[List[List[int]]] = []
    lut_tt_vars: List[List[int]] = []

    for g in range(target_luts):
        avail_w = n_in + g
        fanin_slots = min(6, avail_w)
        vals_g = [new_var() for _ in range(n_rows)]
        lut_val_vars.append(vals_g)
        tt_g = [new_var() for _ in range(1 << fanin_slots)]
        lut_tt_vars.append(tt_g)

        if avail_w <= 6:
            chosen_wires = list(range(avail_w))
            lut_sel_vars.append([])
            for r in range(n_rows):
                dyn_slots = [w for w in chosen_wires if w >= n_in]
                static_addr = 0
                for s_idx, w in enumerate(chosen_wires):
                    if w < n_in and pi_bits[w][r]:
                        static_addr |= 1 << (fanin_slots - 1 - s_idx)
                for mask_dyn in range(1 << len(dyn_slots)):
                    addr = static_addr
                    lits = []
                    for d_i, w in enumerate(dyn_slots):
                        prev_g = w - n_in
                        bit = (mask_dyn >> (len(dyn_slots) - 1 - d_i)) & 1
                        s_pos = chosen_wires.index(w)
                        if bit:
                            addr |= 1 << (fanin_slots - 1 - s_pos)
                            lits.append(-lut_val_vars[prev_g][r])
                        else:
                            lits.append(lut_val_vars[prev_g][r])
                    solver.add_clause(lits + [-tt_g[addr], vals_g[r]])
                    solver.add_clause(lits + [tt_g[addr], -vals_g[r]])
        else:
            sels_g: List[List[int]] = []
            slot_vals: List[List[int]] = []
            for s in range(6):
                sel_s = [new_var() for _ in range(avail_w)]
                sels_g.append(sel_s)
                solver.add_clause(sel_s)
                enc = CardEnc.atmost(lits=sel_s, bound=1, top_id=next_var - 1, encoding=EncType.pairwise)
                for cl in enc.clauses:
                    solver.add_clause(cl)
                next_var = max(next_var, enc.nv + 1)

                sv_r = [new_var() for _ in range(n_rows)]
                slot_vals.append(sv_r)
                for w in range(avail_w):
                    if w < n_in:
                        for r in range(n_rows):
                            if pi_bits[w][r]:
                                solver.add_clause([-sel_s[w], sv_r[r]])
                            else:
                                solver.add_clause([-sel_s[w], -sv_r[r]])
                    else:
                        prev_g = w - n_in
                        for r in range(n_rows):
                            solver.add_clause([-sel_s[w], -lut_val_vars[prev_g][r], sv_r[r]])
                            solver.add_clause([-sel_s[w], lut_val_vars[prev_g][r], -sv_r[r]])

            for s in range(5):
                for w1 in range(avail_w):
                    for w2 in range(w1 + 1):
                        solver.add_clause([-sels_g[s][w1], -sels_g[s + 1][w2]])

            lut_sel_vars.append(sels_g)
            for r in range(n_rows):
                for a in range(64):
                    lits = [
                        -slot_vals[s][r] if ((a >> (5 - s)) & 1) else slot_vals[s][r]
                        for s in range(6)
                    ]
                    solver.add_clause(lits + [-tt_g[a], vals_g[r]])
                    solver.add_clause(lits + [tt_g[a], -vals_g[r]])

    if n_out == 1:
        target_y = out_mat[valid_rows, 0]
        for r in range(n_rows):
            solver.add_clause([lut_val_vars[target_luts - 1][r] if target_y[r] else -lut_val_vars[target_luts - 1][r]])
    else:
        for oi in range(n_out):
            osel = [new_var() for _ in range(target_luts)]
            solver.add_clause(osel)
            target_y = out_mat[valid_rows, oi]
            for g in range(target_luts):
                for r in range(n_rows):
                    if target_y[r]:
                        solver.add_clause([-osel[g], lut_val_vars[g][r]])
                    else:
                        solver.add_clause([-osel[g], -lut_val_vars[g][r]])

    timer = threading.Timer(timeout_s, solver.interrupt)
    timer.start()
    try:
        sat = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()

    if sat is not True:
        solver.delete()
        return None

    model = set(solver.get_model())
    solver.delete()

    synth_nodes: List[dict] = []
    wire_names = list(ext_ins) + [f"_sat_{g}" for g in range(target_luts)]
    for g in range(target_luts):
        avail_w = n_in + g
        if avail_w <= 6:
            ins = [wire_names[w] for w in range(avail_w)]
        else:
            ins = []
            for s in range(6):
                for w in range(avail_w):
                    if lut_sel_vars[g][s][w] in model:
                        ins.append(wire_names[w])
                        break
        tt = [1 if v in model else 0 for v in lut_tt_vars[g]]
        synth_nodes.append({"in": ins, "out": wire_names[n_in + g], "cubes": tt_to_cubes(tt, len(ins))})

    if n_out == 1:
        synth_nodes[-1]["out"] = ext_outs[0]
    return synth_nodes


def extract_windows(nodes: List[dict], inputs: List[str], outputs: List[str]) -> List[dict]:
    """Extract localized compressor/popcount sub-circuits with k > n_out or top-cone focus."""
    by_out = {n["out"]: n for n in nodes}
    fanouts: Dict[str, List[str]] = defaultdict(list)
    for n in nodes:
        for inp in n["in"]:
            fanouts[inp].append(n["out"])

    level: Dict[str, int] = {pi: 0 for pi in inputs}
    for n in nodes:
        level[n["out"]] = 1 + max(level[x] for x in n["in"])

    groups: Dict[Tuple[str, ...], List[dict]] = defaultdict(list)
    node_to_group: Dict[str, Tuple[str, ...]] = {}
    for n in nodes:
        key = tuple(n["in"])
        groups[key].append(n)
        node_to_group[n["out"]] = key

    windows: List[dict] = []
    seen_sets: Set[frozenset] = set()

    def add_window(tag: str, node_names: Sequence[str], require_reducible_shape: bool = True) -> None:
        sset = frozenset(node_names)
        if len(sset) < 2 or sset in seen_sets:
            return
        sub = [n for n in nodes if n["out"] in sset]
        ext_ins = []
        seen_in = set()
        for n in sub:
            for x in n["in"]:
                if x not in sset and x not in seen_in:
                    seen_in.add(x)
                    ext_ins.append(x)
        used_out = set()
        for n in nodes:
            if n["out"] not in sset:
                for x in n["in"]:
                    if x in sset:
                        used_out.add(x)
        ext_outs = [n["out"] for n in sub if n["out"] in used_out or n["out"] in outputs]
        if not ext_outs:
            return
        # Skip pure unmerged windows where every internal node escapes (len(sub) == len(ext_outs))
        if require_reducible_shape and len(sub) <= len(ext_outs):
            return
        seen_sets.add(sset)
        windows.append(
            {
                "tag": tag,
                "nodes": sub,
                "node_set": sset,
                "ext_ins": ext_ins,
                "ext_outs": ext_outs,
            }
        )

    # 1. Top-down level cones rooted at maj (L>=k)
    for min_lvl in range(11, 2, -1):
        sub_names = [n["out"] for n in nodes if level[n["out"]] >= min_lvl]
        if len(sub_names) <= 120:
            add_window(f"top_cone_L{min_lvl}", sub_names, require_reducible_shape=False)

    # 2. Backward cones from maj AND from every lossy/size<=2 group
    seeds = ["maj"]
    for g_ins, g_nodes in groups.items():
        if len(g_nodes) <= 2:
            seeds.extend(gn["out"] for gn in g_nodes)

    for seed in seeds:
        q = deque([seed])
        cur: List[str] = []
        cur_set: Set[str] = set()
        while q and len(cur) < 20:
            u = q.popleft()
            if u not in by_out or u in cur_set:
                continue
            for gn in groups[node_to_group[u]]:
                if gn["out"] not in cur_set:
                    cur_set.add(gn["out"])
                    cur.append(gn["out"])
            if 2 <= len(cur) <= 20:
                add_window(f"bwd_group_cone_{seed}_{len(cur)}", cur)
            for inp in by_out[u]["in"]:
                if inp in by_out and inp not in cur_set:
                    q.append(inp)

        q2 = deque([seed])
        cur2: List[str] = []
        cur2_set: Set[str] = set()
        while q2 and len(cur2) < 12:
            u = q2.popleft()
            if u not in by_out or u in cur2_set:
                continue
            cur2_set.add(u)
            cur2.append(u)
            if len(cur2) >= 2:
                add_window(f"bwd_node_cone_{seed}_{len(cur2)}", cur2)
            for inp in by_out[u]["in"]:
                if inp in by_out and inp not in cur2_set:
                    q2.append(inp)

    # 3. Every group + downstream / upstream neighbors where k > n_out
    for g_idx, (g_ins, g_nodes) in enumerate(groups.items()):
        g_outs = [gn["out"] for gn in g_nodes]
        dest_groups = set()
        for o in g_outs:
            for fo in fanouts.get(o, []):
                dest_groups.add(node_to_group[fo])
        for dg in dest_groups:
            dg_outs = [dn["out"] for dn in groups[dg]]
            add_window(f"group_plus_down_{g_idx}", g_outs + dg_outs)
        if 1 <= len(dest_groups) <= 3:
            all_dg = [dn["out"] for dg in dest_groups for dn in groups[dg]]
            if len(g_outs) + len(all_dg) <= 15:
                add_window(f"group_plus_all_down_{g_idx}", g_outs + all_dg)
        up_groups = []
        for x in g_ins:
            if x in node_to_group and node_to_group[x] not in up_groups:
                up_groups.append(node_to_group[x])
        for ug in up_groups:
            ug_outs = [un["out"] for un in groups[ug]]
            add_window(f"up_plus_group_{g_idx}", ug_outs + g_outs)
        if 2 <= len(up_groups) <= 3 and len(g_nodes) <= 2:
            all_ug = [un["out"] for ug in up_groups for un in groups[ug]]
            add_window(f"all_up_plus_lossy_{g_idx}", all_ug + g_outs)
        for ug1, ug2 in itertools.combinations(up_groups, 2):
            comb = [un["out"] for un in groups[ug1]] + [un["out"] for un in groups[ug2]] + g_outs
            if len(comb) <= 12:
                add_window(f"reconv_pair_{g_idx}", comb)

    # 4. Also add single-node + downstream group windows across the entire circuit (4 LUTs -> 3 outs)
    for n in nodes:
        if n["out"] == "maj":
            continue
        fos = fanouts[n["out"]]
        dg = node_to_group[fos[0]]
        if len(fos) == len(groups[dg]):
            dg_outs = [dn["out"] for dn in groups[dg]]
            add_window(f"node_plus_dest_{n['out']}", [n["out"]] + dg_outs)

    return windows


def splice_window_into_circuit(
    orig_inputs: List[str],
    orig_outputs: List[str],
    orig_nodes: List[dict],
    win_node_set: Set[str],
    win_ext_outs: Sequence[str],
    new_win_nodes: Sequence[dict],
    out_path: Path,
) -> None:
    win_out_set = set(win_ext_outs)
    rename: Dict[str, str] = {}
    for idx, wn in enumerate(new_win_nodes):
        if wn["out"] not in win_out_set:
            rename[wn["out"]] = f"__sub_int_{idx}_{wn['out']}"
    mapped_new = [
        {
            "in": [rename.get(x, x) for x in wn["in"]],
            "out": rename.get(wn["out"], wn["out"]),
            "cubes": list(wn["cubes"]),
        }
        for wn in new_win_nodes
    ]

    remaining = [n for n in orig_nodes if n["out"] not in win_node_set]
    all_nodes = remaining + mapped_new
    by_out = {n["out"]: n for n in all_nodes}
    ordered: List[dict] = []
    visited: Set[str] = set(orig_inputs)

    def visit(name: str) -> None:
        if name in visited:
            return
        visited.add(name)
        n = by_out[name]
        for inp in n["in"]:
            visit(inp)
        ordered.append(n)

    for o in orig_outputs:
        visit(o)
    for n in all_nodes:
        visit(n["out"])

    write_blif(out_path, "top", orig_inputs, orig_outputs, ordered)


def process_window(
    w_idx: int,
    win: dict,
    tmp_dir: Path,
    lut6_lib: Path,
    groups: Dict[Tuple[str, ...], List[dict]],
    node_to_group: Dict[str, Tuple[str, ...]],
) -> dict:
    k_orig = len(win["nodes"])
    n_in = len(win["ext_ins"])
    n_out = len(win["ext_outs"])
    w_tag = win["tag"]

    win_blif = tmp_dir / f"win_{w_idx}.blif"
    write_blif(win_blif, "sub", win["ext_ins"], win["ext_outs"], win["nodes"])

    found_nodes: Optional[List[dict]] = None
    found_method: Optional[str] = None
    used_sdc = False
    did_tt = False
    did_sat = False
    did_abc = False

    # 2A: Exact truth-table pruning & 1/2-LUT decomposition
    if n_in <= 14 and n_out == 1 and k_orig >= 2:
        did_tt = True
        out_mat, _ = eval_window_tt(win["nodes"], win["ext_ins"], win["ext_outs"])
        sdc_mask, sdc_cnt = compute_upstream_sdc_mask(win["ext_ins"], groups, node_to_group)
        res_decomp = try_exact_decomposition_1out(
            out_mat[:, 0], np.ones(1 << n_in, dtype=bool), win["ext_ins"], k_orig
        )
        if res_decomp is not None and len(res_decomp) < k_orig:
            found_nodes = res_decomp
            found_method = "exact_decomp_nosdc"
        elif sdc_cnt > 0:
            res_decomp = try_exact_decomposition_1out(
                out_mat[:, 0], sdc_mask, win["ext_ins"], k_orig
            )
            if res_decomp is not None and len(res_decomp) < k_orig:
                found_nodes = res_decomp
                found_method = f"exact_decomp_sdc({sdc_cnt})"
                used_sdc = True

    # 2B: Exact SAT LUT-6 synthesis (compact windows)
    if found_nodes is None and n_in <= 9 and k_orig > n_out and k_orig <= 5:
        out_mat, _ = eval_window_tt(win["nodes"], win["ext_ins"], win["ext_outs"])
        sdc_mask, sdc_cnt = compute_upstream_sdc_mask(win["ext_ins"], groups, node_to_group)
        if int(sdc_mask.sum()) <= 256:
            did_sat = True
            sat_res = try_exact_sat_synthesis(
                out_mat, sdc_mask, win["ext_ins"], win["ext_outs"], k_orig - 1, timeout_s=0.8
            )
            if sat_res is not None and len(sat_res) < k_orig:
                found_nodes = sat_res
                found_method = f"exact_sat_sdc({sdc_cnt})"
                used_sdc = sdc_cnt > 0

    # 2C: Fast ABC window resynthesis
    if found_nodes is None and k_orig <= 60:
        did_abc = True
        out_a = tmp_dir / f"win_{w_idx}_a.blif"
        out_b = tmp_dir / f"win_{w_idx}_b.blif"
        out_c = tmp_dir / f"win_{w_idx}_c.blif"
        cmds = [
            f'read_lut "{lut6_lib}"; read_blif "{win_blif}"; mfs2 -W 8 -M 800 -C 10000 -e -d -a; lutpack -N 6 -Q 5 -S 3 -L 50; write_blif "{out_a}"',
            f'read_lut "{lut6_lib}"; read_blif "{win_blif}"; &get -m; &satlut -N 128 -C 5000; &put; lutpack -N 6 -Q 5 -S 3 -L 50; write_blif "{out_b}"',
            f'read_lut "{lut6_lib}"; read_blif "{win_blif}"; strash; dc2; if -K 6 -a; lutpack -N 6 -Q 5 -S 3 -L 50; write_blif "{out_c}"',
        ]
        cand_paths = [("abc_mfs2_lutpack", out_a), ("abc_satlut", out_b), ("abc_dc2_if", out_c)]
        if n_in <= 11 and n_out <= 2:
            out_d = tmp_dir / f"win_{w_idx}_d.blif"
            cmds.append(
                f'read_lut "{lut6_lib}"; read_blif "{win_blif}"; collapse; strash; dc2; if -K 6 -a; write_blif "{out_d}"'
            )
            cand_paths.append(("abc_collapse_if", out_d))

        try:
            run_abc("; ".join(cmds), timeout=15)
        except subprocess.TimeoutExpired:
            pass

        for mname, cp in cand_paths:
            if not cp.exists():
                continue
            _, _, c_nodes = parse_blif(cp)
            if not c_nodes:
                continue
            max_fi = max((len(x["in"]) for x in c_nodes), default=0)
            if len(c_nodes) < k_orig and max_fi <= 6:
                eq_loc, _ = check_cec(win_blif, cp, timeout=20)
                if eq_loc:
                    found_nodes = c_nodes
                    found_method = mname
                    break

    return {
        "w_idx": w_idx,
        "tag": w_tag,
        "k_orig": k_orig,
        "n_in": n_in,
        "n_out": n_out,
        "did_tt": did_tt,
        "did_sat": did_sat,
        "did_abc": did_abc,
        "found_nodes": found_nodes,
        "found_method": found_method,
        "used_sdc": used_sdc,
    }


def main() -> int:
    t0 = time.time()
    inputs, outputs, nodes = parse_blif(BASELINE_BLIF)
    print(f"Loaded baseline: {len(inputs)} PIs, {len(outputs)} POs, {len(nodes)} LUTs", flush=True)

    groups: Dict[Tuple[str, ...], List[dict]] = defaultdict(list)
    node_to_group: Dict[str, Tuple[str, ...]] = {}
    for n in nodes:
        key = tuple(n["in"])
        groups[key].append(n)
        node_to_group[n["out"]] = key

    tmp_dir = Path(tempfile.mkdtemp(prefix="voter_sub_"))
    lut6_lib = tmp_dir / "lut6.lib"
    lut6_lib.write_text("1 1 1\n2 1 1\n3 1 1\n4 1 1\n5 1 1\n6 1 1\n", encoding="ascii")

    # Phase 1: Truth-table vacuous-input pruning on full network
    pruned_nodes, trimmed_edges = prune_vacuous_inputs(nodes)
    pruned_blif = tmp_dir / "pruned_full.blif"
    write_blif(pruned_blif, "top", inputs, outputs, pruned_nodes)

    _, full_stats_out = run_abc(
        f'read_lut "{lut6_lib}"; read_blif "{pruned_blif}"; print_stats; '
        f'mfs2 -W 10 -M 1000 -C 20000 -e -d -a; print_stats; '
        f'lutpack -N 6 -Q 5 -S 3 -L 50; print_stats; '
        f'&get -m; &satlut -N 128 -C 10000; &put; print_stats; '
        f'write_blif "{tmp_dir / "full_abc.blif"}"',
        timeout=60,
    )
    print(f"Phase 1 global trimmed vacuous edges: {trimmed_edges}", flush=True)
    full_stats = parse_abc_stats(full_stats_out)
    print(f"Phase 1 global ABC stats: {full_stats}", flush=True)

    best_luts = len(nodes)
    best_candidate_info = None

    if full_stats and full_stats["nd"] <= TARGET_LUTS and (tmp_dir / "full_abc.blif").exists():
        _, _, cand_nodes = parse_blif(tmp_dir / "full_abc.blif")
        max_fi = max(len(n["in"]) for n in cand_nodes)
        if max_fi <= 6:
            eq, cec_msg = check_cec(BASELINE_BLIF, tmp_dir / "full_abc.blif")
            if eq:
                best_luts = full_stats["nd"]
                write_blif(BEST_BLIF, "top", inputs, outputs, cand_nodes)
                best_candidate_info = {"source": "global_abc", "nd": best_luts, "cec": cec_msg}

    # Phase 2: Extract localized sub-circuits
    windows = extract_windows(pruned_nodes, inputs, outputs)
    print(f"Extracted {len(windows)} unique reducible-shape localized sub-circuits", flush=True)

    tt_checked = 0
    decomp_hits = 0
    sat_checked = 0
    sat_hits = 0
    abc_checked = 0
    abc_hits = 0
    window_summaries = []

    with ThreadPoolExecutor(max_workers=8) as pool:
        futs = [
            pool.submit(process_window, i, w, tmp_dir, lut6_lib, groups, node_to_group)
            for i, w in enumerate(windows)
        ]
        done_cnt = 0
        for fut in as_completed(futs):
            done_cnt += 1
            res = fut.result()
            if res["did_tt"]:
                tt_checked += 1
            if res["did_sat"]:
                sat_checked += 1
            if res["did_abc"]:
                abc_checked += 1
            if res["found_nodes"] is not None:
                m = res["found_method"] or ""
                if "decomp" in m:
                    decomp_hits += 1
                elif "sat" in m and "abc" not in m:
                    sat_hits += 1
                else:
                    abc_hits += 1

                w = windows[res["w_idx"]]
                cand_full = tmp_dir / f"full_cand_{res['w_idx']}.blif"
                splice_window_into_circuit(
                    inputs,
                    outputs,
                    pruned_nodes,
                    w["node_set"],
                    w["ext_outs"],
                    res["found_nodes"],
                    cand_full,
                )
                _, st_out = run_abc(f'read_blif "{cand_full}"; print_stats', timeout=30)
                st = parse_abc_stats(st_out)
                eq_full, cec_msg = check_cec(BASELINE_BLIF, cand_full, timeout=60)
                _, _, full_c_nodes = parse_blif(cand_full)
                max_fi_full = max((len(x["in"]) for x in full_c_nodes), default=0)
                window_summaries.append(
                    {
                        "tag": res["tag"],
                        "orig_luts": res["k_orig"],
                        "new_luts": len(res["found_nodes"]),
                        "method": m,
                        "used_sdc": res["used_sdc"],
                        "full_nd": st["nd"] if st else None,
                        "max_fanin": max_fi_full,
                        "full_cec_eq": eq_full,
                        "cec_msg": cec_msg,
                    }
                )
                if eq_full and st and st["nd"] < best_luts and max_fi_full <= 6:
                    best_luts = st["nd"]
                    write_blif(BEST_BLIF, "top", inputs, outputs, full_c_nodes)
                    best_candidate_info = {
                        "source": f"{res['tag']}:{m}",
                        "nd": st["nd"],
                        "edge": st["edge"],
                        "lev": st["lev"],
                        "max_fanin": max_fi_full,
                        "cec": cec_msg,
                        "print_stats": st_out.strip(),
                    }
                    print(f"NEW BEST! {best_luts} LUTs via {res['tag']} ({m})", flush=True)
            if done_cnt % 100 == 0 or done_cnt == len(windows):
                print(f"Progress: {done_cnt}/{len(windows)} windows checked ({time.time()-t0:.1f}s)", flush=True)

    elapsed = round(time.time() - t0, 2)
    report = {
        "baseline_blif": str(BASELINE_BLIF),
        "baseline_luts": len(nodes),
        "target_luts": TARGET_LUTS,
        "trimmed_vacuous_edges": trimmed_edges,
        "windows_extracted": len(windows),
        "tt_checked": tt_checked,
        "decomp_hits": decomp_hits,
        "sat_checked": sat_checked,
        "sat_hits": sat_hits,
        "abc_checked": abc_checked,
        "abc_hits": abc_hits,
        "best_luts": best_luts,
        "target_achieved": best_luts <= TARGET_LUTS,
        "best_blif": str(BEST_BLIF) if BEST_BLIF.exists() else None,
        "best_candidate_info": best_candidate_info,
        "winning_windows": window_summaries,
        "elapsed_sec": elapsed,
    }
    RESULT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps({k: v for k, v in report.items() if k != "winning_windows"}, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
