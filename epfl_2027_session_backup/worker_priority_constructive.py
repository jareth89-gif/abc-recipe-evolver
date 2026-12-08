"""Constructive LUT-6 priority encoder experiments (EPFL priority benchmark, 128-to-7+1).

Tests the 5 constructive squad ideas against:
  C:/Users/jaret/.gemini/antigravity/scratch/syndicate-chip-synth/lsils-benchmarks/random_control/priority.aig
Target: <= 68 LUT-6 (beating pr106_priority_size_2027.blif at 69 LUT-6 / 11 lev).
"""

from __future__ import annotations

import json
import re
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Sequence

ABC_EXE = Path(r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\abc.exe")
REF_AIG = Path(
    r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-chip-synth\lsils-benchmarks\random_control\priority.aig"
)
OUT_DIR = Path(r"C:\Users\jaret\.gemini\antigravity\scratch\syndicate-evolution\epfl_idea_workers")
CAND_DIR = OUT_DIR / "candidates"
BEST_BLIF = OUT_DIR / "priority_constructive_best.blif"
RESULT_JSON = OUT_DIR / "priority_constructive_result.json"

PI_NAMES = [f"A[{i}]" for i in range(128)]
PO_NAMES = [f"P[{i}]" for i in range(7)] + ["F"]


def _simplify_cubes(n_vars: int, truth_fn: Callable[[tuple[int, ...]], int]) -> list[str]:
    """Return a compact SOP cover (cubes of '0','1','-') for an n_vars <= 6 boolean function."""
    if n_vars == 0:
        return [" 1"] if truth_fn(()) else []

    ones = []
    for mask in range(1 << n_vars):
        bits = tuple((mask >> (n_vars - 1 - k)) & 1 for k in range(n_vars))
        if truth_fn(bits):
            ones.append(mask)

    if not ones:
        return []
    if len(ones) == (1 << n_vars):
        return ["-" * n_vars + " 1"]

    use_zero = len(ones) > (1 << (n_vars - 1))
    target_set = set(range(1 << n_vars)) - set(ones) if use_zero else set(ones)
    out_char = "0" if use_zero else "1"

    current: set[tuple[int, int]] = {(m, 0) for m in target_set}
    primes: set[tuple[int, int]] = set()
    while current:
        next_level: set[tuple[int, int]] = set()
        used: set[tuple[int, int]] = set()
        by_dc: dict[int, list[tuple[int, int]]] = {}
        for c in current:
            by_dc.setdefault(c[1], []).append(c)
        for dc, group in by_dc.items():
            group_set = {b for b, _ in group}
            for b in group_set:
                for bit in range(n_vars):
                    if dc & (1 << bit):
                        continue
                    nb = b ^ (1 << bit)
                    if nb in group_set:
                        merged = (b & ~(1 << bit), dc | (1 << bit))
                        next_level.add(merged)
                        used.add((b, dc))
                        used.add((nb, dc))
        primes |= current - used
        current = next_level

    remaining = set(target_set)
    selected: list[tuple[int, int]] = []
    prime_cov: dict[tuple[int, int], set[int]] = {}
    for p in primes:
        b, dc = p
        prime_cov[p] = {m for m in target_set if (m & ~dc) == b}

    for m in list(remaining):
        covering = [p for p, cov in prime_cov.items() if m in cov]
        if len(covering) == 1:
            p = covering[0]
            if p not in selected:
                selected.append(p)
                remaining -= prime_cov[p]

    while remaining:
        best_p = max(primes, key=lambda p: len(prime_cov[p] & remaining))
        selected.append(best_p)
        remaining -= prime_cov[best_p]

    cubes: list[str] = []
    for b, dc in selected:
        chars = []
        for k in range(n_vars):
            bit_pos = n_vars - 1 - k
            if dc & (1 << bit_pos):
                chars.append("-")
            elif b & (1 << bit_pos):
                chars.append("1")
            else:
                chars.append("0")
        cubes.append(f"{''.join(chars)} {out_char}")
    return cubes


@dataclass
class Gate:
    inputs: tuple[str, ...]
    cubes: list[str]
    output: str


@dataclass
class Lut6Net:
    model_name: str = "priority"
    gates: list[Gate] = field(default_factory=list)
    _counter: int = 0
    _defined: set[str] = field(default_factory=lambda: set(PI_NAMES))

    def new_wire(self, prefix: str = "n") -> str:
        self._counter += 1
        return f"{prefix}_{self._counter}"

    def add_lut(
        self,
        inputs: Sequence[str],
        truth_fn: Callable[[tuple[int, ...]], int],
        output: str | None = None,
        prefix: str = "n",
    ) -> str:
        inp = tuple(inputs)
        if len(inp) > 6:
            raise ValueError(f"LUT exceeds 6 inputs ({len(inp)}): {inp}")
        if len(set(inp)) != len(inp):
            raise ValueError(f"Duplicate inputs in LUT: {inp}")
        out = output if output is not None else self.new_wire(prefix)
        if out in self._defined:
            raise ValueError(f"Wire {out} already defined")
        self._defined.add(out)
        cubes = _simplify_cubes(len(inp), truth_fn)
        self.gates.append(Gate(inp, cubes, out))
        return out

    def buf(self, sig: str, output: str) -> str:
        return self.add_lut([sig], lambda b: b[0], output=output)

    def inv(self, sig: str, output: str | None = None) -> str:
        return self.add_lut([sig], lambda b: 1 - b[0], output=output)

    def or_tree(
        self,
        signals: Sequence[str],
        invert_inputs: bool = False,
        invert_output: bool = False,
        output: str | None = None,
        prefix: str = "or",
    ) -> str:
        """Build minimum-LUT-6 OR/NOR tree over signals: ceil((len-1)/5) LUTs."""
        cur = list(signals)
        if not cur:
            val = 1 if invert_output else 0
            return self.add_lut([], lambda _: val, output=output, prefix=prefix)
        if len(cur) == 1:
            if invert_inputs != invert_output:
                return self.inv(cur[0], output=output)
            if output is not None:
                return self.buf(cur[0], output=output)
            return cur[0]

        first_layer = True
        while len(cur) > 6:
            nxt: list[str] = []
            i = 0
            while i + 6 <= len(cur):
                chunk = cur[i : i + 6]
                inv_in = invert_inputs if first_layer else False
                w = self.add_lut(
                    chunk,
                    (lambda b, ii=inv_in: int(any((1 - x if ii else x) for x in b))),
                    prefix=prefix,
                )
                nxt.append(w)
                i += 6
            rem = cur[i:]
            if len(rem) >= 2 and (len(nxt) + len(rem) > 6):
                inv_in = invert_inputs if first_layer else False
                w = self.add_lut(
                    rem,
                    (lambda b, ii=inv_in: int(any((1 - x if ii else x) for x in b))),
                    prefix=prefix,
                )
                nxt.append(w)
            else:
                if first_layer and invert_inputs:
                    nxt.extend(self.inv(s) for s in rem)
                else:
                    nxt.extend(rem)
            cur = nxt
            first_layer = False

        inv_in = invert_inputs if first_layer else False
        return self.add_lut(
            cur,
            lambda b, ii=inv_in, io=invert_output: (
                1 - int(any((1 - x if ii else x) for x in b))
                if io
                else int(any((1 - x if ii else x) for x in b))
            ),
            output=output,
            prefix=prefix,
        )

    def reduce_to_k_or_wires(
        self,
        signals: Sequence[str],
        k: int,
        invert_output: bool = False,
        prefix: str = "red",
    ) -> list[str]:
        """Reduce `signals` to <= k positive-polarity OR wires."""
        cur = list(signals)
        while len(cur) > k:
            excess = len(cur) - k
            take = min(6, excess + 1)
            chunk = cur[:take]
            rest = cur[take:]
            is_last = (len(rest) + 1 == k) and (k == 1) and invert_output
            w = self.add_lut(
                chunk,
                (lambda b, io=is_last: 1 - int(any(b)) if io else int(any(b))),
                prefix=prefix,
            )
            cur = rest + [w]
        return cur

    def mux4(
        self,
        s1: str,
        s0: str,
        d0: str | None,
        d1: str | None,
        d2: str | None,
        d3: str | None,
        invert_out: bool = False,
        output: str | None = None,
        prefix: str = "mux4",
    ) -> str:
        slots = [d0, d1, d2, d3]
        if all(d is None for d in slots):
            return self.add_lut([], lambda _: 1 if invert_out else 0, output=output, prefix=prefix)
        unique_data: list[str] = []
        slot_idx: list[int | None] = []
        for d in slots:
            if d is None:
                slot_idx.append(None)
            else:
                if d not in unique_data:
                    unique_data.append(d)
                slot_idx.append(unique_data.index(d))
        inp = [s1, s0] + unique_data

        def _fn(b: tuple[int, ...], s_idx: list[int | None] = slot_idx) -> int:
            sel = b[0] * 2 + b[1]
            idx = s_idx[sel]
            val = 0 if idx is None else b[2 + idx]
            return 1 - val if invert_out else val

        return self.add_lut(inp, _fn, output=output, prefix=prefix)

    def mux3(
        self,
        s1: str,
        s0: str,
        d0: str | None,
        d1: str | None,
        d2: str | None,
        invert_out: bool = False,
        output: str | None = None,
        prefix: str = "mux3",
    ) -> str:
        return self.mux4(s1, s0, d0, d1, d2, d2, invert_out=invert_out, output=output, prefix=prefix)

    def mux2(
        self,
        s: str,
        d0: str | None,
        d1: str | None,
        invert_out: bool = False,
        output: str | None = None,
        prefix: str = "mux2",
    ) -> str:
        if d0 is None and d1 is None:
            return self.add_lut([], lambda _: 1 if invert_out else 0, output=output, prefix=prefix)
        if d0 is None:
            return self.add_lut([s, d1], lambda b: (1 - (b[0] & b[1])) if invert_out else (b[0] & b[1]), output=output, prefix=prefix)  # type: ignore[arg-type]
        if d1 is None:
            return self.add_lut([s, d0], lambda b: (1 - ((1 - b[0]) & b[1])) if invert_out else ((1 - b[0]) & b[1]), output=output, prefix=prefix)  # type: ignore[arg-type]
        if d0 == d1:
            return self.inv(d0, output=output) if invert_out else (self.buf(d0, output=output) if output else d0)
        return self.add_lut(
            [s, d0, d1],
            lambda b: (1 - b[1 + b[0]]) if invert_out else b[1 + b[0]],
            output=output,
            prefix=prefix,
        )

    def to_blif(self) -> str:
        lines = [f".model {self.model_name}"]
        for label, names in [(".inputs", PI_NAMES), (".outputs", PO_NAMES)]:
            line = label
            for nm in names:
                if len(line) + 1 + len(nm) > 76:
                    lines.append(line + " \\")
                    line = " " + nm
                else:
                    line += " " + nm
            lines.append(line)
        for g in self.gates:
            inp_str = " ".join(g.inputs)
            if inp_str:
                lines.append(f".names {inp_str} {g.output}")
            else:
                lines.append(f".names {g.output}")
            lines.extend(g.cubes)
        lines.append(".end")
        return "\n".join(lines) + "\n"


def _emit_select2_from_3_blocks(
    net: Lut6Net,
    b1: Sequence[str],
    b2: Sequence[str],
    b3: Sequence[str],
    out1: str | None = None,
    out0: str | None = None,
    prefix: str = "sel",
) -> tuple[str, str]:
    """Compute 2-bit highest-block selector (s1, s0) over 4 blocks [B0, B1, B2, B3]."""
    # Optimal 6-LUT pairing when each block <= 8 (each takes 1 LUT leaving <=3 wires -> 6 LUTs total!)
    if len(b1) <= 8 and len(b2) <= 8 and len(b3) <= 8 and max(len(b1), len(b2), len(b3)) > 6:
        w1 = net.reduce_to_k_or_wires(b1, 3, prefix=f"{prefix}_b1")
        w2 = net.reduce_to_k_or_wires(b2, 3, prefix=f"{prefix}_b2")
        w3 = net.reduce_to_k_or_wires(b3, 3, prefix=f"{prefix}_b3")
        s1 = net.add_lut(w2 + w3, lambda b: int(any(b)), output=out1, prefix=f"{prefix}_s1")
        n1, n2 = len(w1), len(w2)
        h12 = net.add_lut(
            w1 + w2,
            lambda b, n1=n1: int((not any(b[n1:])) and any(b[:n1])),
            prefix=f"{prefix}_h12",
        )
        s0 = net.add_lut([h12] + w3, lambda b: int(any(b)), output=out0, prefix=f"{prefix}_s0")
        return s1, s0

    def _cap(n: int) -> int:
        return 1 if n <= 6 else 2

    w1 = net.reduce_to_k_or_wires(b1, _cap(len(b1)), prefix=f"{prefix}_b1")
    w2 = net.reduce_to_k_or_wires(b2, _cap(len(b2)), prefix=f"{prefix}_b2")
    w3 = net.reduce_to_k_or_wires(b3, _cap(len(b3)), prefix=f"{prefix}_b3")

    while len(w1) + len(w2) + len(w3) > 6:
        if len(w1) >= len(w2) and len(w1) >= len(w3) and len(w1) > 1:
            w1 = net.reduce_to_k_or_wires(w1, 1, prefix=f"{prefix}_r1")
        elif len(w2) >= len(w3) and len(w2) > 1:
            w2 = net.reduce_to_k_or_wires(w2, 1, prefix=f"{prefix}_r2")
        else:
            w3 = net.reduce_to_k_or_wires(w3, 1, prefix=f"{prefix}_r3")

    s1 = net.add_lut(w2 + w3, lambda b: int(any(b)), output=out1, prefix=f"{prefix}_s1")
    n1, n2 = len(w1), len(w2)
    s0 = net.add_lut(
        w1 + w2 + w3,
        lambda b, n1=n1, n2=n2: int(
            any(b[n1 + n2 :]) or ((not any(b[n1 : n1 + n2])) and any(b[:n1]))
        ),
        output=out0,
        prefix=f"{prefix}_s0",
    )
    return s1, s0


def _emit_pe8_tail(net: Lut6Net, c_bits: Sequence[str], p2_out: str, p1_out: str, p0_out: str) -> None:
    """Compute (P2, P1, P0) on C[1..7] (7 active-high bits) in 3 LUTs."""
    c = list(c_bits)
    c4_7 = [c[k] for k in range(3, len(c))]
    p2 = net.add_lut(c4_7, lambda b: int(any(b)), output=p2_out)

    p1_idx = [k for k in (1, 2, 3, 4, 5, 6) if k < len(c)]
    p1_sigs = [c[k] for k in p1_idx]

    def _p1_fn(b: tuple[int, ...], idxs: list[int] = p1_idx) -> int:
        m = {idx: val for idx, val in zip(idxs, b)}
        if m.get(5, 0) or m.get(6, 0):
            return 1
        if m.get(3, 0) or m.get(4, 0):
            return 0
        return int(bool(m.get(1, 0) or m.get(2, 0)))

    p1 = net.add_lut(p1_sigs, _p1_fn, output=p1_out)

    odd_idx = [k for k in (0, 2, 4, 6) if k < len(c)]
    p0_sigs = [p2, p1] + [c[k] for k in odd_idx]

    def _p0_fn(b: tuple[int, ...], idxs: list[int] = odd_idx) -> int:
        sel = b[0] * 2 + b[1]
        target = sel * 2
        if target in idxs:
            return b[2 + idxs.index(target)]
        return 0

    net.add_lut(p0_sigs, _p0_fn, output=p0_out)


def _emit_F_from_P(net: Lut6Net, p_bits: Sequence[str], a0: str, out_f: str = "F") -> None:
    """Compute F = OR(P[0..6], A[0]) in 2 LUTs."""
    f_hi = net.add_lut(p_bits[3:7], lambda b: int(any(b)), prefix="f_hi")
    net.add_lut([f_hi, p_bits[2], p_bits[1], p_bits[0], a0], lambda b: int(any(b)), output=out_f)


# ==============================================================================
# 0. Baseline 4x4x8 (pr106-equivalent constructive reference, 69 LUT-6)
# ==============================================================================
def build_baseline_4x4x8() -> Lut6Net:
    net = Lut6Net("priority")
    a = PI_NAMES
    p6, p5 = _emit_select2_from_3_blocks(net, a[32:64], a[64:96], a[96:128], out1="P[6]", out0="P[5]", prefix="top")
    m = [net.mux4(p6, p5, a[i], a[32 + i], a[64 + i], a[96 + i], prefix="m") for i in range(1, 32)]
    p4, p3 = _emit_select2_from_3_blocks(net, m[7:15], m[15:23], m[23:31], out1="P[4]", out0="P[3]", prefix="mid")
    c = [
        net.mux4(p4, p3, m[j - 1], m[8 + j - 1], m[16 + j - 1], m[24 + j - 1], prefix="c")
        for j in range(1, 8)
    ]
    _emit_pe8_tail(net, c, "P[2]", "P[1]", "P[0]")
    _emit_F_from_P(net, [f"P[{k}]" for k in range(7)], a[0], "F")
    return net


# ==============================================================================
# 1. Grok 1: Pre-ORing requests inside top-level muxes
# ==============================================================================
def build_grok1_pair_preor_2way() -> Lut6Net:
    """Grok 1A: 2-way top split on P[6], pre-ORing adjacent pairs inside 5-input mux LUTs."""
    net = Lut6Net("priority")
    a = PI_NAMES
    p6 = net.or_tree(a[64:128], output="P[6]", prefix="p6")
    g = [
        net.add_lut(
            [p6, a[2 * k], a[2 * k + 1], a[64 + 2 * k], a[64 + 2 * k + 1]],
            lambda b: (b[3] | b[4]) if b[0] else (b[1] | b[2]),
            prefix="gpre",
        )
        for k in range(1, 32)
    ]
    odd = [net.mux2(p6, a[2 * k + 1], a[64 + 2 * k + 1], prefix="odd") for k in range(32)]

    p5, p4 = _emit_select2_from_3_blocks(net, g[7:15], g[15:23], g[23:31], out1="P[5]", out0="P[4]", prefix="gmid")
    gc = [
        net.mux4(p5, p4, g[j - 1], g[8 + j - 1], g[16 + j - 1], g[24 + j - 1], prefix="gc")
        for j in range(1, 8)
    ]
    _emit_pe8_tail(net, gc, "P[3]", "P[2]", "P[1]")

    om8 = [net.mux4("P[5]", "P[4]", odd[j], odd[8 + j], odd[16 + j], odd[24 + j], prefix="om8") for j in range(8)]
    om2 = [net.mux4("P[3]", "P[2]", om8[j], om8[2 + j], om8[4 + j], om8[6 + j], prefix="om2") for j in range(2)]
    net.mux2("P[1]", om2[0], om2[1], output="P[0]")
    _emit_F_from_P(net, [f"P[{k}]" for k in range(7)], a[0], "F")
    return net


def build_grok1_mid_preor() -> Lut6Net:
    """Grok 1B: 4x32 top split, pre-ORing 4-bit nibbles for P[2] with shared C[1..7] muxes."""
    net = Lut6Net("priority")
    a = PI_NAMES
    p6, p5 = _emit_select2_from_3_blocks(net, a[32:64], a[64:96], a[96:128], out1="P[6]", out0="P[5]", prefix="top")
    m = [net.mux4(p6, p5, a[i], a[32 + i], a[64 + i], a[96 + i], prefix="m") for i in range(1, 32)]
    p4, p3 = _emit_select2_from_3_blocks(net, m[7:15], m[15:23], m[23:31], out1="P[4]", out0="P[3]", prefix="mid")
    n_or = [
        net.or_tree(m[3:7], prefix="nor"),
        net.or_tree(m[11:15], prefix="nor"),
        net.or_tree(m[19:23], prefix="nor"),
        net.or_tree(m[27:31], prefix="nor"),
    ]
    p2 = net.mux4(p4, p3, n_or[0], n_or[1], n_or[2], n_or[3], output="P[2]")
    c = [net.mux4(p4, p3, m[j - 1], m[8 + j - 1], m[16 + j - 1], m[24 + j - 1], prefix="c") for j in range(1, 8)]
    p1 = net.add_lut(
        c[1:7],
        lambda b: 1 if (b[4] or b[5]) else (0 if (b[2] or b[3]) else int(bool(b[0] or b[1]))),
        output="P[1]",
    )
    net.mux4(p2, p1, c[0], c[2], c[4], c[6], output="P[0]")
    _emit_F_from_P(net, [f"P[{k}]" for k in range(7)], a[0], "F")
    return net


def build_grok1_nibble_preor() -> Lut6Net:
    """Grok 1C: Pre-OR 4-bit nibbles (split 128 into 32 nibbles) -> 32-input PE + 32-to-1 local mux."""
    net = Lut6Net("priority")
    a = PI_NAMES
    nib = [net.or_tree(a[4 * k : 4 * k + 4], prefix="nib") for k in range(1, 32)]
    p6, p5 = _emit_select2_from_3_blocks(net, nib[7:15], nib[15:23], nib[23:31], out1="P[6]", out0="P[5]", prefix="ntop")
    nm = [net.mux4(p6, p5, nib[i - 1], nib[8 + i - 1], nib[16 + i - 1], nib[24 + i - 1], prefix="nm") for i in range(1, 8)]
    _emit_pe8_tail(net, nm, "P[4]", "P[3]", "P[2]")
    sel_bits = []
    for j in range(1, 4):
        l1 = [net.mux4("P[3]", "P[2]", a[16 * g + j], a[16 * g + 4 + j], a[16 * g + 8 + j], a[16 * g + 12 + j], prefix="nl1") for g in range(8)]
        l2 = [net.mux4("P[5]", "P[4]", l1[4 * g], l1[4 * g + 1], l1[4 * g + 2], l1[4 * g + 3], prefix="nl2") for g in range(2)]
        sel_bits.append(net.mux2("P[6]", l2[0], l2[1], prefix="nl3"))
    net.add_lut([sel_bits[1], sel_bits[2]], lambda b: int(b[0] or b[1]), output="P[1]")
    net.add_lut([sel_bits[0], sel_bits[1], sel_bits[2]], lambda b: int(b[2] or ((not b[1]) and b[0])), output="P[0]")
    _emit_F_from_P(net, [f"P[{k}]" for k in range(7)], a[0], "F")
    return net


# ==============================================================================
# 2. Grok 2: Shared 6-LUT pairs
# ==============================================================================
def build_grok2_shared_16bit_pairs() -> Lut6Net:
    """Grok 2A: Share 16-bit half-block OR pairs across Stage 1 (P[6], P[5]) and Stage 3 (P[4])."""
    net = Lut6Net("priority")
    a = PI_NAMES
    h1 = net.or_tree(a[32:48], prefix="h1")
    h2 = net.or_tree(a[48:64], prefix="h2")
    h3 = net.or_tree(a[64:80], prefix="h3")
    h4 = net.or_tree(a[80:96], prefix="h4")
    h5 = net.or_tree(a[96:112], prefix="h5")
    h6 = net.or_tree(a[112:128], prefix="h6")

    p6 = net.add_lut([h3, h4, h5, h6], lambda b: int(any(b)), output="P[6]")
    p5 = net.add_lut(
        [h1, h2, h3, h4, h5, h6],
        lambda b: int((b[4] or b[5]) or ((not (b[2] or b[3])) and (b[0] or b[1]))),
        output="P[5]",
    )
    m = [net.mux4(p6, p5, a[i], a[32 + i], a[64 + i], a[96 + i], prefix="m") for i in range(1, 32)]
    h0_hi = net.or_tree(a[16:32], prefix="h0hi")
    p4 = net.mux4(p6, p5, h0_hi, h2, h4, h6, output="P[4]")
    g24 = net.or_tree(m[23:31], prefix="g24")
    g16 = net.or_tree(m[15:23], prefix="g16")
    g08 = net.or_tree(m[7:15], prefix="g08")
    p3 = net.add_lut([g08, g16, g24], lambda b: int(b[2] or ((not b[1]) and b[0])), output="P[3]")
    c = [net.mux4(p4, p3, m[j - 1], m[8 + j - 1], m[16 + j - 1], m[24 + j - 1], prefix="c") for j in range(1, 8)]
    _emit_pe8_tail(net, c, "P[2]", "P[1]", "P[0]")
    _emit_F_from_P(net, [f"P[{k}]" for k in range(7)], a[0], "F")
    return net


def build_grok2_shared_8bit_pairs() -> Lut6Net:
    """Grok 2B: Shared 6-LUT pairs in Stage 3 (s24, s16, s08) feeding both P[4] and P[3]."""
    net = Lut6Net("priority")
    a = PI_NAMES
    p6, p5 = _emit_select2_from_3_blocks(net, a[32:64], a[64:96], a[96:128], out1="P[6]", out0="P[5]", prefix="top")
    m = [net.mux4(p6, p5, a[i], a[32 + i], a[64 + i], a[96 + i], prefix="m") for i in range(1, 32)]
    s24 = net.or_tree(m[23:29], prefix="s24")
    s16 = net.or_tree(m[15:21], prefix="s16")
    s08 = net.or_tree(m[7:13], prefix="s08")
    p4 = net.add_lut([s24, m[29], m[30], s16, m[21], m[22]], lambda b: int(any(b)), output="P[4]")
    h_8_23 = net.add_lut(
        [s08, m[13], m[14], s16, m[21], m[22]],
        lambda b: int((not (b[3] or b[4] or b[5])) and (b[0] or b[1] or b[2])),
        prefix="h823",
    )
    p3 = net.add_lut([h_8_23, s24, m[29], m[30]], lambda b: int(any(b)), output="P[3]")
    c = [net.mux4(p4, p3, m[j - 1], m[8 + j - 1], m[16 + j - 1], m[24 + j - 1], prefix="c") for j in range(1, 8)]
    _emit_pe8_tail(net, c, "P[2]", "P[1]", "P[0]")
    _emit_F_from_P(net, [f"P[{k}]" for k in range(7)], a[0], "F")
    return net


# ==============================================================================
# General Asymmetric / Mixed-Radix Recursive Priority Encoder Engine
# ==============================================================================
def _add_const_offset_to_7bit(
    net: Lut6Net,
    sel_bits: Sequence[str],
    sel_to_offset: dict[int, int],
    local_bits: Sequence[str],
    out_names: Sequence[str],
    prefix: str = "add",
) -> None:
    """Emit P[0..6] = sel_to_offset[sel] + local_bits using 6-LUTs."""
    all_offs = list(sel_to_offset.values())
    align_bits = 0
    while align_bits < 7 and all((off & ((1 << (align_bits + 1)) - 1)) == 0 for off in all_offs):
        align_bits += 1

    for k in range(min(align_bits, len(local_bits))):
        net.buf(local_bits[k], out_names[k])
    for k in range(len(local_bits), align_bits):
        net.add_lut([], lambda _: 0, output=out_names[k])

    rem_local = list(local_bits[align_bits:])
    comb = list(sel_bits) + rem_local
    ns = len(sel_bits)
    if len(comb) <= 6:
        for k in range(align_bits, 7):
            def _bit_fn(b: tuple[int, ...], bit_k: int = k) -> int:
                s_val = 0
                for sb in b[:ns]:
                    s_val = (s_val << 1) | sb
                l_val = 0
                for idx, lb in enumerate(b[ns:]):
                    l_val |= lb << (align_bits + idx)
                base = sel_to_offset.get(s_val, 0)
                return ((base + l_val) >> bit_k) & 1
            net.add_lut(comb, _bit_fn, output=out_names[k], prefix=f"{prefix}_p{k}")
    else:
        base_bits: dict[int, str] = {}
        for k in range(align_bits, 7):
            vals = {((off >> k) & 1) for off in all_offs}
            if len(vals) == 1:
                v = next(iter(vals))
                base_bits[k] = net.add_lut([], lambda _, v=v: v, prefix=f"{prefix}_c{k}")
            else:
                def _base_fn(b: tuple[int, ...], bit_k: int = k) -> int:
                    s_val = 0
                    for sb in b:
                        s_val = (s_val << 1) | sb
                    return (sel_to_offset.get(s_val, 0) >> bit_k) & 1
                base_bits[k] = net.add_lut(sel_bits, _base_fn, prefix=f"{prefix}_b{k}")

        carry: str | None = None
        for k in range(align_bits, 7):
            bk = base_bits[k]
            lk = local_bits[k] if k < len(local_bits) else None
            if lk is None and carry is None:
                net.buf(bk, out_names[k])
            elif lk is None and carry is not None:
                net.add_lut([bk, carry], lambda b: b[0] ^ b[1], output=out_names[k])
                if k < 6:
                    carry = net.add_lut([bk, carry], lambda b: b[0] & b[1], prefix=f"{prefix}_cy{k}")
            elif lk is not None and carry is None:
                net.add_lut([bk, lk], lambda b: b[0] ^ b[1], output=out_names[k])
                if k < 6:
                    carry = net.add_lut([bk, lk], lambda b: b[0] & b[1], prefix=f"{prefix}_cy{k}")
            else:
                assert lk is not None and carry is not None
                net.add_lut([bk, lk, carry], lambda b: b[0] ^ b[1] ^ b[2], output=out_names[k])
                if k < 6:
                    carry = net.add_lut(
                        [bk, lk, carry],
                        lambda b: int((b[0] + b[1] + b[2]) >= 2),
                        prefix=f"{prefix}_cy{k}",
                    )


def _encode_small_pe(
    net: Lut6Net,
    bits_from_1: Sequence[str],
    out_names: Sequence[str] | None = None,
    prefix: str = "pe",
) -> list[str]:
    """Encode local priority index over [0, len(bits_from_1)] where bit 0 is omitted."""
    n = len(bits_from_1)
    width = max(1, n.bit_length())
    outs = [net.new_wire(f"{prefix}_b{k}") for k in range(width)] if out_names is None else list(out_names)

    if n <= 6:
        for k in range(width):
            def _fn(b: tuple[int, ...], bit_k: int = k) -> int:
                for idx in range(len(b) - 1, -1, -1):
                    if b[idx]:
                        return ((idx + 1) >> bit_k) & 1
                return 0
            net.add_lut(bits_from_1, _fn, output=outs[k], prefix=prefix)
        return outs

    if n == 7:
        _emit_pe8_tail(net, bits_from_1, outs[2], outs[1], outs[0])
        return outs

    b0_sz = 1 << (width - 2)
    b1 = [bits_from_1[i - 1] for i in range(b0_sz, min(2 * b0_sz, n + 1))]
    b2 = [bits_from_1[i - 1] for i in range(2 * b0_sz, min(3 * b0_sz, n + 1))]
    b3 = [bits_from_1[i - 1] for i in range(3 * b0_sz, n + 1)]
    if not b3:
        half = 1 << (width - 1)
        s_hi = net.or_tree(bits_from_1[half - 1 :], output=outs[width - 1], prefix=f"{prefix}_hi")
        lo_m = []
        for i in range(1, half):
            hi_idx = half + i - 1
            if hi_idx < n:
                lo_m.append(net.mux2(s_hi, bits_from_1[i - 1], bits_from_1[hi_idx], prefix=f"{prefix}_m2"))
            else:
                lo_m.append(net.add_lut([s_hi, bits_from_1[i - 1]], lambda b: int((not b[0]) and b[1]), prefix=f"{prefix}_g2"))
        _encode_small_pe(net, lo_m, outs[: width - 1], prefix=f"{prefix}_sub")
        return outs

    s1, s0 = _emit_select2_from_3_blocks(net, b1, b2, b3, out1=outs[width - 1], out0=outs[width - 2], prefix=f"{prefix}_sel")
    sub_m = []
    for j in range(1, b0_sz):
        d0 = bits_from_1[j - 1]
        d1 = bits_from_1[b0_sz + j - 1] if (b0_sz + j - 1) < n else None
        d2 = bits_from_1[2 * b0_sz + j - 1] if (2 * b0_sz + j - 1) < n else None
        d3 = bits_from_1[3 * b0_sz + j - 1] if (3 * b0_sz + j - 1) < n else None
        sub_m.append(net.mux4(s1, s0, d0, d1, d2, d3, prefix=f"{prefix}_m4"))
    _encode_small_pe(net, sub_m, outs[: width - 2], prefix=f"{prefix}_sub")
    return outs


def build_asymmetric_top_split(blocks: tuple[int, ...], name_tag: str) -> Lut6Net:
    """Grok 3 / Codex general top-level k-way split (k in 2..6) with arbitrary block sizes summing to 128."""
    assert sum(blocks) == 128, f"Blocks must sum to 128, got {blocks}"
    if blocks == (32, 32, 32, 32):
        return build_baseline_4x4x8()

    k = len(blocks)
    net = Lut6Net("priority")
    a = PI_NAMES

    starts = []
    cur = 0
    for sz in blocks:
        starts.append(cur)
        cur += sz
    b_slices = [a[starts[j] : starts[j] + blocks[j]] for j in range(k)]

    if k == 2:
        s1 = net.or_tree(b_slices[1], prefix=f"{name_tag}_s0")
        s_bits = [s1]
        max_b = max(blocks)
        m = []
        for j in range(1, max_b):
            i0 = starts[0] + j if j < blocks[0] else None
            i1 = starts[1] + j if j < blocks[1] else None
            if i0 is not None and i1 is not None:
                m.append(net.mux2(s1, a[i0], a[i1], prefix=f"{name_tag}_m"))
            elif i0 is not None:
                m.append(net.add_lut([s1, a[i0]], lambda b: int((not b[0]) and b[1]), prefix=f"{name_tag}_m"))
            else:
                assert i1 is not None
                m.append(net.add_lut([s1, a[i1]], lambda b: int(b[0] and b[1]), prefix=f"{name_tag}_m"))
        sel_map = {0: starts[0], 1: starts[1]}
    elif k == 3:
        w1 = net.or_tree(b_slices[1], prefix=f"{name_tag}_o1")
        w2 = net.or_tree(b_slices[2], prefix=f"{name_tag}_o2")
        s1, s0 = w2, w1
        s_bits = [s1, s0]
        max_b = max(blocks)
        m = [
            net.mux3(
                s1,
                s0,
                a[starts[0] + j] if j < blocks[0] else None,
                a[starts[1] + j] if j < blocks[1] else None,
                a[starts[2] + j] if j < blocks[2] else None,
                prefix=f"{name_tag}_m",
            )
            for j in range(1, max_b)
        ]
        sel_map = {0: starts[0], 1: starts[1], 2: starts[2], 3: starts[2]}
    elif k == 4:
        s1, s0 = _emit_select2_from_3_blocks(net, b_slices[1], b_slices[2], b_slices[3], prefix=f"{name_tag}_sel")
        s_bits = [s1, s0]
        max_b = max(blocks)
        m = [
            net.mux4(
                s1,
                s0,
                a[starts[0] + j] if j < blocks[0] else None,
                a[starts[1] + j] if j < blocks[1] else None,
                a[starts[2] + j] if j < blocks[2] else None,
                a[starts[3] + j] if j < blocks[3] else None,
                prefix=f"{name_tag}_m",
            )
            for j in range(1, max_b)
        ]
        sel_map = {g: starts[g] for g in range(4)}
    elif k in (5, 6):
        ors = [net.or_tree(b_slices[g], prefix=f"{name_tag}_o{g}") for g in range(1, k)]
        def _sel_bit(bit_pos: int) -> Callable[[tuple[int, ...]], int]:
            def _fn(b: tuple[int, ...]) -> int:
                for idx in range(len(b) - 1, -1, -1):
                    if b[idx]:
                        return ((idx + 1) >> bit_pos) & 1
                return 0
            return _fn
        s2 = net.add_lut(ors, _sel_bit(2), prefix=f"{name_tag}_s2")
        s1 = net.add_lut(ors, _sel_bit(1), prefix=f"{name_tag}_s1")
        s0 = net.add_lut(ors, _sel_bit(0), prefix=f"{name_tag}_s0")
        s_bits = [s2, s1, s0]
        max_b = max(blocks)
        m = []
        for j in range(1, max_b):
            ds = [a[starts[g] + j] if j < blocks[g] else None for g in range(k)]
            while len(ds) < 6:
                ds.append(None)
            lo4 = net.mux4(s1, s0, ds[0], ds[1], ds[2], ds[3], prefix=f"{name_tag}_ml")
            if k == 5:
                m.append(net.mux2(s2, lo4, ds[4], prefix=f"{name_tag}_mh"))
            else:
                hi2 = net.mux2(s0, ds[4], ds[5], prefix=f"{name_tag}_mr")
                m.append(net.mux2(s2, lo4, hi2, prefix=f"{name_tag}_mh"))
        sel_map = {g: starts[g] for g in range(k)}
    else:
        raise ValueError(f"Unsupported k={k}")

    local_bits = _encode_small_pe(net, m, prefix=f"{name_tag}_loc")
    p_outs = [f"P[{i}]" for i in range(7)]
    _add_const_offset_to_7bit(net, s_bits, sel_map, local_bits, p_outs, prefix=f"{name_tag}_add")
    _emit_F_from_P(net, p_outs, a[0], "F")
    return net


def build_asymmetric_stage3(mid_blocks: tuple[int, int, int, int], name_tag: str) -> Lut6Net:
    """Grok 3: Uniform 4x32 top split, asymmetric 4-way split on the 32-bit subproblem."""
    assert sum(mid_blocks) == 32
    net = Lut6Net("priority")
    a = PI_NAMES
    p6, p5 = _emit_select2_from_3_blocks(net, a[32:64], a[64:96], a[96:128], out1="P[6]", out0="P[5]", prefix="top")
    m = [net.mux4(p6, p5, a[i], a[32 + i], a[64 + i], a[96 + i], prefix="m") for i in range(1, 32)]

    starts = []
    cur = 0
    for sz in mid_blocks:
        starts.append(cur)
        cur += sz

    b_slices = [
        [m[idx - 1] for idx in range(max(1, starts[g]), starts[g] + mid_blocks[g])]
        for g in range(4)
    ]
    s1, s0 = _emit_select2_from_3_blocks(net, b_slices[1], b_slices[2], b_slices[3], prefix=f"{name_tag}_sel")
    max_b = max(mid_blocks)
    c = [
        net.mux4(
            s1,
            s0,
            m[starts[0] + j - 1] if j < mid_blocks[0] else None,
            m[starts[1] + j - 1] if j < mid_blocks[1] else None,
            m[starts[2] + j - 1] if j < mid_blocks[2] else None,
            m[starts[3] + j - 1] if j < mid_blocks[3] else None,
            prefix=f"{name_tag}_c",
        )
        for j in range(1, max_b)
    ]
    loc = _encode_small_pe(net, c, prefix=f"{name_tag}_loc")
    sel_map = {g: starts[g] for g in range(4)}

    align_bits = 0
    while align_bits < 5 and all((starts[g] & ((1 << (align_bits + 1)) - 1)) == 0 for g in range(4)):
        align_bits += 1
    for bit_k in range(min(align_bits, len(loc))):
        net.buf(loc[bit_k], f"P[{bit_k}]")
    rem_loc = loc[align_bits:]
    comb = [s1, s0] + rem_loc
    if len(comb) <= 6:
        for bit_k in range(align_bits, 5):
            def _fn(b: tuple[int, ...], bk: int = bit_k) -> int:
                sv = b[0] * 2 + b[1]
                lv = 0
                for idx, lb in enumerate(b[2:]):
                    lv |= lb << (align_bits + idx)
                return ((sel_map[sv] + lv) >> bk) & 1
            net.add_lut(comb, _fn, output=f"P[{bit_k}]")
    else:
        base_b = [
            net.add_lut([s1, s0], lambda b, bk=bit_k: (sel_map[b[0] * 2 + b[1]] >> bk) & 1, prefix=f"{name_tag}_bb")
            for bit_k in range(align_bits, 5)
        ]
        carry: str | None = None
        for idx, bit_k in enumerate(range(align_bits, 5)):
            bk_sig = base_b[idx]
            lk_sig = loc[bit_k] if bit_k < len(loc) else None
            if lk_sig is None and carry is None:
                net.buf(bk_sig, f"P[{bit_k}]")
            elif lk_sig is None and carry is not None:
                net.add_lut([bk_sig, carry], lambda b: b[0] ^ b[1], output=f"P[{bit_k}]")
                if bit_k < 4:
                    carry = net.add_lut([bk_sig, carry], lambda b: b[0] & b[1], prefix=f"{name_tag}_cy")
            elif lk_sig is not None and carry is None:
                net.add_lut([bk_sig, lk_sig], lambda b: b[0] ^ b[1], output=f"P[{bit_k}]")
                if bit_k < 4:
                    carry = net.add_lut([bk_sig, lk_sig], lambda b: b[0] & b[1], prefix=f"{name_tag}_cy")
            else:
                assert lk_sig is not None and carry is not None
                net.add_lut([bk_sig, lk_sig, carry], lambda b: b[0] ^ b[1] ^ b[2], output=f"P[{bit_k}]")
                if bit_k < 4:
                    carry = net.add_lut([bk_sig, lk_sig, carry], lambda b: int((b[0] + b[1] + b[2]) >= 2), prefix=f"{name_tag}_cy")

    _emit_F_from_P(net, [f"P[{k}]" for k in range(7)], a[0], "F")
    return net


# ==============================================================================
# 3. Codex/Claude Code: 3-input leaf groups & mixed radix-3/4/5/6 priority encoder
# ==============================================================================
def build_codex_3leaf_43groups() -> Lut6Net:
    """Codex 3-input leaf groups: 42 groups of 3 + 2 bits = 43 groups -> mixed-radix encoder."""
    net = Lut6Net("priority")
    a = PI_NAMES
    g_or = [net.or_tree(a[3 * k : min(128, 3 * k + 3)], prefix="g3") for k in range(1, 43)]
    g_bits = _encode_small_pe(net, g_or, prefix="gidx")  # 6 bits: 0..42
    leaf_sel = []
    for off in (1, 2):
        lvl1 = []
        for q in range(11):
            ds = []
            for r in range(4):
                grp = 4 * q + r
                idx = 3 * grp + off
                ds.append(a[idx] if grp < 43 and idx < 128 else None)
            lvl1.append(net.mux4(g_bits[1], g_bits[0], ds[0], ds[1], ds[2], ds[3], prefix="l3_1"))
        lvl2 = [
            net.mux4(g_bits[3], g_bits[2], lvl1[0], lvl1[1], lvl1[2], lvl1[3], prefix="l3_2a"),
            net.mux4(g_bits[3], g_bits[2], lvl1[4], lvl1[5], lvl1[6], lvl1[7], prefix="l3_2b"),
            net.mux4(g_bits[3], g_bits[2], lvl1[8], lvl1[9], lvl1[10], None, prefix="l3_2c"),
        ]
        leaf_sel.append(net.mux3(g_bits[5], g_bits[4], lvl2[0], lvl2[1], lvl2[2], prefix="l3_3"))

    r1 = leaf_sel[1]
    r0 = net.add_lut([leaf_sel[0], leaf_sel[1]], lambda b: int((not b[1]) and b[0]), prefix="r0")
    # P = 3 * (g[5..3]*8 + g[2..0]) + (2*r1 + r0)
    for k in range(3):
        net.add_lut(
            [g_bits[2], g_bits[1], g_bits[0], r1, r0],
            lambda b, bk=k: ((3 * (b[0] * 4 + b[1] * 2 + b[2]) + (b[3] * 2 + b[4])) >> bk) & 1,
            output=f"P[{k}]",
        )
    cy3 = net.add_lut(
        [g_bits[2], g_bits[1], g_bits[0], r1, r0],
        lambda b: ((3 * (b[0] * 4 + b[1] * 2 + b[2]) + (b[3] * 2 + b[4])) >> 3) & 1,
        prefix="cy3",
    )
    cy4 = net.add_lut(
        [g_bits[2], g_bits[1], g_bits[0], r1, r0],
        lambda b: ((3 * (b[0] * 4 + b[1] * 2 + b[2]) + (b[3] * 2 + b[4])) >> 4) & 1,
        prefix="cy4",
    )
    for k in range(3, 7):
        net.add_lut(
            [g_bits[5], g_bits[4], g_bits[3], cy4, cy3],
            lambda b, bk=k - 3: ((3 * (b[0] * 4 + b[1] * 2 + b[2]) + b[3] * 2 + b[4]) >> bk) & 1,
            output=f"P[{k}]",
        )
    _emit_F_from_P(net, [f"P[{k}]" for k in range(7)], a[0], "F")
    return net


def build_codex_mixed_radix_4_4_3_3() -> Lut6Net:
    """Codex mixed-radix (4, 4, 3, 3): top 4x32, mid 4x8 -> 8-bit leaf via 3-input leaf groups."""
    net = Lut6Net("priority")
    a = PI_NAMES
    p6, p5 = _emit_select2_from_3_blocks(net, a[32:64], a[64:96], a[96:128], out1="P[6]", out0="P[5]", prefix="top")
    m = [net.mux4(p6, p5, a[i], a[32 + i], a[64 + i], a[96 + i], prefix="m") for i in range(1, 32)]
    p4, p3 = _emit_select2_from_3_blocks(net, m[7:15], m[15:23], m[23:31], out1="P[4]", out0="P[3]", prefix="mid")
    c = [net.mux4(p4, p3, m[j - 1], m[8 + j - 1], m[16 + j - 1], m[24 + j - 1], prefix="c") for j in range(1, 8)]
    g1 = net.or_tree(c[2:5], prefix="c3g1")  # C[3..5] -> base 3
    g2 = net.or_tree(c[5:7], prefix="c3g2")  # C[6..7] -> base 6
    # Offset +2 inside 3-group: C[2] (grp 0), C[5] (grp 1), None (grp 2)
    d2 = net.mux3(g2, g1, c[1], c[4], None, prefix="d2")
    # Offset +1 inside 3-group: C[1] (grp 0), C[4] (grp 1), C[7] (grp 2)
    d1 = net.mux3(g2, g1, c[0], c[3], c[6], prefix="d1")
    for k in range(3):
        net.add_lut(
            [g2, g1, d2, d1],
            lambda b, bk=k: ((3 * (2 if b[0] else (1 if b[1] else 0)) + (2 if b[2] else b[3])) >> bk) & 1,
            output=f"P[{k}]",
        )
    _emit_F_from_P(net, [f"P[{k}]" for k in range(7)], a[0], "F")
    return net


# ==============================================================================
# 5. Quinn: Recursion flattening (flatter wide-OR / direct-encoded stages)
# ==============================================================================
def build_quinn_flat_8x16() -> Lut6Net:
    """Quinn 5A: Flatten Stage 1+2+3 into 8-way 16-bit blocks -> direct (P[6], P[5], P[4]) + 8-to-1 mux."""
    net = Lut6Net("priority")
    a = PI_NAMES
    g = [net.or_tree(a[16 * k : 16 * k + 16], prefix=f"g16_{k}") for k in range(1, 8)]
    _emit_pe8_tail(net, g, "P[6]", "P[5]", "P[4]")
    m = []
    for j in range(1, 16):
        lo = net.mux4("P[5]", "P[4]", a[j], a[16 + j], a[32 + j], a[48 + j], prefix="mlo")
        hi = net.mux4("P[5]", "P[4]", a[64 + j], a[80 + j], a[96 + j], a[112 + j], prefix="mhi")
        m.append(net.mux2("P[6]", lo, hi, prefix="m16"))
    _encode_small_pe(net, m, ["P[0]", "P[1]", "P[2]", "P[3]"], prefix="pe16")
    _emit_F_from_P(net, [f"P[{k}]" for k in range(7)], a[0], "F")
    return net


def build_quinn_flat_32_tail() -> Lut6Net:
    """Quinn 5B: 4x32 top split, flattened wide-OR direct-encoded 32-bit tail for P[4..0]."""
    net = Lut6Net("priority")
    a = PI_NAMES
    p6, p5 = _emit_select2_from_3_blocks(net, a[32:64], a[64:96], a[96:128], out1="P[6]", out0="P[5]", prefix="top")
    m = [net.mux4(p6, p5, a[i], a[32 + i], a[64 + i], a[96 + i], prefix="m") for i in range(1, 32)]
    q = [net.or_tree(m[4 * k - 1 : 4 * k + 3], prefix="q4") for k in range(1, 8)]
    _emit_pe8_tail(net, q, "P[4]", "P[3]", "P[2]")
    c_low = []
    for j in range(1, 4):
        lo = net.mux4("P[3]", "P[2]", m[j - 1], m[4 + j - 1], m[8 + j - 1], m[12 + j - 1], prefix="qlo")
        hi = net.mux4("P[3]", "P[2]", m[16 + j - 1], m[20 + j - 1], m[24 + j - 1], m[28 + j - 1], prefix="qhi")
        c_low.append(net.mux2("P[4]", lo, hi, prefix="qfin"))
    net.add_lut([c_low[1], c_low[2]], lambda b: int(b[0] or b[1]), output="P[1]")
    net.add_lut([c_low[0], c_low[1], c_low[2]], lambda b: int(b[2] or ((not b[1]) and b[0])), output="P[0]")
    _emit_F_from_P(net, [f"P[{k}]" for k in range(7)], a[0], "F")
    return net


def build_quinn_flat_f_direct() -> Lut6Net:
    """Quinn 5C: 4x32x8 with direct flattened OR(A[0..31]) for F instead of P-based F."""
    net = Lut6Net("priority")
    a = PI_NAMES
    p6, p5 = _emit_select2_from_3_blocks(net, a[32:64], a[64:96], a[96:128], out1="P[6]", out0="P[5]", prefix="top")
    m = [net.mux4(p6, p5, a[i], a[32 + i], a[64 + i], a[96 + i], prefix="m") for i in range(1, 32)]
    p4, p3 = _emit_select2_from_3_blocks(net, m[7:15], m[15:23], m[23:31], out1="P[4]", out0="P[3]", prefix="mid")
    c = [net.mux4(p4, p3, m[j - 1], m[8 + j - 1], m[16 + j - 1], m[24 + j - 1], prefix="c") for j in range(1, 8)]
    _emit_pe8_tail(net, c, "P[2]", "P[1]", "P[0]")
    w0 = net.reduce_to_k_or_wires(a[0:32], 4, prefix="f0")
    net.add_lut(w0 + [p6, p5], lambda b: int(any(b)), output="F")
    return net


# ==============================================================================
# Runner & ABC Verification
# ==============================================================================
def verify_with_abc(blif_path: Path) -> dict:
    p_fwd = blif_path.as_posix()
    aig_fwd = REF_AIG.as_posix()
    cmd = f"read {p_fwd}; print_stats; cec {aig_fwd} {p_fwd}"
    proc = subprocess.run([str(ABC_EXE), "-c", cmd], capture_output=True, text=True, check=False)
    out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    nd_match = re.search(r"nd\s*=\s*(\d+)", out)
    lev_match = re.search(r"lev\s*=\s*(\d+)", out)
    edge_match = re.search(r"edge\s*=\s*(\d+)", out)
    eq = "Networks are equivalent" in out
    cec_line = next(
        (ln.strip() for ln in out.splitlines() if "Networks are" in ln or "NOT EQUIVALENT" in ln or "Error" in ln),
        "",
    )
    return {
        "exit_code": proc.returncode,
        "nd": int(nd_match.group(1)) if nd_match else None,
        "lev": int(lev_match.group(1)) if lev_match else None,
        "edge": int(edge_match.group(1)) if edge_match else None,
        "equivalent": eq,
        "cec_line": cec_line,
    }


def main() -> None:
    CAND_DIR.mkdir(parents=True, exist_ok=True)

    candidates: list[tuple[str, str, Callable[[], Lut6Net]]] = [
        ("Baseline", "baseline_4x4x8", build_baseline_4x4x8),
        # Grok 1: pre-ORing requests inside top-level muxes
        ("Grok 1", "grok1_pair_preor_2way", build_grok1_pair_preor_2way),
        ("Grok 1", "grok1_mid_preor", build_grok1_mid_preor),
        ("Grok 1", "grok1_nibble_preor", build_grok1_nibble_preor),
        # Grok 2: shared 6-LUT pairs
        ("Grok 2", "grok2_shared_16bit_pairs", build_grok2_shared_16bit_pairs),
        ("Grok 2", "grok2_shared_8bit_pairs", build_grok2_shared_8bit_pairs),
        # Codex/Claude Code: 3-input leaf groups & mixed radix-3/4/5/6
        ("Codex/Claude Code", "codex_3leaf_43groups", build_codex_3leaf_43groups),
        ("Codex/Claude Code", "codex_mixed_radix_4_4_3_3", build_codex_mixed_radix_4_4_3_3),
        ("Codex/Claude Code", "codex_mixed_radix_5_24_28", lambda: build_asymmetric_top_split((24, 24, 24, 28, 28), "mr_5")),
        ("Codex/Claude Code", "codex_mixed_radix_5_28_25", lambda: build_asymmetric_top_split((28, 25, 25, 25, 25), "mr_556")),
        ("Codex/Claude Code", "codex_mixed_radix_6_22", lambda: build_asymmetric_top_split((23, 21, 21, 21, 21, 21), "mr_6")),
        ("Codex/Claude Code", "codex_radix_3_top", lambda: build_asymmetric_top_split((44, 42, 42), "r3")),
        # Grok 3: asymmetric recursive mux splits
        ("Grok 3", "grok3_asym_30_32_33_33", lambda: build_asymmetric_top_split((30, 32, 33, 33), "g3_a")),
        ("Grok 3", "grok3_asym_24_32_36_36", lambda: build_asymmetric_top_split((24, 32, 36, 36), "g3_b")),
        ("Grok 3", "grok3_asym_35_31_31_31", lambda: build_asymmetric_top_split((35, 31, 31, 31), "g3_c")),
        ("Grok 3", "grok3_asym_50_26_26_26", lambda: build_asymmetric_top_split((50, 26, 26, 26), "g3_d")),
        ("Grok 3", "grok3_asym_64_32_32", lambda: build_asymmetric_top_split((64, 32, 32), "g3_e")),
        ("Grok 3", "grok3_asym_32_32_64", lambda: build_asymmetric_top_split((32, 32, 64), "g3_f")),
        ("Grok 3", "grok3_asym_64_64", lambda: build_asymmetric_top_split((64, 64), "g3_g")),
        ("Grok 3", "grok3_stage3_14_6_6_6", lambda: build_asymmetric_stage3((14, 6, 6, 6), "g3_s3a")),
        ("Grok 3", "grok3_stage3_11_7_7_7", lambda: build_asymmetric_stage3((11, 7, 7, 7), "g3_s3b")),
        ("Grok 3", "grok3_stage3_16_6_5_5", lambda: build_asymmetric_stage3((16, 6, 5, 5), "g3_s3c")),
        # Quinn: recursion flattening
        ("Quinn", "quinn_flat_8x16", build_quinn_flat_8x16),
        ("Quinn", "quinn_flat_32_tail", build_quinn_flat_32_tail),
        ("Quinn", "quinn_flat_f_direct", build_quinn_flat_f_direct),
    ]

    results = []
    best_eq: dict | None = None

    for idea, name, builder in candidates:
        net = builder()
        blif_path = CAND_DIR / f"{name}.blif"
        blif_path.write_text(net.to_blif(), encoding="utf-8")
        abc_res = verify_with_abc(blif_path)
        rec = {
            "idea": idea,
            "name": name,
            "blif_path": str(blif_path),
            "emitted_luts": len(net.gates),
            "nd": abc_res["nd"],
            "lev": abc_res["lev"],
            "edge": abc_res["edge"],
            "equivalent": abc_res["equivalent"],
            "cec_line": abc_res["cec_line"],
        }
        results.append(rec)
        print(
            f"[{idea:17s}] {name:28s} | emitted={len(net.gates):3d} | abc nd={str(abc_res['nd']):>3s} lev={str(abc_res['lev']):>2s} | {abc_res['cec_line']}"
        )
        if abc_res["equivalent"] and abc_res["nd"] is not None:
            if best_eq is None or (abc_res["nd"], abc_res["lev"]) < (best_eq["nd"], best_eq["lev"]):
                best_eq = rec

    saved_best = False
    if best_eq is not None and best_eq["nd"] <= 68:
        BEST_BLIF.write_text(Path(best_eq["blif_path"]).read_text(encoding="utf-8"), encoding="utf-8")
        saved_best = True
    elif BEST_BLIF.exists():
        BEST_BLIF.unlink()

    summary = {
        "baseline_target_nd": 68,
        "pr106_nd": 69,
        "best_equivalent": best_eq,
        "saved_best_blif": str(BEST_BLIF) if saved_best else None,
        "results": results,
    }
    RESULT_JSON.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nBest equivalent: {best_eq}")
    print(f"Saved best <= 68 BLIF: {saved_best}")
    print(f"Results written to: {RESULT_JSON}")


if __name__ == "__main__":
    main()
