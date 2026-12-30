#!/usr/bin/env python3
"""Exact Algebraic Clifford+T Circuit Verifier.

Zero external dependencies (Python 3 standard library only).
Zero floating-point arithmetic anywhere.

Two exact verification engines:
1. EXACT_CYCLOTOMIC_FULL_UNITARY:
   Simulates every computational basis column |x> (x in 0..2^n-1) in the canonical
   reduced dyadic cyclotomic ring Z[1/2, omega_8], where omega_8 = exp(i*pi/4),
   omega_8^4 = -1, and 1/sqrt(2) = (omega_8 - omega_8^3)/2.
   Checks exact equality of all 2^n x 2^n unitary entries (reporting exact global
   phase omega_8^k, k in 0..7, or exact mismatch).
2. EXACT_PATHSUM_ALGEBRAIC:
   Exact symbolic sum-over-paths over Z_8 + exact Boolean ANF over F_2 covering
   ALL 2^n arbitrary inputs simultaneously (exact for arbitrary width n, including
   n = 14, 15, 19 where 2^19 = 524,288). Eliminates paired Hadamard path variables
   causally via (1/2) * sum_{u in {0,1}} (-1)^{u*(v + f)} = [v = f], verifies that
   all remaining phase terms vanish modulo 8 up to a single global constant k mod 8,
   and verifies exact equality of all n output Boolean ANF polynomials against the
   canonical reference circuit.

Strict compliance checks enforced on every candidate:
- Primitive Clifford+T gate whitelist ONLY: {cx, h, t, tdg, s, sdg, x, y, z}.
- Rejects ccx, cz, swap, rx, ry, rz, u1, u2, u3, measure, reset, barrier, opaque,
  custom gates, duplicate operands, out-of-range qubits, extra ancilla wires.
- Exact gate counts, DAG T-depth (standard ASAP dependency clock), commutation-aware
  T-depth, ASAP total depth, and CNOT depth.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# Exact dyadic cyclotomic ring Z[1/2, omega_8]
# Represented as canonical reduced tuple (a0, a1, a2, a3, k) meaning
# (a0 + a1*w + a2*w^2 + a3*w^3) / 2^k, with k >= 0 and either all a_j == 0 (k=0)
# or k == 0 or at least one a_j is odd.
# ---------------------------------------------------------------------------

Cyc = Tuple[int, int, int, int, int]
CYC_ZERO: Cyc = (0, 0, 0, 0, 0)
CYC_ONE: Cyc = (1, 0, 0, 0, 0)


def cyc_reduce(a0: int, a1: int, a2: int, a3: int, k: int) -> Cyc:
    if a0 == 0 and a1 == 0 and a2 == 0 and a3 == 0:
        return CYC_ZERO
    while k > 0 and ((a0 | a1 | a2 | a3) & 1) == 0:
        a0 >>= 1
        a1 >>= 1
        a2 >>= 1
        a3 >>= 1
        k -= 1
    if k < 0:
        s = -k
        return (a0 << s, a1 << s, a2 << s, a3 << s, 0)
    return (a0, a1, a2, a3, k)


def cyc_add(x: Cyc, y: Cyc) -> Cyc:
    if x == CYC_ZERO:
        return y
    if y == CYC_ZERO:
        return x
    x0, x1, x2, x3, xk = x
    y0, y1, y2, y3, yk = y
    if xk == yk:
        return cyc_reduce(x0 + y0, x1 + y1, x2 + y2, x3 + y3, xk)
    if xk > yk:
        d = xk - yk
        return cyc_reduce(x0 + (y0 << d), x1 + (y1 << d), x2 + (y2 << d), x3 + (y3 << d), xk)
    d = yk - xk
    return cyc_reduce((x0 << d) + y0, (x1 << d) + y1, (x2 << d) + y2, (x3 << d) + y3, yk)


def cyc_neg(x: Cyc) -> Cyc:
    return (-x[0], -x[1], -x[2], -x[3], x[4])


def cyc_mul_w(x: Cyc, p: int) -> Cyc:
    """Multiply by omega_8^(p mod 8)."""
    if x == CYC_ZERO:
        return CYC_ZERO
    p &= 7
    a0, a1, a2, a3, k = x
    if p == 0:
        return x
    if p == 1:
        return (-a3, a0, a1, a2, k)
    if p == 2:
        return (-a2, -a3, a0, a1, k)
    if p == 3:
        return (-a1, -a2, -a3, a0, k)
    if p == 4:
        return (-a0, -a1, -a2, -a3, k)
    if p == 5:
        return (a3, -a0, -a1, -a2, k)
    if p == 6:
        return (a2, a3, -a0, -a1, k)
    return (a1, a2, a3, -a0, k)


def cyc_div_sqrt2(x: Cyc) -> Cyc:
    """Multiply by 1/sqrt(2) = (omega_8 - omega_8^3) / 2."""
    if x == CYC_ZERO:
        return CYC_ZERO
    a0, a1, a2, a3, k = x
    # x * w = (-a3, a0, a1, a2)
    # x * w^3 = (-a1, -a2, -a3, a0)
    # diff = (a1 - a3, a0 + a2, a1 + a3, a2 - a0)
    return cyc_reduce(a1 - a3, a0 + a2, a1 + a3, a2 - a0, k + 1)


def cyc_unit_power(x: Cyc) -> Optional[int]:
    """If x == omega_8^p for some p in 0..7, return p; else None."""
    if x[4] != 0:
        return None
    a0, a1, a2, a3, _ = x
    table = {
        (1, 0, 0, 0): 0,
        (0, 1, 0, 0): 1,
        (0, 0, 1, 0): 2,
        (0, 0, 0, 1): 3,
        (-1, 0, 0, 0): 4,
        (0, -1, 0, 0): 5,
        (0, 0, -1, 0): 6,
        (0, 0, 0, -1): 7,
    }
    return table.get((a0, a1, a2, a3))


# ---------------------------------------------------------------------------
# Strict parsers for OpenQASM 2.0/3.0 and Feynman DotQC (.qc)
# ---------------------------------------------------------------------------

PRIMITIVE_GATES = {"cx", "h", "t", "tdg", "s", "sdg", "x", "y", "z"}
REFERENCE_EXTRA_GATES = {"ccx", "ccz", "cz"}
GATE_ARITY = {
    "h": 1, "t": 1, "tdg": 1, "s": 1, "sdg": 1, "x": 1, "y": 1, "z": 1,
    "cx": 2, "cz": 2, "ccx": 3, "ccz": 3,
}

Gate = Tuple[str, Tuple[int, ...]]


def parse_qasm(path: Path, allow_reference_gates: bool = False) -> Tuple[int, List[Gate]]:
    raw = path.read_text(encoding="ascii")
    lines = []
    for ln in raw.splitlines():
        ln = re.sub(r"//.*", "", ln).strip()
        if ln:
            lines.append(ln)
    if not lines:
        raise ValueError(f"{path}: empty file")

    header_idx = 0
    is_qasm3 = False
    if lines[0] == "OPENQASM 2.0;":
        header_idx = 1
    elif lines[0] == "OPENQASM 3.0;":
        header_idx = 1
        is_qasm3 = True
    else:
        raise ValueError(f"{path}: invalid OpenQASM header: {lines[0]}")

    reg_name: Optional[str] = None
    n_qubits: Optional[int] = None
    gates: List[Gate] = []
    allowed = PRIMITIVE_GATES | (REFERENCE_EXTRA_GATES if allow_reference_gates else set())

    for ln in lines[header_idx:]:
        if ln in ('include "qelib1.inc";', 'include "stdgates.inc";'):
            continue
        if not ln.endswith(";"):
            raise ValueError(f"{path}: missing semicolon: {ln}")
        stmt = ln[:-1].strip()
        # Reject classical registers, measurements, resets, barriers, custom gates
        low = stmt.lower()
        for forbidden in ("creg ", "measure ", "reset ", "barrier", "gate ", "opaque ", "if(", "if ", "bit["):
            if low.startswith(forbidden):
                raise ValueError(f"{path}: forbidden instruction in strict unitary mode: {ln}")
        if not is_qasm3 and stmt.startswith("qreg "):
            m = re.fullmatch(r"qreg\s+([A-Za-z_][A-Za-z0-9_]*)\[(\d+)\]", stmt)
            if not m:
                raise ValueError(f"{path}: malformed qreg: {ln}")
            if reg_name is not None:
                raise ValueError(f"{path}: multiple qreg declarations forbidden")
            reg_name, n_qubits = m.group(1), int(m.group(2))
            continue
        if is_qasm3 and stmt.startswith("qubit["):
            m = re.fullmatch(r"qubit\[(\d+)\]\s+([A-Za-z_][A-Za-z0-9_]*)", stmt)
            if not m:
                raise ValueError(f"{path}: malformed qubit declaration: {ln}")
            if reg_name is not None:
                raise ValueError(f"{path}: multiple qubit declarations forbidden")
            n_qubits, reg_name = int(m.group(1)), m.group(2)
            continue

        if reg_name is None or n_qubits is None:
            raise ValueError(f"{path}: gate before register declaration: {ln}")

        parts = stmt.split(None, 1)
        if len(parts) != 2:
            raise ValueError(f"{path}: malformed gate statement: {ln}")
        op, arg_str = parts[0], parts[1]
        if op not in allowed:
            raise ValueError(f"{path}: gate '{op}' not in allowed whitelist {sorted(allowed)}")

        arg_tokens = [a.strip() for a in arg_str.split(",")]
        expected_arity = GATE_ARITY[op]
        if len(arg_tokens) != expected_arity:
            raise ValueError(f"{path}: gate '{op}' arity mismatch ({len(arg_tokens)} != {expected_arity})")
        wires: List[int] = []
        for tok in arg_tokens:
            m = re.fullmatch(re.escape(reg_name) + r"\[(\d+)\]", tok)
            if not m:
                raise ValueError(f"{path}: malformed wire operand '{tok}' in '{ln}'")
            w = int(m.group(1))
            if w < 0 or w >= n_qubits:
                raise ValueError(f"{path}: wire index {w} out of range [0, {n_qubits})")
            wires.append(w)
        if len(set(wires)) != len(wires):
            raise ValueError(f"{path}: duplicate wire operands in '{ln}'")
        gates.append((op, tuple(wires)))

    if n_qubits is None:
        raise ValueError(f"{path}: no qubit register declared")
    return n_qubits, gates


def parse_qc(path: Path, allow_reference_gates: bool = True) -> Tuple[int, List[Gate], List[str]]:
    raw = path.read_text(encoding="ascii")
    var_names: Optional[List[str]] = None
    in_body = False
    gates: List[Gate] = []
    allowed = PRIMITIVE_GATES | (REFERENCE_EXTRA_GATES if allow_reference_gates else set())

    for raw_ln in raw.splitlines():
        ln = re.sub(r"#.*", "", raw_ln).strip()
        if not ln:
            continue
        if not in_body:
            if ln.startswith(".v "):
                var_names = ln.split()[1:]
            elif ln in (".i", ".o", ".c") or ln.startswith((".i ", ".o ", ".c ")):
                continue
            elif ln == "BEGIN":
                in_body = True
            else:
                raise ValueError(f"{path}: unexpected header line: {ln}")
            continue
        if ln == "END":
            in_body = False
            continue
        if var_names is None:
            raise ValueError(f"{path}: BEGIN before .v declaration")
        toks = ln.split()
        raw_op, raw_args = toks[0], toks[1:]
        wires = []
        for a in raw_args:
            if a not in var_names:
                raise ValueError(f"{path}: unknown wire '{a}' in '{ln}'")
            wires.append(var_names.index(a))
        if len(set(wires)) != len(wires):
            raise ValueError(f"{path}: duplicate wire operands in '{ln}'")

        # Normalize DotQC op names to canonical gate ops
        if raw_op == "H":
            op = "h"
        elif raw_op == "X" or (raw_op == "tof" and len(wires) == 1):
            op = "x"
        elif raw_op == "Y":
            op = "y"
        elif raw_op == "Z" and len(wires) == 1:
            op = "z"
        elif raw_op == "S" or raw_op == "P":
            op = "s"
        elif raw_op in ("S*", "P*"):
            op = "sdg"
        elif raw_op == "T":
            op = "t"
        elif raw_op == "T*":
            op = "tdg"
        elif raw_op in ("cnot", "CNOT") or (raw_op == "tof" and len(wires) == 2):
            op = "cx"
        elif raw_op == "tof" and len(wires) == 3:
            op = "ccx"
        elif raw_op == "Z" and len(wires) == 2:
            op = "cz"
        elif raw_op in ("Z", "Zd") and len(wires) == 3:
            # Note: CCZ is self-adjoint (Zd on 3 wires == CCZ)
            op = "ccz"
        else:
            raise ValueError(f"{path}: unsupported .qc instruction '{ln}'")

        if op not in allowed:
            raise ValueError(f"{path}: gate '{op}' not allowed")
        if len(wires) != GATE_ARITY[op]:
            raise ValueError(f"{path}: arity mismatch for '{ln}'")
        gates.append((op, tuple(wires)))

    if var_names is None:
        raise ValueError(f"{path}: missing .v header")
    return len(var_names), gates, var_names


def load_circuit(path: Path, allow_reference_gates: bool = False) -> Tuple[int, List[Gate]]:
    suf = path.suffix.lower()
    if suf == ".qasm":
        return parse_qasm(path, allow_reference_gates=allow_reference_gates)
    if suf == ".qc":
        n, gates, _ = parse_qc(path, allow_reference_gates=allow_reference_gates)
        return n, gates
    raise ValueError(f"{path}: unsupported extension '{suf}'")


# ---------------------------------------------------------------------------
# Metrics: gate counts, DAG T-depth, Commutation-aware T-depth, ASAP depth, CX depth
# ---------------------------------------------------------------------------

def compute_metrics(n: int, gates: Sequence[Gate]) -> Dict[str, int]:
    cnt = Counter(op for op, _ in gates)

    # 1. Standard DAG ASAP depths (every gate synchronizes its operands)
    wire_asap = [0] * n
    wire_td = [0] * n
    wire_cxd = [0] * n
    for op, ws in gates:
        m_asap = max(wire_asap[w] for w in ws) + 1
        m_td = max(wire_td[w] for w in ws) + (1 if op in ("t", "tdg") else 0)
        m_cxd = max(wire_cxd[w] for w in ws) + (1 if op == "cx" else 0)
        for w in ws:
            wire_asap[w] = m_asap
            wire_td[w] = m_td
            wire_cxd[w] = m_cxd

    # 2. Commutation-aware T-depth:
    # Two gates on a shared wire commute if:
    #  - both are Z-diagonal on that wire (t, tdg, s, sdg, z, cz, ccz, or cx control)
    #  - both are X-diagonal on that wire (x, or cx target)
    # A gate depends on the latest prior non-commuting gate on each touched wire.
    # For each wire track (last_all, last_non_zdiag, last_non_xdiag) T-depth clocks.
    last_any = [0] * n
    last_non_z = [0] * n
    last_non_x = [0] * n
    max_comm_td = 0
    for op, ws in gates:
        deps = 0
        for idx, w in enumerate(ws):
            is_z_action = (op in ("t", "tdg", "s", "sdg", "z", "cz", "ccz")) or (op == "cx" and idx == 0)
            is_x_action = (op == "x") or (op == "cx" and idx == 1)
            if is_z_action:
                d = last_non_z[w]
            elif is_x_action:
                d = last_non_x[w]
            else:
                d = last_any[w]
            if d > deps:
                deps = d
        cur = deps + (1 if op in ("t", "tdg") else 0)
        if cur > max_comm_td:
            max_comm_td = cur
        for idx, w in enumerate(ws):
            is_z_action = (op in ("t", "tdg", "s", "sdg", "z", "cz", "ccz")) or (op == "cx" and idx == 0)
            is_x_action = (op == "x") or (op == "cx" and idx == 1)
            if cur > last_any[w]:
                last_any[w] = cur
            if not is_z_action and cur > last_non_z[w]:
                last_non_z[w] = cur
            if not is_x_action and cur > last_non_x[w]:
                last_non_x[w] = cur

    return {
        "qubits": n,
        "total_gates": len(gates),
        "cx": cnt["cx"],
        "t": cnt["t"],
        "tdg": cnt["tdg"],
        "t_total": cnt["t"] + cnt["tdg"],
        "h": cnt["h"],
        "s": cnt["s"],
        "sdg": cnt["sdg"],
        "s_total": cnt["s"] + cnt["sdg"],
        "x": cnt["x"],
        "y": cnt["y"],
        "z": cnt["z"],
        "asap_depth": max(wire_asap) if n else 0,
        "cx_depth": max(wire_cxd) if n else 0,
        "t_depth_dag": max(wire_td) if n else 0,
        "t_depth_comm": max_comm_td,
    }


# ---------------------------------------------------------------------------
# Engine A: Exact Full Unitary Simulation over Z[1/2, omega_8]
# ---------------------------------------------------------------------------

def simulate_column_exact(gates: Sequence[Gate], basis_x: int) -> Dict[int, Cyc]:
    state: Dict[int, Cyc] = {basis_x: CYC_ONE}
    for op, ws in gates:
        if op == "x":
            bit = 1 << ws[0]
            state = {k ^ bit: v for k, v in state.items()}
        elif op == "y":
            bit = 1 << ws[0]
            # Y|0> = i|1> = w^2|1>, Y|1> = -i|0> = w^6|0>
            state = {k ^ bit: cyc_mul_w(v, 6 if (k & bit) else 2) for k, v in state.items()}
        elif op == "z":
            bit = 1 << ws[0]
            state = {k: (cyc_neg(v) if (k & bit) else v) for k, v in state.items()}
        elif op == "s":
            bit = 1 << ws[0]
            state = {k: (cyc_mul_w(v, 2) if (k & bit) else v) for k, v in state.items()}
        elif op == "sdg":
            bit = 1 << ws[0]
            state = {k: (cyc_mul_w(v, 6) if (k & bit) else v) for k, v in state.items()}
        elif op == "t":
            bit = 1 << ws[0]
            state = {k: (cyc_mul_w(v, 1) if (k & bit) else v) for k, v in state.items()}
        elif op == "tdg":
            bit = 1 << ws[0]
            state = {k: (cyc_mul_w(v, 7) if (k & bit) else v) for k, v in state.items()}
        elif op == "cx":
            cbit = 1 << ws[0]
            tbit = 1 << ws[1]
            state = {(k ^ tbit if (k & cbit) else k): v for k, v in state.items()}
        elif op == "ccx":
            cmask = (1 << ws[0]) | (1 << ws[1])
            tbit = 1 << ws[2]
            state = {(k ^ tbit if (k & cmask) == cmask else k): v for k, v in state.items()}
        elif op == "cz":
            cmask = (1 << ws[0]) | (1 << ws[1])
            state = {k: (cyc_neg(v) if (k & cmask) == cmask else v) for k, v in state.items()}
        elif op == "ccz":
            cmask = (1 << ws[0]) | (1 << ws[1]) | (1 << ws[2])
            state = {k: (cyc_neg(v) if (k & cmask) == cmask else v) for k, v in state.items()}
        elif op == "h":
            bit = 1 << ws[0]
            nxt: Dict[int, Cyc] = {}
            for k, v in state.items():
                vs = cyc_div_sqrt2(v)
                k0 = k & ~bit
                k1 = k | bit
                nxt[k0] = cyc_add(nxt.get(k0, CYC_ZERO), vs)
                nxt[k1] = cyc_add(nxt.get(k1, CYC_ZERO), cyc_neg(vs) if (k & bit) else vs)
            state = {k: v for k, v in nxt.items() if v != CYC_ZERO}
        else:
            raise ValueError(f"Unsupported gate in exact simulator: {op}")
    return state


def verify_full_unitary_exact(
    n: int,
    ref_gates: Sequence[Gate],
    cand_gates: Sequence[Gate],
) -> Tuple[bool, Optional[int], str]:
    """Compare all 2^n columns of U_cand against U_ref over Z[1/2, omega_8].
    Returns (passed_up_to_global_phase, global_phase_power_k, detail_msg).
    """
    global_k: Optional[int] = None
    total_cols = 1 << n
    for x in range(total_cols):
        col_r = simulate_column_exact(ref_gates, x)
        col_c = simulate_column_exact(cand_gates, x)
        if col_r.keys() != col_c.keys():
            return False, None, f"support mismatch at column x={x}: ref_keys={len(col_r)} cand_keys={len(col_c)}"
        for key, vr in col_r.items():
            vc = col_c[key]
            # Fast exact ratio test: check which omega_8^k satisfies vc == omega_8^k * vr
            if global_k is None:
                found_k = None
                for k in range(8):
                    if cyc_mul_w(vr, k) == vc:
                        found_k = k
                        break
                if found_k is None:
                    return False, None, f"amplitude ratio not an 8th root of unity at x={x}, row={key}"
                global_k = found_k
            else:
                if cyc_mul_w(vr, global_k) != vc:
                    return False, None, f"amplitude mismatch at x={x}, row={key} (expected global phase w^{global_k})"
    return True, (global_k if global_k is not None else 0), f"exact {total_cols}/{total_cols} columns"


# ---------------------------------------------------------------------------
# Engine B: Exact Symbolic Path-Sum (Z_8) + Exact Boolean ANF (F_2)
# Proves equivalence across ALL 2^n arbitrary inputs without enumerating 2^n!
# ---------------------------------------------------------------------------

# An ANF Boolean polynomial over variables 0..num_vars-1 is a frozenset[int]
# where each int is a bitmask of variables in a monomial (mask 0 = constant 1).
ANF = Dict[int, int]  # monomial_mask -> 1 (sparse set represented as dict or set)


def anf_xor(a: set, b: set) -> set:
    return a ^ b


def anf_mul(a: set, b: set) -> set:
    out: set = set()
    for ma in a:
        for mb in b:
            m = ma | mb
            if m in out:
                out.remove(m)
            else:
                out.add(m)
    return out


def anf_substitute(poly: set, var_bit: int, repl: set) -> set:
    """Replace variable var_bit with Boolean polynomial repl in poly."""
    out: set = set()
    for m in poly:
        if m & var_bit:
            base = m ^ var_bit
            for rm in repl:
                nm = base | rm
                if nm in out:
                    out.remove(nm)
                else:
                    out.add(nm)
        else:
            if m in out:
                out.remove(m)
            else:
                out.add(m)
    return out


def z8_add(phase: Dict[int, int], mask: int, coeff: int) -> None:
    c = (phase.get(mask, 0) + coeff) & 7
    if c == 0:
        phase.pop(mask, None)
    else:
        phase[mask] = c


def z8_add_anf_phase(phase: Dict[int, int], poly: set, coeff: int) -> None:
    """Add coeff * (XOR of monomials in poly) lifted to Z_8.
    Using inclusion-exclusion: for bits b_1..b_m,
    (b_1 XOR ... XOR b_m) = sum b_i - 2 sum_{i<j} b_i b_j + 4 sum_{i<j<k} b_i b_j b_k (mod 8).
    """
    coeff &= 7
    if coeff == 0 or not poly:
        return
    terms = list(poly)
    m = len(terms)
    # Degree-1 lift: coeff * b_i
    for i in range(m):
        z8_add(phase, terms[i], coeff)
    # Degree-2 lift: (-2 * coeff) * (b_i & b_j)
    c2 = (-2 * coeff) & 7
    if c2 != 0 and m >= 2:
        for i in range(m):
            ti = terms[i]
            for j in range(i + 1, m):
                z8_add(phase, ti | terms[j], c2)
    # Degree-3 lift: (4 * coeff) * (b_i & b_j & b_k)
    c3 = (4 * coeff) & 7
    if c3 != 0 and m >= 3:
        for i in range(m):
            ti = terms[i]
            for j in range(i + 1, m):
                tij = ti | terms[j]
                for k in range(j + 1, m):
                    z8_add(phase, tij | terms[k], c3)


def z8_substitute_var(phase: Dict[int, int], var_bit: int, repl: set) -> Dict[int, int]:
    """Substitute var_bit = repl (a Boolean ANF) into Z_8 multilinear phase polynomial.
    Each monomial containing var_bit has coefficient c; replacing var_bit by repl
    means adding c * (base * repl) where base is a single monomial and repl is XOR of monomials.
    """
    out: Dict[int, int] = {}
    for mask, c in phase.items():
        if mask & var_bit:
            base = mask ^ var_bit
            prod_terms = {base | rm for rm in repl}
            # Note: XOR of (base & r_i) equals base * (XOR of r_i)!
            # Wait: two distinct rm1, rm2 can collide under (base | rm) if they differ only on bits in base!
            # Since base * (r_1 XOR r_2) = (base * r_1) XOR (base * r_2), duplicates cancel mod 2!
            reduced: set = set()
            for rm in repl:
                nm = base | rm
                if nm in reduced:
                    reduced.remove(nm)
                else:
                    reduced.add(nm)
            z8_add_anf_phase(out, reduced, c)
        else:
            z8_add(out, mask, c)
    return out


def circuit_to_exact_anf_and_phase(
    n: int,
    gates: Sequence[Gate],
) -> Tuple[List[set], Dict[int, int], List[int]]:
    """Symbolically execute a circuit over n arbitrary inputs x_0..x_{n-1}.
    Returns (wire_anfs, remaining_phase_z8, remaining_open_path_vars).
    Supports causal elimination of paired Hadamard path variables.
    """
    wires: List[set] = [{1 << i} for i in range(n)]
    phase: Dict[int, int] = {}
    next_var = n
    path_vars: List[int] = []  # formal variables introduced by H

    for op, ws in gates:
        if op == "x":
            wires[ws[0]] = wires[ws[0]] ^ {0}
        elif op == "y":
            # Y = i X Z = w^2 X Z (apply Z then X then global w^2)
            z8_add_anf_phase(phase, wires[ws[0]], 4)
            wires[ws[0]] = wires[ws[0]] ^ {0}
            z8_add(phase, 0, 2)
        elif op == "z":
            z8_add_anf_phase(phase, wires[ws[0]], 4)
        elif op == "s":
            z8_add_anf_phase(phase, wires[ws[0]], 2)
        elif op == "sdg":
            z8_add_anf_phase(phase, wires[ws[0]], 6)
        elif op == "t":
            z8_add_anf_phase(phase, wires[ws[0]], 1)
        elif op == "tdg":
            z8_add_anf_phase(phase, wires[ws[0]], 7)
        elif op == "cx":
            wires[ws[1]] = wires[ws[1]] ^ wires[ws[0]]
        elif op == "ccx":
            prod = anf_mul(wires[ws[0]], wires[ws[1]])
            wires[ws[2]] = wires[ws[2]] ^ prod
        elif op == "cz":
            prod = anf_mul(wires[ws[0]], wires[ws[1]])
            z8_add_anf_phase(phase, prod, 4)
        elif op == "ccz":
            prod = anf_mul(anf_mul(wires[ws[0]], wires[ws[1]]), wires[ws[2]])
            z8_add_anf_phase(phase, prod, 4)
        elif op == "h":
            v_bit = 1 << next_var
            next_var += 1
            path_vars.append(v_bit)
            # H adds phase 4 * old_wire * v_bit and sets wire = v_bit
            for m in wires[ws[0]]:
                z8_add(phase, m | v_bit, 4)
            wires[ws[0]] = {v_bit}
        else:
            raise ValueError(f"Unsupported op in pathsum: {op}")

    # Causal elimination of paired path variables:
    # Look for a path variable u that does NOT appear in any final output wire,
    # whose incident phase terms are all == 4 mod 8 (so phase = 4 * u * P(other_vars) + rest),
    # and where P contains some OTHER path variable v linearly (as singleton {v}, with no
    # higher-degree terms involving v inside P).
    # Then (1/2) * sum_u (-1)^{u*(v + f)} enforces v = f, eliminating both u and v!
    live_pvars = set(path_vars)
    changed = True
    while changed and live_pvars:
        changed = False
        wire_used = 0
        for wpoly in wires:
            for m in wpoly:
                wire_used |= m

        for u in sorted(live_pvars):
            if wire_used & u:
                continue  # u appears in an output wire; cannot sum out directly yet
            u_terms: set = set()
            valid_u = True
            for m, c in phase.items():
                if m & u:
                    if c != 4:
                        valid_u = False
                        break
                    u_terms.add(m ^ u)
            if not valid_u:
                continue
            # Find a pivot path variable v in live_pvars (v != u) that appears ONLY as singleton {v} in u_terms
            pivot = None
            for v in sorted(live_pvars):
                if v == u:
                    continue
                if v in u_terms:
                    # Check v does not appear in any other monomial of u_terms
                    if all((m == v) or ((m & v) == 0) for m in u_terms):
                        pivot = v
                        break
            if pivot is None:
                continue
            # Substitute pivot = u_terms ^ {pivot} everywhere and drop all u-terms!
            repl = u_terms ^ {pivot}
            phase = {m: c for m, c in phase.items() if (m & u) == 0}
            phase = z8_substitute_var(phase, pivot, repl)
            wires = [anf_substitute(wpoly, pivot, repl) for wpoly in wires]
            live_pvars.remove(u)
            live_pvars.remove(pivot)
            changed = True
            break

    return wires, phase, sorted(live_pvars)


def verify_pathsum_exact(
    n: int,
    ref_gates: Sequence[Gate],
    cand_gates: Sequence[Gate],
) -> Tuple[bool, Optional[int], str]:
    """Exact algebraic equivalence across ALL 2^n arbitrary inputs via Z_8 path-sum + ANF."""
    rw, rp, ropen = circuit_to_exact_anf_and_phase(n, ref_gates)
    if ropen:
        return False, None, f"reference has unresolved open path vars: {len(ropen)}"
    cw, cp, copen = circuit_to_exact_anf_and_phase(n, cand_gates)
    if copen:
        return False, None, f"candidate has unresolved open path vars: {len(copen)}"

    for i in range(n):
        if rw[i] != cw[i]:
            return False, None, f"output ANF mismatch on wire {i} (ref_terms={len(rw[i])}, cand_terms={len(cw[i])})"

    # Phase difference cp - rp mod 8 must be constant (only mask 0 may be nonzero)
    diff: Dict[int, int] = {}
    for m in set(rp.keys()) | set(cp.keys()):
        d = (cp.get(m, 0) - rp.get(m, 0)) & 7
        if d:
            diff[m] = d

    nonconst = {m: c for m, c in diff.items() if m != 0}
    if nonconst:
        sample = next(iter(nonconst.items()))
        return False, None, f"non-constant relative phase difference: {len(nonconst)} terms (sample mask={sample[0]}, coeff={sample[1]})"

    global_k = diff.get(0, 0)
    return True, global_k, f"exact algebraic ANF+Z8 proof over all 2^{n} inputs"


# ---------------------------------------------------------------------------
# Unified verification entrypoint
# ---------------------------------------------------------------------------

def verify_circuit(
    ref_path: Path,
    cand_path: Path,
    require_exact_phase_one: bool = False,
    full_unitary_max_n: int = 12,
    force_full_unitary: bool = False,
    expected_t_depth_dag: Optional[int] = None,
) -> Dict[str, object]:
    ref_sha = hashlib.sha256(ref_path.read_bytes()).hexdigest()
    cand_sha = hashlib.sha256(cand_path.read_bytes()).hexdigest()

    n_ref, ref_gates = load_circuit(ref_path, allow_reference_gates=True)
    n_cand, cand_gates = load_circuit(cand_path, allow_reference_gates=False)

    if n_cand != n_ref:
        raise ValueError(f"Qubit count mismatch: candidate has {n_cand}, reference has {n_ref} (zero-ancilla required)")

    metrics = compute_metrics(n_cand, cand_gates)
    if expected_t_depth_dag is not None and metrics["t_depth_dag"] != expected_t_depth_dag:
        raise ValueError(
            f"T-depth claim mismatch: claimed {expected_t_depth_dag}, actual DAG T-depth is {metrics['t_depth_dag']}"
        )

    methods_passed: List[str] = []
    phase_k: Optional[int] = None
    details: List[str] = []

    run_full = force_full_unitary or (n_ref <= full_unitary_max_n)
    if run_full:
        ok, k, msg = verify_full_unitary_exact(n_ref, ref_gates, cand_gates)
        if not ok:
            raise ValueError(f"EXACT_CYCLOTOMIC_FULL_UNITARY FAILED: {msg}")
        methods_passed.append("EXACT_CYCLOTOMIC_FULL_UNITARY")
        phase_k = k
        details.append(msg)

    # Always run path-sum for n > full_unitary_max_n; also try it as cross-check for smaller n
    if not run_full:
        ok, k, msg = verify_pathsum_exact(n_ref, ref_gates, cand_gates)
        if not ok:
            raise ValueError(f"EXACT_PATHSUM_ALGEBRAIC FAILED: {msg}")
        methods_passed.append("EXACT_PATHSUM_ALGEBRAIC")
        phase_k = k
        details.append(msg)
    else:
        ok_p, k_p, msg_p = verify_pathsum_exact(n_ref, ref_gates, cand_gates)
        if ok_p:
            if k_p != phase_k:
                raise ValueError(f"Internal cross-check disagreement: unitary phase w^{phase_k} vs pathsum w^{k_p}")
            methods_passed.append("EXACT_PATHSUM_ALGEBRAIC")
            details.append(msg_p)

    if require_exact_phase_one and phase_k != 0:
        raise ValueError(f"Global phase mismatch: got omega_8^{phase_k}, required exact +1 (omega_8^0)")

    return {
        "status": "PASS",
        "ref_file": str(ref_path),
        "ref_sha256": ref_sha,
        "cand_file": str(cand_path),
        "cand_sha256": cand_sha,
        "global_phase_omega_power": phase_k,
        "exact_phase_plus_one": (phase_k == 0),
        "methods": methods_passed,
        "details": details,
        "metrics": metrics,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Exact Clifford+T Circuit Verifier")
    ap.add_argument("ref", type=Path, help="Canonical reference circuit (.qasm or .qc)")
    ap.add_argument("cand", type=Path, help="Candidate Clifford+T circuit (.qasm or .qc)")
    ap.add_argument("--strict-phase", action="store_true", help="Require exact global phase +1 (omega_8^0)")
    ap.add_argument("--force-full-unitary", action="store_true", help="Force full 2^n Z[1/2,w] simulation")
    ap.add_argument("--max-full-n", type=int, default=12, help="Max n for automatic full 2^n unitary simulation")
    ap.add_argument("--expect-t-depth", type=int, default=None, help="Reject if actual DAG T-depth != claimed")
    ap.add_argument("--json", action="store_true", help="Emit JSON output")
    args = ap.parse_args()

    try:
        res = verify_circuit(
            args.ref,
            args.cand,
            require_exact_phase_one=args.strict_phase,
            full_unitary_max_n=args.max_full_n,
            force_full_unitary=args.force_full_unitary,
            expected_t_depth_dag=args.expect_t_depth,
        )
    except Exception as exc:
        if args.json:
            print(json.dumps({"status": "FAIL", "error": str(exc)}, indent=2))
        else:
            print(f"FAIL: {exc}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(res, indent=2))
    else:
        m = res["metrics"]
        print(
            f"PASS {args.cand.name} | n={m['qubits']} CX={m['cx']} T={m['t_total']} "
            f"(T={m['t']}/Tdg={m['tdg']}) Td_dag={m['t_depth_dag']} Td_comm={m['t_depth_comm']} "
            f"H={m['h']} S={m['s_total']} X={m['x']} Z={m['z']} "
            f"phase=w^{res['global_phase_omega_power']} methods={'+'.join(res['methods'])}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
