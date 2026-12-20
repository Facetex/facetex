"""
FacetEx v4.4 — Coupled LP / SOS |><| Mod-p Hybrid Exact Proof Engine
====================================================================
Combines FacetEx's exact rational LP and Sum-of-Squares (SOS) engines with
Engine 7's native C11 finite-field (F_p) Gauss-Jordan elimination and proof
tracker (`src/fx_modp.c`) to break the parity/XOR blind spot of pure LP and
pure SOS on discrete, binary, and combinatorial proof problems.

Public API:
  - solve_modp_linear(...)                       : Native C11 exact F_p solver,
                                                   Nullstellensatz refuter, unit &
                                                   binary parity-lock extractor, and
                                                   elimination-order projector.
  - certify_hybrid_lp_modp_infeasibility(...)    : Coupled Rational LP |><| Mod-p
                                                   ping-pong refutation & facial-reduction
                                                   engine exporting `FacetEx-Hybrid-ModP-Cert-v1`.
  - certify_hybrid_sos_modp_infeasibility(...)   : Coupled Putinar SOS |><| Mod-p
                                                   refutation engine (with automatic
                                                   elimination-order parity projection
                                                   and zero-sqrt exact rational SOS Gram
                                                   certification!).
"""

import ctypes
from dataclasses import dataclass, field
from fractions import Fraction
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

from ._core import _lib, FX_OK, ModPStats
from .verify import (
    build_hybrid_modp_certificate_dict,
    export_certificate,
    verify_hybrid_modp_certificate_dict,
)


def _to_frac(v: Any) -> Fraction:
    if isinstance(v, Fraction):
        return v
    if isinstance(v, int):
        return Fraction(v)
    if isinstance(v, str):
        return Fraction(v.strip())
    return Fraction(str(v))


@dataclass
class ModPResult:
    status: int
    feasible: bool
    modulus: int
    rank: int
    used_bitpack: bool
    cert_y: Optional[List[int]] = None
    x_solution: Optional[List[int]] = None
    unit_deductions: List[Tuple[int, int, List[int]]] = field(default_factory=list)
    pair_deductions: List[Tuple[int, int, int, List[int]]] = field(default_factory=list)
    projected_rows: List[Tuple[List[int], int, List[int]]] = field(default_factory=list)
    elapsed_ms: float = 0.0


@dataclass
class HybridModPCertResult:
    certified_exact: bool
    status: str
    mode: str
    modulus: int
    rounds: int
    steps_used: int
    termination: str
    elapsed_ms: float
    certificate: Optional[dict] = None
    cert_path: Optional[str] = None
    verify_message: str = ""


def solve_modp_linear(
    m: int,
    n: int,
    p: int,
    rows: Sequence[int],
    cols: Sequence[int],
    vals: Sequence[int],
    b: Sequence[int],
    elim_prefix: int = 0,
    max_proj: int = 0,
    need_deduction_certs: bool = True,
) -> ModPResult:
    """
    Native C11 exact finite-field (F_p) linear solver & proof-tracking engine.

    Solves A x == b (mod p) for any prime 2 <= p < 2^30 (using a 64-bit bit-packed
    XOR fast path for p == 2).
      - If infeasible: returns `cert_y` proving y^T A == 0 (mod p) and y^T b == 1 (mod p),
        internally self-verified in C against the original COO inputs.
      - If feasible: returns a particular solution `x_solution`, ALL exact unit
        deductions `(col, val, cert_y)`, ALL exact binary 2-variable parity locks
        `(col1, col2, rhs, cert_y)` when p == 2, and (when `max_proj > 0`) up to
        `max_proj` projected congruences supported strictly on `[elim_prefix..n-1]`.
    """
    m = int(m)
    n = int(n)
    p = int(p)
    elim_prefix = int(elim_prefix)
    max_proj = int(max_proj)
    nnz = len(rows)
    if len(cols) != nnz or len(vals) != nnz:
        raise ValueError("rows, cols, vals must have equal length")
    if len(b) != m:
        raise ValueError(f"Expected b of length {m}, got {len(b)}")

    c_rows = (ctypes.c_int * nnz)(*(int(r) for r in rows)) if nnz > 0 else None
    c_cols = (ctypes.c_int * nnz)(*(int(c) for c in cols)) if nnz > 0 else None
    c_vals = (ctypes.c_int64 * nnz)(*(int(v) for v in vals)) if nnz > 0 else None
    c_b = (ctypes.c_int64 * m)(*(int(v) for v in b)) if m > 0 else None

    c_cert_y = (ctypes.c_int64 * m)() if m > 0 else None
    c_x_part = (ctypes.c_int64 * n)() if n > 0 else None

    cap_u = min(m, n)
    c_u_col = (ctypes.c_int * cap_u)() if cap_u > 0 else None
    c_u_val = (ctypes.c_int64 * cap_u)() if cap_u > 0 else None
    c_u_cy = (ctypes.c_int64 * (cap_u * m))() if (cap_u > 0 and m > 0 and need_deduction_certs) else None

    cap_p = min(m, n) if p == 2 else 0
    c_p_c1 = (ctypes.c_int * cap_p)() if cap_p > 0 else None
    c_p_c2 = (ctypes.c_int * cap_p)() if cap_p > 0 else None
    c_p_rhs = (ctypes.c_int * cap_p)() if cap_p > 0 else None
    c_p_cy = (ctypes.c_int64 * (cap_p * m))() if (cap_p > 0 and m > 0 and need_deduction_certs) else None

    n_tail = n - elim_prefix
    eff_proj = max_proj if (max_proj > 0 and n_tail > 0 and m > 0) else 0
    c_proj_A = (ctypes.c_int64 * (eff_proj * n_tail))() if eff_proj > 0 else None
    c_proj_b = (ctypes.c_int64 * eff_proj)() if eff_proj > 0 else None
    c_proj_cy = (ctypes.c_int64 * (eff_proj * m))() if (eff_proj > 0 and need_deduction_certs) else None

    stats = ModPStats()
    rc = _lib.fx_modp_rref_and_cert(
        m,
        n,
        p,
        nnz,
        c_rows,
        c_cols,
        c_vals,
        c_b,
        elim_prefix,
        c_cert_y,
        c_x_part,
        c_u_col,
        c_u_val,
        c_u_cy,
        c_p_c1,
        c_p_c2,
        c_p_rhs,
        c_p_cy,
        eff_proj,
        c_proj_A,
        c_proj_b,
        c_proj_cy,
        ctypes.byref(stats),
    )
    if rc != FX_OK:
        raise ValueError(f"fx_modp_rref_and_cert failed with status code {rc} (check prime p and dimensions)")

    if stats.is_infeasible:
        return ModPResult(
            status=rc,
            feasible=False,
            modulus=p,
            rank=int(stats.rank),
            used_bitpack=bool(stats.used_bitpack),
            cert_y=[int(c_cert_y[i]) for i in range(m)] if m > 0 else [],
            elapsed_ms=float(stats.elapsed_ms),
        )

    units = []
    for k in range(int(stats.n_units)):
        cy = [int(c_u_cy[k * m + i]) for i in range(m)] if c_u_cy is not None else []
        units.append((int(c_u_col[k]), int(c_u_val[k]), cy))

    pairs = []
    for k in range(int(stats.n_pairs)):
        cy = [int(c_p_cy[k * m + i]) for i in range(m)] if c_p_cy is not None else []
        pairs.append((int(c_p_c1[k]), int(c_p_c2[k]), int(c_p_rhs[k]), cy))

    projs = []
    for k in range(int(stats.n_projected)):
        row_a = [int(c_proj_A[k * n_tail + j]) for j in range(n_tail)]
        rb = int(c_proj_b[k])
        cy = [int(c_proj_cy[k * m + i]) for i in range(m)] if c_proj_cy is not None else []
        projs.append((row_a, rb, cy))

    return ModPResult(
        status=rc,
        feasible=True,
        modulus=p,
        rank=int(stats.rank),
        used_bitpack=bool(stats.used_bitpack),
        x_solution=[int(c_x_part[j]) for j in range(n)] if n > 0 else [],
        unit_deductions=units,
        pair_deductions=pairs,
        projected_rows=projs,
        elapsed_ms=float(stats.elapsed_ms),
    )


def _int_row_lcm(coeffs: Sequence[Fraction], rhs: Fraction) -> int:
    from math import lcm
    den = rhs.denominator
    for v in coeffs:
        if v != 0:
            den = lcm(den, v.denominator)
    return den


def _lp_solve_exact(m, n, rows, cols, vals, b, c, lb, ub):
    """Exact bounded rational LP call using FacetEx's C11+GMP engine."""
    from . import solve_lp_bounded
    return solve_lp_bounded(m, n, rows, cols, vals, b, c, lb, ub)


def _lp_dual_bound_exact(m, n, rows, cols, vals, b, c, lb, ub, y) -> Optional[Fraction]:
    """Compute exact rational bounded-LP dual lower bound on min c^T x."""
    aty = [Fraction(0)] * n
    for r, col, v in zip(rows, cols, vals):
        yr = y[r]
        if yr != 0:
            aty[col] += v * yr
    dobj = sum(b[i] * y[i] for i in range(m) if b[i] != 0 and y[i] != 0)
    for j in range(n):
        sj = c[j] - aty[j]
        if sj > 0:
            if lb[j] is None:
                return None
            dobj += sj * lb[j]
        elif sj < 0:
            if ub[j] is None:
                return None
            dobj += sj * ub[j]
    return dobj


def _extract_projected_modp_targets(
    modp_A: List[List[int]],
    modp_b: List[int],
    n: int,
    p: int,
    target_vars: Sequence[int],
    max_proj: int = 32,
) -> List[List[int]]:
    """
    Use C11 `fx_modp_rref_and_cert` in elimination order (putting non-target
    auxiliary/edge variables FIRST) to automatically discover linear forms in
    `target_vars` that are constrained modulo p!
    """
    m = len(modp_A)
    if m == 0 or not target_vars:
        return []
    tset = set(target_vars)
    aux_vars = [j for j in range(n) if j not in tset]
    t_list = [j for j in range(n) if j in tset]
    if not t_list:
        return []
    perm = aux_vars + t_list
    inv_perm = {orig: new_i for new_i, orig in enumerate(perm)}
    rows, cols, vals = [], [], []
    for i, row in enumerate(modp_A):
        for orig_j, v in enumerate(row):
            vm = v % p
            if vm != 0:
                rows.append(i)
                cols.append(inv_perm[orig_j])
                vals.append(vm)
    res = solve_modp_linear(
        m,
        n,
        p,
        rows,
        cols,
        vals,
        modp_b,
        elim_prefix=len(aux_vars),
        max_proj=max_proj,
        need_deduction_certs=False,
    )
    if not res.feasible:
        return []
    forms: List[List[int]] = []
    seen = set()
    for tail_row, _rb, _cy in res.projected_rows:
        full_c = [0] * n
        for k, v in enumerate(tail_row):
            if v != 0:
                full_c[t_list[k]] = int(v)
        key = tuple(full_c)
        if any(full_c) and key not in seen:
            seen.add(key)
            forms.append(full_c)
    return forms


def certify_hybrid_lp_modp_infeasibility(
    n: int,
    lp_rows: Sequence[int],
    lp_cols: Sequence[int],
    lp_vals: Sequence[Any],
    lp_b: Sequence[Any],
    lb: Sequence[Any],
    ub: Sequence[Any],
    modp_rows: Sequence[int],
    modp_cols: Sequence[int],
    modp_vals: Sequence[int],
    modp_b: Sequence[int],
    p: int = 2,
    binary_vars: Optional[Sequence[int]] = None,
    candidate_int_forms: Optional[Sequence[Sequence[int]]] = None,
    max_rounds: int = 8,
    model_name: str = "unnamed_hybrid_lp_modp",
    cert_path: Optional[str] = None,
) -> HybridModPCertResult:
    """
    Exact Coupled Rational LP |><| Mod-p Infeasibility & Facial-Reduction Certifier!

    Proves with ZERO float64 reliance that no integer vector x in Z^n satisfies:
      - Rational LP:   A_LP x = b_LP,  lb <= x <= ub  (with x_j in {0,1} for j in binary_vars), AND
      - Modular rows:  A_modp x == b_modp (mod p)     (prime p >= 2).

    Ping-pong architecture:
      1. Transfers integer LP rows into F_p and checks C11 `solve_modp_linear` for immediate refutation.
      2. Extracts exact F_p unit deductions (x_j in {0,1}) and (for p==2) binary 2-var parity locks
         (x_j - x_k = 0 or x_j + x_k = 1) with explicit F_p proof vectors, injecting them into the LP.
      3. Runs C11 elimination-order projection to automatically discover counting linear forms c^T x
         constrained mod p, and uses exact rational LP dual pinching (y_lo, y_hi) to certify
         implied integer equalities c^T x = gamma (even via Chvatal-Gomory rounding gamma-1 < c^T x < gamma+1!).
      4. Exports a tamper-evident SHA-256 `FacetEx-Hybrid-ModP-Cert-v1` certificate and verifies it
         independently in pure-Python `Fraction` + `% p` arithmetic before returning.
    """
    t0 = time.perf_counter()
    n = int(n)
    p = int(p)
    m_lp_init = len(lp_b)
    m_mp_init = len(modp_b)

    lp_r = [int(r) for r in lp_rows]
    lp_c = [int(c) for c in lp_cols]
    lp_v = [_to_frac(v) for v in lp_vals]
    lp_b_q = [_to_frac(v) for v in lp_b]
    lb_q = [None if v is None else _to_frac(v) for v in lb]
    ub_q = [None if v is None else _to_frac(v) for v in ub]

    if binary_vars is None:
        bin_set = sorted(
            j for j in range(n)
            if lb_q[j] == Fraction(0) and ub_q[j] == Fraction(1)
        )
    else:
        bin_set = sorted(set(int(j) for j in binary_vars))
        for j in bin_set:
            if lb_q[j] is None or lb_q[j] < Fraction(0):
                lb_q[j] = Fraction(0)
            if ub_q[j] is None or ub_q[j] > Fraction(1):
                ub_q[j] = Fraction(1)
    bin_lookup = set(bin_set)

    # Save immutable initial problem specification for SHA-256 certificate
    init_lp_rows = list(lp_r)
    init_lp_cols = list(lp_c)
    init_lp_vals = list(lp_v)
    init_lp_b = list(lp_b_q)
    init_lb = list(lb_q)
    init_ub = list(ub_q)
    init_mp_rows = [int(r) for r in modp_rows]
    init_mp_cols = [int(c) for c in modp_cols]
    init_mp_vals = [int(v) % p for v in modp_vals]
    init_mp_b = [int(v) % p for v in modp_b]

    # Mutable working tables
    cur_lp_rows = list(init_lp_rows)
    cur_lp_cols = list(init_lp_cols)
    cur_lp_vals = list(init_lp_vals)
    cur_lp_b = list(init_lp_b)
    cur_m_lp = m_lp_init

    # Dense mod-p working table (for exact deduplication and COO packing)
    modp_A: List[List[int]] = [[0] * n for _ in range(m_mp_init)]
    for r, c, v in zip(init_mp_rows, init_mp_cols, init_mp_vals):
        modp_A[r][c] = (modp_A[r][c] + v) % p
    modp_b_cur: List[int] = list(init_mp_b)

    steps: List[dict] = []
    seen_lp_units: set = set()
    seen_lp_pairs: set = set()
    seen_pinched_forms: set = set()

    def _run_modp():
        rr, cc, vv = [], [], []
        for i, row in enumerate(modp_A):
            for j, val in enumerate(row):
                if val % p != 0:
                    rr.append(i)
                    cc.append(j)
                    vv.append(val % p)
        return solve_modp_linear(len(modp_A), n, p, rr, cc, vv, modp_b_cur, elim_prefix=0, max_proj=0)

    def _append_lp_eq(coeffs_dict: Dict[int, Fraction], rhs: Fraction):
        nonlocal cur_m_lp
        row_idx = cur_m_lp
        for j, v in sorted(coeffs_dict.items()):
            if v != 0:
                cur_lp_rows.append(row_idx)
                cur_lp_cols.append(j)
                cur_lp_vals.append(v)
        cur_lp_b.append(rhs)
        cur_m_lp += 1

    def _append_modp_eq(c_int: Sequence[int], rhs_int: int):
        modp_A.append([int(v) % p for v in c_int])
        modp_b_cur.append(int(rhs_int) % p)

    # Step 0: Transfer all initial LP equalities (clearing denominators) into mod-p!
    lp_dense_init = [[Fraction(0)] * n for _ in range(m_lp_init)]
    for r, c, v in zip(init_lp_rows, init_lp_cols, init_lp_vals):
        lp_dense_init[r][c] += v
    for i in range(m_lp_init):
        row_q = lp_dense_init[i]
        scale = _int_row_lcm(row_q, init_lp_b[i])
        c_int = [int(v * scale) for v in row_q]
        g_int = int(init_lp_b[i] * scale)
        if any(v % p != 0 for v in c_int) or (g_int % p != 0):
            u_vec = [Fraction(0)] * cur_m_lp
            u_vec[i] = Fraction(scale)
            steps.append({
                "kind": "lp_row_modp",
                "u_lp": u_vec,
                "c_int": c_int,
                "gamma_int": g_int,
            })
            _append_modp_eq(c_int, g_int)

    # Track variables appearing in LP constraints (for automatic elimination-order projection!)
    lp_active_vars = sorted(set(init_lp_cols))

    def _finalize(termination: str, final_witness: dict, rounds_done: int) -> HybridModPCertResult:
        cert = build_hybrid_modp_certificate_dict(
            mode="LP_MODP",
            modulus=p,
            n=n,
            binary_vars=bin_set,
            lp_problem={
                "m": m_lp_init,
                "n": n,
                "rows": init_lp_rows,
                "cols": init_lp_cols,
                "vals": init_lp_vals,
                "b": init_lp_b,
                "lb": init_lb,
                "ub": init_ub,
            },
            modp_problem={
                "m": m_mp_init,
                "n": n,
                "rows": init_mp_rows,
                "cols": init_mp_cols,
                "vals": init_mp_vals,
                "b": init_mp_b,
            },
            steps=steps,
            termination=termination,
            final_witness=final_witness,
            model_name=model_name,
        )
        ok, msg = verify_hybrid_modp_certificate_dict(cert)
        if not ok:
            raise RuntimeError(f"Internal self-verification failed on hybrid certificate: {msg}")
        saved = export_certificate(cert, cert_path) if cert_path else None
        return HybridModPCertResult(
            certified_exact=True,
            status=cert["status"],
            mode="LP_MODP",
            modulus=p,
            rounds=rounds_done,
            steps_used=len(steps),
            termination=termination,
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            certificate=cert,
            cert_path=saved,
            verify_message=msg,
        )

    for rd in range(1, max_rounds + 1):
        # 1. Check Mod-p refutation directly via C11!
        mp_res = _run_modp()
        if not mp_res.feasible:
            return _finalize("modp_refutation", {"y_refute": mp_res.cert_y}, rd)

        progressed = False

        # 2. Check Mod-p unit deductions on binary variables (or contradiction if p >= 3 and val >= 2!)
        for col, val, cy in mp_res.unit_deductions:
            if col in bin_lookup:
                if val >= 2:
                    return _finalize(
                        "binary_residue_contradiction",
                        {"col": col, "residue": val, "y_modp": cy},
                        rd,
                    )
                if col not in seen_lp_units:
                    seen_lp_units.add(col)
                    steps.append({
                        "kind": "modp_unit_to_lp",
                        "col": col,
                        "val": val,
                        "y_modp": cy,
                    })
                    _append_lp_eq({col: Fraction(1)}, Fraction(val))
                    progressed = True

        # 3. For p == 2, inject deduced binary 2-variable parity locks into LP!
        if p == 2:
            for c1, c2, rhs, cy in mp_res.pair_deductions:
                if c1 in bin_lookup and c2 in bin_lookup:
                    key = (min(c1, c2), max(c1, c2))
                    if key not in seen_lp_pairs:
                        seen_lp_pairs.add(key)
                        steps.append({
                            "kind": "mod2_pair_to_lp",
                            "col1": c1,
                            "col2": c2,
                            "rhs": rhs,
                            "y_modp": cy,
                        })
                        if rhs == 0:
                            _append_lp_eq({c1: Fraction(1), c2: Fraction(-1)}, Fraction(0))
                        else:
                            _append_lp_eq({c1: Fraction(1), c2: Fraction(1)}, Fraction(1))
                        progressed = True

        # 4. Check LP feasibility on current LP!
        if cur_m_lp > 0:
            zero_c = [Fraction(0)] * n
            feas_res = _lp_solve_exact(cur_m_lp, n, cur_lp_rows, cur_lp_cols, cur_lp_vals, cur_lp_b, zero_c, lb_q, ub_q)
            if feas_res.certified_exact and feas_res.status_name == "INFEASIBLE":
                return _finalize("lp_farkas", {"y_farkas": list(feas_res.y)}, rd)

        # 5. Build candidate integer linear forms to pinch via LP duals:
        #    (a) user-supplied forms, (b) C11 elimination-order projected mod-p forms on LP variables,
        #    (c) individual LP variables not yet fixed!
        cand_forms: List[List[int]] = []
        if candidate_int_forms:
            for cf in candidate_int_forms:
                cand_forms.append([int(v) for v in cf])
        if lp_active_vars:
            proj_forms = _extract_projected_modp_targets(modp_A, modp_b_cur, n, p, lp_active_vars, max_proj=24)
            cand_forms.extend(proj_forms)
        # Also include singleton probes for LP-active variables (only if small enough to stay fast)
        if len(lp_active_vars) <= 64:
            for j in lp_active_vars:
                if j not in seen_lp_units:
                    e = [0] * n
                    e[j] = 1
                    cand_forms.append(e)

        # 6. Dual-pinch each candidate integer form c^T x via exact FacetEx bounded LP!
        for c_int in cand_forms:
            key = tuple(c_int)
            if key in seen_pinched_forms or not any(c_int):
                continue
            if cur_m_lp == 0:
                continue
            c_q = [Fraction(v) for v in c_int]
            res_lo = _lp_solve_exact(cur_m_lp, n, cur_lp_rows, cur_lp_cols, cur_lp_vals, cur_lp_b, c_q, lb_q, ub_q)
            if res_lo.certified_exact and res_lo.status_name == "INFEASIBLE":
                return _finalize("lp_farkas", {"y_farkas": list(res_lo.y)}, rd)
            if not (res_lo.certified_exact and res_lo.status_name == "OPTIMAL"):
                continue

            neg_c_q = [-v for v in c_q]
            res_hi = _lp_solve_exact(cur_m_lp, n, cur_lp_rows, cur_lp_cols, cur_lp_vals, cur_lp_b, neg_c_q, lb_q, ub_q)
            if res_hi.certified_exact and res_hi.status_name == "INFEASIBLE":
                return _finalize("lp_farkas", {"y_farkas": list(res_hi.y)}, rd)
            if not (res_hi.certified_exact and res_hi.status_name == "OPTIMAL"):
                continue

            d_lo = _lp_dual_bound_exact(cur_m_lp, n, cur_lp_rows, cur_lp_cols, cur_lp_vals, cur_lp_b, c_q, lb_q, ub_q, res_lo.y)
            d_hi = _lp_dual_bound_exact(cur_m_lp, n, cur_lp_rows, cur_lp_cols, cur_lp_vals, cur_lp_b, neg_c_q, lb_q, ub_q, res_hi.y)
            if d_lo is None or d_hi is None:
                continue

            # For integer x, c^T x in Z, so ceiling(d_lo) <= c^T x <= floor(-d_hi)!
            # Strict dual gap check: gamma_lo := floor(d_lo) + 1 if d_lo not int else int(d_lo)
            gamma_lo = (d_lo.numerator // d_lo.denominator) + (0 if d_lo.denominator == 1 else 1)
            neg_d_hi = -d_hi
            gamma_hi = neg_d_hi.numerator // neg_d_hi.denominator  # floor(-d_hi)
            if gamma_lo > gamma_hi:
                # Even stronger: exact Chvatal-Gomory integer pinch contradiction!
                # Add c^T x = gamma_lo? No, directly record a pinch? Wait: LP interval has NO integer!
                # Emit exact dual pinch contradiction!
                return _finalize(
                    "lp_integer_gap",
                    {
                        "c_int": list(c_int),
                        "y_lo": list(res_lo.y),
                        "y_hi": list(res_hi.y),
                    },
                    rd,
                )
            if gamma_lo == gamma_hi:
                gamma = int(gamma_lo)
                seen_pinched_forms.add(key)
                steps.append({
                    "kind": "lp_dual_pinch",
                    "c_int": list(c_int),
                    "gamma_int": gamma,
                    "y_lo": list(res_lo.y),
                    "y_hi": list(res_hi.y),
                })
                _append_lp_eq({j: Fraction(v) for j, v in enumerate(c_int) if v != 0}, Fraction(gamma))
                _append_modp_eq(c_int, gamma)
                progressed = True
                # Immediately test if this single pinched integer equality triggers a mod-p refutation!
                mp_now = _run_modp()
                if not mp_now.feasible:
                    return _finalize("modp_refutation", {"y_refute": mp_now.cert_y}, rd)

        if not progressed:
            break

    return HybridModPCertResult(
        certified_exact=False,
        status="NOT_REFUTED",
        mode="LP_MODP",
        modulus=p,
        rounds=max_rounds,
        steps_used=len(steps),
        termination="none",
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        verify_message="Hybrid LP |><| Mod-p loop did not derive a contradiction within max_rounds",
    )


def _poly_add(a: Dict[Tuple[int, ...], Fraction], b: Dict[Tuple[int, ...], Fraction], scale: Fraction = Fraction(1)):
    out = dict(a)
    for m, v in b.items():
        nv = out.get(m, Fraction(0)) + scale * v
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def _poly_mul(a: Dict[Tuple[int, ...], Fraction], b: Dict[Tuple[int, ...], Fraction]):
    out: Dict[Tuple[int, ...], Fraction] = {}
    for ma, va in a.items():
        if va == 0:
            continue
        for mb, vb in b.items():
            if vb == 0:
                continue
            mc = tuple(x + y for x, y in zip(ma, mb))
            nv = out.get(mc, Fraction(0)) + va * vb
            if nv == 0:
                out.pop(mc, None)
            else:
                out[mc] = nv
    return out


def _rref_prune_eq_q(A_rows: List[List[Fraction]], b_rows: List[Fraction]):
    """Exact Fraction RREF to drop redundant zero rows and guarantee full row rank (m_red <= n_cols)."""
    if not A_rows:
        return [], [], True
    m = len(A_rows)
    n = len(A_rows[0])
    M = [list(r) + [b] for r, b in zip(A_rows, b_rows)]
    rank = 0
    for col in range(n):
        if rank >= m:
            break
        piv = -1
        for r in range(rank, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv < 0:
            continue
        if piv != rank:
            M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        if pv != 1:
            M[rank] = [v / pv for v in M[rank]]
        for r in range(m):
            if r != rank and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][j] - fac * M[rank][j] for j in range(n + 1)]
        rank += 1
    for r in range(rank, m):
        if M[r][n] != 0:
            return [], [], False
    return [M[r][:n] for r in range(rank)], [M[r][n] for r in range(rank)], True


def _solve_sos_bound_putinar(
    n: int,
    var_names: Sequence[str],
    binary_vars: Sequence[int],
    poly_eqs: Sequence[Dict[Tuple[int, ...], Fraction]],
    poly_ineqs: Sequence[Dict[Tuple[int, ...], Fraction]],
    target_linear: Sequence[int],
    sense: int,
    gamma_target: Fraction,
    degree: int = 2,
    max_denom: int = 10**6,
) -> Optional[dict]:
    """
    Certify exact Putinar/Positivstellensatz SOS identity of degree <= `degree` (currently 2):
      sense * (c^T x) - sense * gamma_target
        === v(x)^T Q v(x) + sum_i mu_i * (x_i^2 - x_i) + sum_k lam_k(x) * h_k(x) + sum_l tau_l * g_l(x)
    IDENTICALLY in Q[x_1, ..., x_n] (zero floats, zero square roots, verified via FacetEx C11+GMP Bareiss LDL^T!).
    Uses support-subspace restriction onto active variables, exact LP fast path (`linprog_exact`)
    for Q = 0 certificates, and direct Clarabel SDP (zero CVXPY dependency!) for quadratic Gram Q.
    """
    import math
    from .sdp_exact import certify_psd_ldl, nt_ipm_sdp_f64

    if degree != 2:
        raise ValueError("certify_hybrid_sos_modp_infeasibility currently supports degree=2 Putinar SOS")

    zero_mon = (0,) * n
    # Target polynomial: P(x) = sense * (c^T x - gamma_target)
    target_poly: Dict[Tuple[int, ...], Fraction] = {}
    const_term = -Fraction(sense) * gamma_target
    if const_term != 0:
        target_poly[zero_mon] = const_term
    for j, cj in enumerate(target_linear):
        if cj != 0:
            mon = tuple(1 if t == j else 0 for t in range(n))
            target_poly[mon] = Fraction(sense * cj)

    # Identify active variables strictly appearing in poly_eqs, poly_ineqs, or target_poly
    active_set = set()
    for poly in list(poly_eqs) + list(poly_ineqs) + [target_poly]:
        for mon in poly:
            for j, e in enumerate(mon):
                if e > 0:
                    active_set.add(j)
    active_vars = sorted(active_set)
    active_bin = [j for j in binary_vars if j in active_set]
    n_act = len(active_vars)

    lin_eqs_idx = [k for k, h in enumerate(poly_eqs) if max((sum(m) for m in h), default=0) <= 1]
    lin_ineqs_idx = [l for l, g in enumerate(poly_ineqs) if max((sum(m) for m in g), default=0) <= 1]

    # 1. Fast exact LP path (Q = [[s0]] with s0 >= 0, constant lam_k, tau_l >= 0):
    #    Uses `linprog_exact` so arbitrary overdetermined m > n systems work cleanly!
    n_le = len(lin_eqs_idx)
    n_li = len(lin_ineqs_idx)
    if n_le + n_li > 0:
        mon_list = [zero_mon] + [tuple(1 if t == j else 0 for t in range(n)) for j in active_vars]
        A_eq_rows = []
        b_eq_rows = []
        n_lp_vars = n_le + n_li + 1  # [lam_0.., tau_0.., s0]
        for r_idx, mon in enumerate(mon_list):
            row = [Fraction(0)] * n_lp_vars
            for idx_k, k in enumerate(lin_eqs_idx):
                v = poly_eqs[k].get(mon, Fraction(0))
                if v != 0:
                    row[idx_k] = v
            for idx_l, l in enumerate(lin_ineqs_idx):
                v = poly_ineqs[l].get(mon, Fraction(0))
                if v != 0:
                    row[n_le + idx_l] = v
            if r_idx == 0:
                row[n_le + n_li] = Fraction(1)
            rhs_v = target_poly.get(mon, Fraction(0))
            if any(v != 0 for v in row) or rhs_v != 0:
                A_eq_rows.append(row)
                b_eq_rows.append(rhs_v)

        bounds_p = [(None, None)] * n_le + [(Fraction(0), None)] * n_li + [(Fraction(0), Fraction(10))]
        c_p = [Fraction(0)] * (n_le + n_li) + [Fraction(-1)]
        A_red, b_red, is_cons = _rref_prune_eq_q(A_eq_rows, b_eq_rows)
        res_q0 = None
        if is_cons:
            if not A_red:
                # Trivially satisfied with all zeros!
                xsol = [Fraction(0)] * n_lp_vars
                Q_mat = [[Fraction(0)]]
                ldl = certify_psd_ldl(Q_mat)
                if ldl.is_psd:
                    return {
                        "sense": int(sense),
                        "gamma": gamma_target,
                        "basis_monomials": [zero_mon],
                        "Q_mat": Q_mat,
                        "Q_ldl": ldl,
                        "bool_mu": {},
                        "eq_multipliers": [{} for _ in range(len(poly_eqs))],
                        "ineq_multipliers": [Fraction(0)] * len(poly_ineqs),
                    }
            else:
                # Solve compact full-row-rank exact LP directly with C11+GMP `solve_lp_bounded`!
                rr_q, cc_q, vv_q = [], [], []
                for ri, row in enumerate(A_red):
                    for ci, v in enumerate(row):
                        if v != 0:
                            rr_q.append(ri); cc_q.append(ci); vv_q.append(v)
                lb_q0 = [b[0] for b in bounds_p]
                ub_q0 = [b[1] for b in bounds_p]
                try:
                    res_q0 = _lp_solve_exact(len(A_red), n_lp_vars, rr_q, cc_q, vv_q, b_red, c_p, lb_q0, ub_q0)
                except Exception:
                    res_q0 = None
        if res_q0 is not None and res_q0.certified_exact and res_q0.status_name == "OPTIMAL":
            xsol = res_q0.x
            s0 = xsol[n_le + n_li]
            lam_polys: List[Dict[Tuple[int, ...], Fraction]] = [{} for _ in range(len(poly_eqs))]
            for idx_k, k in enumerate(lin_eqs_idx):
                if xsol[idx_k] != 0:
                    lam_polys[k] = {zero_mon: xsol[idx_k]}
            tau_vals = [Fraction(0)] * len(poly_ineqs)
            for idx_l, l in enumerate(lin_ineqs_idx):
                tau_vals[l] = xsol[n_le + idx_l]
            Q_mat = [[s0]]
            ldl = certify_psd_ldl(Q_mat)
            if ldl.is_psd:
                return {
                    "sense": int(sense),
                    "gamma": gamma_target,
                    "basis_monomials": [zero_mon],
                    "Q_mat": Q_mat,
                    "Q_ldl": ldl,
                    "bool_mu": {},
                    "eq_multipliers": lam_polys,
                    "ineq_multipliers": tau_vals,
                }

    # 2. General degree-2 Putinar SDP path via FacetEx's own ZERO-dependency `nt_ipm_sdp_f64`!
    # Basis v(x) = [1, x_{a_0}, ..., x_{a_{n_act-1}}] on active variables only (size N = n_act + 1)
    basis_mons = [zero_mon] + [tuple(1 if t == j else 0 for t in range(n)) for j in active_vars]
    N = len(basis_mons)

    # Map active monomials up to degree 2
    all_mons: List[Tuple[int, ...]] = list(basis_mons)
    for ii in range(n_act):
        for jj in range(ii, n_act):
            e = [0] * n
            e[active_vars[ii]] += 1
            e[active_vars[jj]] += 1
            all_mons.append(tuple(e))
    mon_to_idx = {m: idx for idx, m in enumerate(all_mons)}
    M = len(all_mons)

    # Block layout for multi-block `nt_ipm_sdp_f64`:
    #   Block 0        : N x N PSD Gram matrix Q
    #   Blocks 1..K-1  : 1 x 1 nonnegative scalar blocks:
    #                    - for each bi in active_bin: (mu_pos, mu_neg) -> mu = mu_pos - mu_neg
    #                    - for each l in poly_ineqs : tau_l >= 0
    #                    - for each k, bm in lam_bases[k]: (lam_pos, lam_neg)
    # Objective C minimizes small L1 penalty on scalar multipliers (keeps problem strictly bounded
    # and encourages clean sparse rational multipliers!) + 1e-6 * tr(Q).
    n_b = len(active_bin)
    n_ineq = len(poly_ineqs)
    lam_bases: List[List[Tuple[int, ...]]] = []
    for h in poly_eqs:
        d_h = max((sum(m) for m in h), default=0)
        if d_h > 2:
            lam_bases.append([])
        elif d_h <= 1:
            lam_bases.append(basis_mons)
        else:
            lam_bases.append([zero_mon])

    block_cursor = 1
    mu_blk_idx: List[Tuple[int, int]] = []
    for _ in range(n_b):
        mu_blk_idx.append((block_cursor, block_cursor + 1))
        block_cursor += 2
    tau_blk_idx: List[int] = []
    for _ in range(n_ineq):
        tau_blk_idx.append(block_cursor)
        block_cursor += 1
    lam_blk_idx: List[List[Tuple[int, int]]] = []
    for lbase in lam_bases:
        pairs_k = []
        for _ in lbase:
            pairs_k.append((block_cursor, block_cursor + 1))
            block_cursor += 2
        lam_blk_idx.append(pairs_k)
    n_blocks = block_cursor

    def _empty_row_blocks():
        return [[[0.0] * N for _ in range(N)]] + [[[0.0]] for _ in range(1, n_blocks)]

    A_blocks = [_empty_row_blocks() for _ in range(M)]
    b_vec = [float(target_poly.get(m, Fraction(0))) for m in all_mons]

    # Gram Q contribution: <A_m, Q> = sum_{i<=j: b_i*b_j = m} (1 if i==j else 2) Q[i][j]
    # Note: symmetric inner product <A, Q> = sum_{i,j} A[i][j]*Q[i][j], so setting A[i][j]=A[j][i]=1 gives 2*Q[i][j]!
    for i in range(N):
        for j in range(i, N):
            pm = tuple(a + b for a, b in zip(basis_mons[i], basis_mons[j]))
            midx = mon_to_idx[pm]
            A_blocks[midx][0][i][j] = 1.0
            A_blocks[midx][0][j][i] = 1.0

    # Boolean ideal mu_j * (x_j^2 - x_j)
    for bi, var_j in enumerate(active_bin):
        bp, bn = mu_blk_idx[bi]
        m2 = tuple(2 if t == var_j else 0 for t in range(n))
        m1 = tuple(1 if t == var_j else 0 for t in range(n))
        i2, i1 = mon_to_idx[m2], mon_to_idx[m1]
        A_blocks[i2][bp][0][0] += 1.0
        A_blocks[i2][bn][0][0] -= 1.0
        A_blocks[i1][bp][0][0] -= 1.0
        A_blocks[i1][bn][0][0] += 1.0

    # Inequality multipliers tau_l * g_l(x)
    for l, g in enumerate(poly_ineqs):
        bl = tau_blk_idx[l]
        for gm, gv in g.items():
            if gm in mon_to_idx:
                A_blocks[mon_to_idx[gm]][bl][0][0] += float(gv)

    # Equality multipliers lam_k(x) * h_k(x)
    for k, h in enumerate(poly_eqs):
        for bi, bm in enumerate(lam_bases[k]):
            bp, bn = lam_blk_idx[k][bi]
            for hm, hv in h.items():
                pm = tuple(a + b for a, b in zip(bm, hm))
                if pm in mon_to_idx:
                    fv = float(hv)
                    A_blocks[mon_to_idx[pm]][bp][0][0] += fv
                    A_blocks[mon_to_idx[pm]][bn][0][0] -= fv

    # Drop any completely zero monomial rows (keeps A_blocks full row rank for NT-IPM!)
    keep_rows = [
        r for r in range(M)
        if b_vec[r] != 0.0
        or any(A_blocks[r][0][i][j] != 0.0 for i in range(N) for j in range(N))
        or any(A_blocks[r][bk][0][0] != 0.0 for bk in range(1, n_blocks))
    ]
    A_blocks = [A_blocks[r] for r in keep_rows]
    b_vec = [b_vec[r] for r in keep_rows]

    C_blocks = [
        [[1e-4 if i == j else 0.0 for j in range(N)] for i in range(N)]
    ] + [[[1.0]] for _ in range(1, n_blocks)]

    res_ipm = nt_ipm_sdp_f64(A_blocks, b_vec, C_blocks, tol=1e-9, max_iter=100)
    if "X" not in res_ipm:
        return None
    X_sol = res_ipm["X"]

    def _snap(val_f: float, den: int) -> Fraction:
        if abs(val_f) < 1e-7:
            return Fraction(0)
        return Fraction(val_f).limit_denominator(den)

    for den in (12, 60, 1000, max_denom):
        mu_q = {
            var_j: _snap(float(X_sol[mu_blk_idx[bi][0]][0][0] - X_sol[mu_blk_idx[bi][1]][0][0]), den)
            for bi, var_j in enumerate(active_bin)
        }
        tau_q = [
            max(Fraction(0), _snap(float(X_sol[tau_blk_idx[l]][0][0]), den))
            for l in range(n_ineq)
        ]
        lam_q: List[Dict[Tuple[int, ...], Fraction]] = []
        for k, lbase in enumerate(lam_bases):
            d_map: Dict[Tuple[int, ...], Fraction] = {}
            for bi, bm in enumerate(lbase):
                bp, bn = lam_blk_idx[k][bi]
                sv = _snap(float(X_sol[bp][0][0] - X_sol[bn][0][0]), den)
                if sv != 0:
                    d_map[bm] = sv
            lam_q.append(d_map)

        # Compute exact residual polynomial R(x) = target - mu*(x^2-x) - sum lam*h - sum tau*g
        R = dict(target_poly)
        for var_j, mv in mu_q.items():
            if mv != 0:
                m2 = tuple(2 if t == var_j else 0 for t in range(n))
                m1 = tuple(1 if t == var_j else 0 for t in range(n))
                R = _poly_add(R, {m2: Fraction(1), m1: Fraction(-1)}, -mv)
        for k, h in enumerate(poly_eqs):
            if lam_q[k]:
                R = _poly_add(R, _poly_mul(lam_q[k], h), Fraction(-1))
        for l, g in enumerate(poly_ineqs):
            if tau_q[l] != 0:
                R = _poly_add(R, g, -tau_q[l])

        # Exact unique Gram mapping on active degree-2 basis [1, x_{a_0}, ..., x_{a_{n_act-1}}]
        act_pos = {var_j: idx + 1 for idx, var_j in enumerate(active_vars)}
        Q_mat = [[Fraction(0)] * N for _ in range(N)]
        ok_map = True
        for mon, val in R.items():
            deg_m = sum(mon)
            if deg_m == 0:
                Q_mat[0][0] = val
            elif deg_m == 1:
                v_j = mon.index(1)
                if v_j not in act_pos:
                    ok_map = False; break
                idx = act_pos[v_j]
                Q_mat[0][idx] = val / 2
                Q_mat[idx][0] = val / 2
            elif deg_m == 2:
                nz = [t for t, e in enumerate(mon) if e > 0]
                if any(t not in act_pos for t in nz):
                    ok_map = False; break
                if len(nz) == 1:
                    idx = act_pos[nz[0]]
                    Q_mat[idx][idx] = val
                else:
                    i1, i2 = act_pos[nz[0]], act_pos[nz[1]]
                    Q_mat[i1][i2] = val / 2
                    Q_mat[i2][i1] = val / 2
            else:
                ok_map = False
                break
        if not ok_map:
            continue

        ldl = certify_psd_ldl(Q_mat)
        if ldl.is_psd:
            return {
                "sense": int(sense),
                "gamma": gamma_target,
                "basis_monomials": basis_mons,
                "Q_mat": Q_mat,
                "Q_ldl": ldl,
                "bool_mu": mu_q,
                "eq_multipliers": lam_q,
                "ineq_multipliers": tau_q,
            }
    return None


def certify_hybrid_sos_modp_infeasibility(
    var_names: Sequence[str],
    poly_eqs: Sequence[Dict[Tuple[int, ...], Any]],
    poly_ineqs: Sequence[Dict[Tuple[int, ...], Any]],
    modp_rows: Sequence[int],
    modp_cols: Sequence[int],
    modp_vals: Sequence[int],
    modp_b: Sequence[int],
    p: int = 2,
    binary_vars: Optional[Sequence[int]] = None,
    candidate_int_forms: Optional[Sequence[Sequence[int]]] = None,
    degree: int = 2,
    model_name: str = "unnamed_hybrid_sos_modp",
    cert_path: Optional[str] = None,
) -> HybridModPCertResult:
    """
    Exact Coupled Sum-of-Squares (SOS) |><| Mod-p Infeasibility Certifier!

    Directly operationalizes the coupled proof system SOS_d |><| PC_p:
      1. Runs native C11 `solve_modp_linear` in elimination order to automatically project out
         auxiliary/Tseitin edge variables and discover integer linear forms c^T x constrained mod p.
      2. Uses exact zero-sqrt rational Putinar SOS (`certify_psd_ldl` via C11+GMP Bareiss LDL^T)
         to certify exact lower & upper integer bounds gamma-1 < gamma_lo <= c^T x <= gamma_hi < gamma+1,
         pinning c^T x = gamma in Z (and hence c^T x == gamma (mod p)).
      3. Feeds the certified integer equality into C11 `solve_modp_linear` to obtain an exact F_p
         Nullstellensatz refutation y^T A == 0, y^T b == 1 (mod p).
      4. Exports a self-contained SHA-256 `FacetEx-Hybrid-ModP-Cert-v1` (mode `SOS_MODP`) certificate
         verified term-by-term over Q and F_p by pure-Python `facetex-verify`.
    """
    t0 = time.perf_counter()
    n = len(var_names)
    p = int(p)
    bin_set = sorted(set(int(j) for j in (range(n) if binary_vars is None else binary_vars)))

    eqs_q: List[Dict[Tuple[int, ...], Fraction]] = [
        {tuple(int(e) for e in m): _to_frac(v) for m, v in h.items() if _to_frac(v) != 0}
        for h in poly_eqs
    ]
    ineqs_q: List[Dict[Tuple[int, ...], Fraction]] = [
        {tuple(int(e) for e in m): _to_frac(v) for m, v in g.items() if _to_frac(v) != 0}
        for g in poly_ineqs
    ]

    m_mp_init = len(modp_b)
    init_mp_rows = [int(r) for r in modp_rows]
    init_mp_cols = [int(c) for c in modp_cols]
    init_mp_vals = [int(v) % p for v in modp_vals]
    init_mp_b = [int(v) % p for v in modp_b]

    modp_A: List[List[int]] = [[0] * n for _ in range(m_mp_init)]
    for r, c, v in zip(init_mp_rows, init_mp_cols, init_mp_vals):
        modp_A[r][c] = (modp_A[r][c] + v) % p
    modp_b_cur = list(init_mp_b)

    steps: List[dict] = []

    def _run_modp():
        rr, cc, vv = [], [], []
        for i, row in enumerate(modp_A):
            for j, val in enumerate(row):
                if val % p != 0:
                    rr.append(i)
                    cc.append(j)
                    vv.append(val % p)
        return solve_modp_linear(len(modp_A), n, p, rr, cc, vv, modp_b_cur)

    def _finalize(y_refute: List[int]) -> HybridModPCertResult:
        cert = build_hybrid_modp_certificate_dict(
            mode="SOS_MODP",
            modulus=p,
            n=n,
            binary_vars=bin_set,
            sos_problem={
                "var_names": list(var_names),
                "degree": int(degree),
                "poly_eqs": eqs_q,
                "poly_ineqs": ineqs_q,
            },
            modp_problem={
                "m": m_mp_init,
                "n": n,
                "rows": init_mp_rows,
                "cols": init_mp_cols,
                "vals": init_mp_vals,
                "b": init_mp_b,
            },
            steps=steps,
            termination="modp_refutation",
            final_witness={"y_refute": y_refute},
            model_name=model_name,
        )
        ok, msg = verify_hybrid_modp_certificate_dict(cert)
        if not ok:
            raise RuntimeError(f"Internal self-verification failed on SOS|><|Mod-p certificate: {msg}")
        saved = export_certificate(cert, cert_path) if cert_path else None
        return HybridModPCertResult(
            certified_exact=True,
            status=cert["status"],
            mode="SOS_MODP",
            modulus=p,
            rounds=1,
            steps_used=len(steps),
            termination="modp_refutation",
            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            certificate=cert,
            cert_path=saved,
            verify_message=msg,
        )

    # 1. Check immediate Mod-p infeasibility
    mp0 = _run_modp()
    if not mp0.feasible:
        return _finalize(mp0.cert_y)

    # 2. Identify variables constrained by polynomial eqs/ineqs for automatic elimination-order projection!
    poly_active_vars = set()
    for poly in list(eqs_q) + list(ineqs_q):
        for mon in poly:
            for j, e in enumerate(mon):
                if e > 0:
                    poly_active_vars.add(j)

    cand_forms: List[List[int]] = []
    if candidate_int_forms:
        cand_forms.extend([int(v) for v in cf] for cf in candidate_int_forms)
    if poly_active_vars:
        cand_forms.extend(
            _extract_projected_modp_targets(modp_A, modp_b_cur, n, p, sorted(poly_active_vars), max_proj=24)
        )

    # 3. For each candidate integer form c^T x, find exact integer target gamma via float64 probe / LP
    #    and certify BOTH c^T x >= gamma and c^T x <= gamma with exact zero-sqrt SOS!
    seen_forms = set()
    for c_int in cand_forms:
        key = tuple(c_int)
        if key in seen_forms or not any(c_int):
            continue
        seen_forms.add(key)

        # Estimate gamma by solving linear relaxation on linear constraints (or quick float64 SOS if quadratic)
        gamma_guess = _estimate_pinned_integer_gamma(n, bin_set, eqs_q, ineqs_q, c_int)
        if gamma_guess is None:
            continue

        lo_cert = _solve_sos_bound_putinar(n, var_names, bin_set, eqs_q, ineqs_q, c_int, +1, Fraction(gamma_guess), degree=degree)
        if lo_cert is None:
            continue
        hi_cert = _solve_sos_bound_putinar(n, var_names, bin_set, eqs_q, ineqs_q, c_int, -1, Fraction(gamma_guess), degree=degree)
        if hi_cert is None:
            continue

        steps.append({
            "kind": "sos_pinch",
            "c_int": list(c_int),
            "gamma_int": int(gamma_guess),
            "lower_sos": lo_cert,
            "upper_sos": hi_cert,
        })
        modp_A.append([int(v) % p for v in c_int])
        modp_b_cur.append(int(gamma_guess) % p)

        mp_now = _run_modp()
        if not mp_now.feasible:
            return _finalize(mp_now.cert_y)

    return HybridModPCertResult(
        certified_exact=False,
        status="NOT_REFUTED",
        mode="SOS_MODP",
        modulus=p,
        rounds=1,
        steps_used=len(steps),
        termination="none",
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
        verify_message="Hybrid SOS |><| Mod-p did not derive a contradiction on candidate forms",
    )


def _estimate_pinned_integer_gamma(
    n: int,
    bin_set: Sequence[int],
    eqs_q: Sequence[Dict[Tuple[int, ...], Fraction]],
    ineqs_q: Sequence[Dict[Tuple[int, ...], Fraction]],
    c_int: Sequence[int],
) -> Optional[int]:
    """Quickly find an integer value gamma where c^T x is pinched to gamma by the polynomial system."""
    # First check pure linear constraints via exact LP (exact & super fast!)
    lin_eqs = [h for h in eqs_q if max((sum(m) for m in h), default=0) <= 1]
    lin_ineqs = [g for g in ineqs_q if max((sum(m) for m in g), default=0) <= 1]
    zero_mon = (0,) * n

    if lin_eqs or lin_ineqs:
        n_slacks = len(lin_ineqs)
        n_tot = n + n_slacks
        m_tot = len(lin_eqs) + len(lin_ineqs)
        rows, cols, vals, b = [], [], [], []
        r_idx = 0
        for h in lin_eqs:
            rhs = -h.get(zero_mon, Fraction(0))
            for mon, v in h.items():
                if sum(mon) == 1:
                    rows.append(r_idx)
                    cols.append(mon.index(1))
                    vals.append(v)
            b.append(rhs)
            r_idx += 1
        for sl_i, g in enumerate(lin_ineqs):
            # g(x) >= 0  <=>  sum a_j x_j - s_l = -g_0, s_l >= 0
            rhs = -g.get(zero_mon, Fraction(0))
            for mon, v in g.items():
                if sum(mon) == 1:
                    rows.append(r_idx)
                    cols.append(mon.index(1))
                    vals.append(v)
            rows.append(r_idx)
            cols.append(n + sl_i)
            vals.append(Fraction(-1))
            b.append(rhs)
            r_idx += 1
        bin_lookup = set(bin_set)
        lb = [Fraction(0) if j in bin_lookup else None for j in range(n)] + [Fraction(0)] * n_slacks
        ub = [Fraction(1) if j in bin_lookup else None for j in range(n)] + [None] * n_slacks
        c_lo = [Fraction(v) for v in c_int] + [Fraction(0)] * n_slacks
        c_hi = [-v for v in c_lo]
        r1 = _lp_solve_exact(m_tot, n_tot, rows, cols, vals, b, c_lo, lb, ub)
        r2 = _lp_solve_exact(m_tot, n_tot, rows, cols, vals, b, c_hi, lb, ub)
        if r1.certified_exact and r2.certified_exact and r1.status_name == "OPTIMAL" and r2.status_name == "OPTIMAL":
            lo_q = r1.objective
            hi_q = -r2.objective
            g_lo = (lo_q.numerator // lo_q.denominator) + (0 if lo_q.denominator == 1 else 1)
            g_hi = hi_q.numerator // hi_q.denominator
            if g_lo == g_hi:
                return int(g_lo)

    # Fallback: FacetEx's own ZERO-dependency `nt_ipm_sdp_f64` degree-2 moment SDP on active variables!
    import math
    from .sdp_exact import nt_ipm_sdp_f64

    active_set = {j for j, v in enumerate(c_int) if v != 0}
    for poly in list(eqs_q) + list(ineqs_q):
        for mon in poly:
            for j, e in enumerate(mon):
                if e > 0:
                    active_set.add(j)
    active_vars = sorted(active_set)
    act_pos = {var_j: idx + 1 for idx, var_j in enumerate(active_vars)}
    N = len(active_vars) + 1
    deg2_ineqs = [g for g in ineqs_q if max((sum(m) for m in g), default=0) <= 2]
    n_sl = len(deg2_ineqs)
    n_blocks = 1 + n_sl

    def _empty_m_row():
        return [[[0.0] * N for _ in range(N)]] + [[[0.0]] for _ in range(n_sl)]

    def _fill_poly_mom(mat_0: List[List[float]], poly: Dict[Tuple[int, ...], Fraction]) -> float:
        const = 0.0
        for mon, v in poly.items():
            d = sum(mon)
            fv = float(v)
            if d == 0:
                const += fv
            elif d == 1:
                idx = act_pos[mon.index(1)]
                mat_0[0][idx] += 0.5 * fv
                mat_0[idx][0] += 0.5 * fv
            elif d == 2:
                nz = [t for t, e in enumerate(mon) if e > 0]
                if len(nz) == 1:
                    idx = act_pos[nz[0]]
                    mat_0[idx][idx] += fv
                else:
                    i1, i2 = act_pos[nz[0]], act_pos[nz[1]]
                    mat_0[i1][i2] += 0.5 * fv
                    mat_0[i2][i1] += 0.5 * fv
        return const

    A_blks, b_v = [], []
    # M[0, 0] == 1
    row0 = _empty_m_row()
    row0[0][0][0] = 1.0
    A_blks.append(row0); b_v.append(1.0)

    # Boolean M[i, i] - M[0, i] == 0
    bin_lookup = set(bin_set)
    for var_j in active_vars:
        if var_j in bin_lookup:
            idx = act_pos[var_j]
            rb = _empty_m_row()
            rb[0][idx][idx] = 1.0
            rb[0][0][idx] = -0.5
            rb[0][idx][0] = -0.5
            A_blks.append(rb); b_v.append(0.0)

    # Polynomial equalities h(M) == 0
    for h in eqs_q:
        if max((sum(m) for m in h), default=0) <= 2:
            rh = _empty_m_row()
            c0 = _fill_poly_mom(rh[0], h)
            A_blks.append(rh); b_v.append(-c0)

    # Polynomial inequalities g_l(M) - s_l == 0, s_l >= 0
    for sl_i, g in enumerate(deg2_ineqs):
        rg = _empty_m_row()
        c0 = _fill_poly_mom(rg[0], g)
        rg[1 + sl_i][0][0] = -1.0
        A_blks.append(rg); b_v.append(-c0)

    C_lo = _empty_m_row()
    for var_j in active_vars:
        if c_int[var_j] != 0:
            idx = act_pos[var_j]
            C_lo[0][0][idx] = 0.5 * float(c_int[var_j])
            C_lo[0][idx][0] = 0.5 * float(c_int[var_j])
    C_hi = [[[-v for v in r] for r in C_lo[0]]] + [[[0.0]] for _ in range(n_sl)]

    sol_lo = nt_ipm_sdp_f64(A_blks, b_v, C_lo, tol=1e-8, max_iter=80)
    sol_hi = nt_ipm_sdp_f64(A_blks, b_v, C_hi, tol=1e-8, max_iter=80)
    if "p_obj" not in sol_lo or "p_obj" not in sol_hi:
        return None
    g_lo = int(math.ceil(float(sol_lo["p_obj"]) - 1e-5))
    g_hi = int(math.floor(float(-sol_hi["p_obj"]) + 1e-5))
    if g_lo == g_hi:
        return g_lo
    return None
