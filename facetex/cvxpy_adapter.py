"""
CVXPY Solver Interface for FacetEx (Exact Rational Q LP, Convex QP, SOCP & SDP).

Provides two standard CVXPY solver classes (following CVXPY's `HIGHS`/`GUROBI` dual
QP + Conic architecture) plus a one-line runtime registrar:

    import cvxpy as cp
    import facetex as fx

    fx.register_cvxpy_solver()              # registers solver="FACETEX"
    prob.solve(solver="FACETEX")            # works for LP, QP, SOCP, and SDP!

Or pass an explicit solver instance directly (no global registration needed):

    from facetex.cvxpy_adapter import get_cvxpy_solvers
    FACETEX_QP, FACETEX_CONIC = get_cvxpy_solvers()
    prob.solve(solver=FACETEX_QP)           # LP / Convex QP
    prob.solve(solver=FACETEX_CONIC)        # LP / SOCP / SDP

Exactness Scope & Canonicalization Boundary
-------------------------------------------
CVXPY's modeling and canonicalization pipeline (`Constant`, `CanonBackend`,
`apply_parameters`, `invert()`) operates in IEEE-754 `float64`, and certain conic
atoms perform floating-point numerical decompositions (e.g., conic `quad_form` via
`decomp_quad`, `pnorm`/`power`).

Accordingly, through CVXPY, FacetEx certifies **the canonicalized problem data**
(`(P, q, A, b, F, g)` or `(A, b, c, dims)`), interpreting every finite `float64`
entry as its exact dyadic rational `m * 2^e` in Q:
  - Zero solver-side rounding error on LP, Convex QP, SOCP, and standalone pure-LMI SDP.
  - Exact SHA-256 `.fxcert.json` certificates exported via `cert_path=...` carry
    top-level `"metadata": {"scope": "cvxpy_canonical_problem", ...}` and commit
    to the exact canonical problem matrices handed to the solver.
  - On hybrid warm-started SDPs, `certified_exact` is `True` ONLY when every primal
    and dual PSD block is certified with zero diagonal shift (`max_psd_shift == 0.0`);
    boundary SDPs certified with a small rational shift `S + delta*I >> 0` explicitly
    report `certified_exact=False`, `certified_shifted_psd=True`, and `max_psd_shift`
    (pass `strict_exact=True` to downgrade shifted solves to `OPTIMAL_INACCURATE`).
  - For end-to-end mathematical proofs starting directly from exact `int` /
    `fractions.Fraction` inputs without float64 canonicalization, use FacetEx's
    native rational API (`linprog_exact`, `quadprog_exact`, `solve_socp`,
    `certify_sdp_dual_bound`, `certify_sos_polynomial`, etc.).

Zero hard import-time dependencies: `cvxpy`, `numpy`, and `scipy` are imported
lazily so `import facetex` remains 100% pure Python + libfacetex.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
import os
import time
from typing import Any, Dict, List, Optional, Tuple


FACETEX_SOLVER_NAME = "FACETEX"
CVXPY_CERT_SCOPE = "cvxpy_canonical_problem"
CVXPY_FLOAT64_MODE = "exact_dyadic"
_CVXPY_CERT_SCOPE_NOTE = (
    "Exact rational certificate of the canonicalized CVXPY problem data "
    "(interpreting finite float64 entries as exact dyadic rationals m * 2^e). "
    "Does not certify pre-canonicalization float64 arithmetic or numerical "
    "canonicalizers (e.g., conic quad_form decomp_quad, pnorm/power), nor "
    "float64 rounding during CVXPY solution inversion."
)


def _annotate_cvxpy_cert_file(
    cert_path: Optional[str],
    *,
    solver_class: str,
    problem_class: str,
) -> None:
    """Attach canonical-scope metadata to an exported `.fxcert.json` without altering `problem_sha256`."""
    if not cert_path or not os.path.exists(cert_path):
        return
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    meta = dict(cert.get("metadata", {}))
    meta.update(
        {
            "scope": CVXPY_CERT_SCOPE,
            "canonical_float64_mode": CVXPY_FLOAT64_MODE,
            "solver_class": solver_class,
            "problem_class": problem_class,
            "note": _CVXPY_CERT_SCOPE_NOTE,
        }
    )
    cert["metadata"] = meta
    with open(cert_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2)


# =============================================================================
# 1. Exact Rational Helpers (1-NNZ Bound Lifting, Free-Var Elimination, PSD)
# =============================================================================

def _to_frac(v: Any) -> Fraction:
    if isinstance(v, Fraction):
        return v
    if isinstance(v, (int, bool)):
        return Fraction(int(v))
    fv = float(v)
    if fv == 0.0:
        return Fraction(0)
    return Fraction(fv)


def _extract_simple_bounds(F_csc, g_vec, n: int):
    """
    Lift 1-nonzero inequality rows (`a * x_j <= rhs`) into native box bounds `(lb, ub)`
    whenever the bound slot for column `j` is still free (1-to-1 exact dual mapping!).
    Returns `(F_rem, g_rem, rem_orig_rows, bounds, lo_map, up_map)`.
    """
    import numpy as np
    import scipy.sparse as sp

    m_ineq = len(g_vec) if g_vec is not None else 0
    if m_ineq == 0 or F_csc is None:
        return None, None, [], [(None, None)] * n, {}, {}

    F_csr = sp.csr_matrix(F_csc)
    lb = [None] * n
    ub = [None] * n
    lo_map: Dict[int, Tuple[int, float]] = {}  # col -> (orig_row, neg_val)
    up_map: Dict[int, Tuple[int, float]] = {}  # col -> (orig_row, pos_val)
    rem_rows: List[int] = []

    indptr = F_csr.indptr
    indices = F_csr.indices
    data = F_csr.data

    for i in range(m_ineq):
        start, end = int(indptr[i]), int(indptr[i + 1])
        # Count genuinely nonzero entries in row i
        nz_col = -1
        nz_val = 0.0
        nz_cnt = 0
        for p in range(start, end):
            v = float(data[p])
            if v != 0.0:
                nz_cnt += 1
                nz_col = int(indices[p])
                nz_val = v
                if nz_cnt > 1:
                    break
        if nz_cnt == 1:
            rhs = float(g_vec[i])
            if nz_val < 0.0 and lb[nz_col] is None:
                # nz_val * x_j <= rhs  <=>  x_j >= rhs / nz_val
                lb[nz_col] = _to_frac(rhs) / _to_frac(nz_val)
                lo_map[nz_col] = (i, nz_val)
                continue
            if nz_val > 0.0 and ub[nz_col] is None:
                # nz_val * x_j <= rhs  <=>  x_j <= rhs / nz_val
                ub[nz_col] = _to_frac(rhs) / _to_frac(nz_val)
                up_map[nz_col] = (i, nz_val)
                continue
        rem_rows.append(i)

    bounds = [(lb[j], ub[j]) for j in range(n)]
    if rem_rows:
        F_rem = F_csr[rem_rows, :].tocsc()
        g_rem = np.asarray(g_vec, dtype=float)[rem_rows]
    else:
        F_rem, g_rem = None, None
    return F_rem, g_rem, rem_rows, bounds, lo_map, up_map


def _certify_pd_congruence_int(S_frac: List[List[Fraction]], S_f64) -> Tuple[bool, str]:
    """
    Exact rational O(n^3) zero-bit-growth positive-definiteness proof for symmetric
    rational matrix S_frac (works fast even for 100x100 matrices!):
      1. Compute float64 Cholesky R = chol(S_f64), W_f64 = R^{-1}.
      2. Scale & round W to integer matrix W_int (no denominators!).
      3. Clear common denominator D_S of S_frac -> exact integer matrix S_int.
      4. Compute M = W_int @ S_int @ W_int^T in exact Python arbitrary-precision ints.
      5. Check exact strict diagonal dominance: M[i][i] > sum_{j!=i} |M[i][j]| for all i.
    Since M = W_int S_int W_int^T >> 0 implies W_int has full rank, S_frac >> 0 is 100%
    mathematically proven with zero floating-point trust!
    """
    import numpy as np

    d = len(S_frac)
    if d == 0:
        return True, "empty"
    if d == 1:
        return (S_frac[0][0] >= 0), "1x1"

    # Quick float64 Cholesky preconditioner
    try:
        L = np.linalg.cholesky(0.5 * (S_f64 + S_f64.T))
        W = np.linalg.solve(L, np.eye(d))
    except np.linalg.LinAlgError:
        return False, "not_pd_f64"

    # Clear denominators cleanly: check if common LCM is small (<= 128 bits);
    # otherwise bound by exact LCM anyway (fixed-power-of-2 x_q keeps LCM <= 64 bits!).
    den_lcm = 1
    for i in range(d):
        for j in range(i, d):
            den_lcm = math.lcm(den_lcm, S_frac[i][j].denominator)
    S_int = [[0] * d for _ in range(d)]
    for i in range(d):
        for j in range(i, d):
            v = int(S_frac[i][j] * den_lcm)
            S_int[i][j] = v
            S_int[j][i] = v

    # Integerize W with 28-bit mantissa scaling per row (keeps M ~ 2^56 * D_S * I, handles kappa ~ 1e10!)
    W_int = [[0] * d for _ in range(d)]
    for i in range(d):
        row_max = float(np.max(np.abs(W[i])))
        if row_max <= 0.0:
            return False, "zero_row"
        sc = (1 << 28) / row_max
        for j in range(d):
            W_int[i][j] = int(round(float(W[i, j]) * sc))

    # Compute T = W_int @ S_int and M = T @ W_int^T in exact Python big-ints!
    # Using object-dtype numpy matmul executes exact Python big-int arithmetic fast in C loops.
    W_obj = np.array(W_int, dtype=object)
    S_obj = np.array(S_int, dtype=object)
    M_obj = (W_obj @ S_obj) @ W_obj.T

    for i in range(d):
        diag_i = M_obj[i, i]
        if diag_i <= 0:
            return False, "diag_nonpos"
        off_sum = 0
        row_i = M_obj[i]
        for j in range(d):
            if j != i:
                v = row_i[j]
                off_sum += -v if v < 0 else v
        if diag_i <= off_sum:
            return False, "gershgorin_fail"
    return True, "int_congruence_gershgorin"


def _certify_psd_matrix_exact(S_frac: List[List[Fraction]], S_f64) -> Tuple[bool, str]:
    """Certify exact rational S_frac >= 0 via fast congruence Gershgorin (PD) or exact LDL^T (PSD)."""
    from .sdp_exact import certify_psd_ldl

    d = len(S_frac)
    if d == 0:
        return True, "empty"
    if d == 1:
        return (S_frac[0][0] >= 0), "1x1"
    # Try fast O(n^3) zero-bit-growth integer congruence certificate first (strictly PD)
    ok_cg, tag_cg = _certify_pd_congruence_int(S_frac, S_f64)
    if ok_cg:
        return True, tag_cg
    # Boundary/rank-deficient PSD matrix (small/medium d <= 32): exact zero-sqrt rational LDL^T!
    if d <= 32:
        res = certify_psd_ldl(S_frac)
        return bool(res.is_psd), "exact_ldl"
    return False, "psd_uncertified"


def _eliminate_free_dual_cols_socp(A_eq_csc, b_eq, A_c_csc, b_c, c_vec):
    """
    Eliminate `m_eq` free variables `z_eq` from the dual SOCP equality system:
        min  b_eq^T z_eq + b_c^T z_c
        s.t. A_eq^T z_eq + A_c^T z_c = -c,   z_c in K
    using exact sparse rational Gaussian elimination so `z_eq` is NEVER split into
    `z+ - z-` (preserving dual Slater's condition!).

    Returns dict with reduced `(m_red, n_cone, a_rows, a_cols, a_vals, b_red, c_red)`
    plus exact back-substitution metadata to recover full primal `x` and dual `z_eq`.
    """
    import scipy.sparse as sp

    n = len(c_vec)
    m_eq = len(b_eq) if b_eq is not None else 0
    n_cone = len(b_c)

    # Convert rows of [A_eq^T | A_c^T | -c] into sparse exact Fraction row dicts
    # Row r in 0..n-1: sum_{k} E[r][k] z_eq[k] + sum_{j} C[r][j] z_c[j] = rhs[r]
    E_rows: List[Dict[int, Fraction]] = [{} for _ in range(n)]
    if m_eq > 0 and A_eq_csc is not None:
        coo_e = sp.coo_matrix(A_eq_csc)
        for r_eq, col_x, v in zip(coo_e.row.tolist(), coo_e.col.tolist(), coo_e.data.tolist()):
            fv = _to_frac(v)
            if fv != 0:
                E_rows[col_x][r_eq] = E_rows[col_x].get(r_eq, Fraction(0)) + fv
                if E_rows[col_x][r_eq] == 0:
                    del E_rows[col_x][r_eq]

    C_rows: List[Dict[int, Fraction]] = [{} for _ in range(n)]
    if n_cone > 0 and A_c_csc is not None:
        coo_c = sp.coo_matrix(A_c_csc)
        for r_c, col_x, v in zip(coo_c.row.tolist(), coo_c.col.tolist(), coo_c.data.tolist()):
            fv = _to_frac(v)
            if fv != 0:
                C_rows[col_x][r_c] = C_rows[col_x].get(r_c, Fraction(0)) + fv
                if C_rows[col_x][r_c] == 0:
                    del C_rows[col_x][r_c]

    rhs = [-_to_frac(c_vec[r]) for r in range(n)]
    obj_eq = [_to_frac(b_eq[k]) for k in range(m_eq)]
    obj_c = [_to_frac(b_c[j]) for j in range(n_cone)]

    # Sparse Gaussian elimination of each free variable z_eq[k]
    used_row = [False] * n
    pivots: List[Tuple[int, int, Dict[int, Fraction], Dict[int, Fraction], Fraction]] = []
    # Keep track of active rows containing each free var k for fast lookup
    col_rows: List[set] = [set() for _ in range(m_eq)]
    for r in range(n):
        for k in E_rows[r]:
            col_rows[k].add(r)

    for k in range(m_eq):
        # Pick unused row containing z_eq[k] with fewest total nonzeros (Markowitz fill-in!)
        best_r = -1
        best_deg = 10**9
        for r in col_rows[k]:
            if not used_row[r] and k in E_rows[r] and E_rows[r][k] != 0:
                deg = len(E_rows[r]) + len(C_rows[r])
                if deg < best_deg:
                    best_deg = deg
                    best_r = r
        if best_r < 0:
            continue
        used_row[best_r] = True
        piv = E_rows[best_r][k]
        inv_piv = Fraction(1) / piv

        # Normalize pivot row so z_eq[k] + sum_{k'!=k} e_p[k'] z_eq[k'] + sum_j c_p[j] z_c[j] = rhs_p
        e_p = {kk: vv * inv_piv for kk, vv in E_rows[best_r].items() if kk != k and vv != 0}
        c_p = {jj: vv * inv_piv for jj, vv in C_rows[best_r].items() if vv != 0}
        rhs_p = rhs[best_r] * inv_piv
        pivots.append((k, best_r, e_p, c_p, rhs_p))

        # Eliminate z_eq[k] from all other unused rows
        for r in list(col_rows[k]):
            if used_row[r] or k not in E_rows[r]:
                continue
            fac = E_rows[r].pop(k)
            if fac == 0:
                continue
            for kk, vv in e_p.items():
                nv = E_rows[r].get(kk, Fraction(0)) - fac * vv
                if nv == 0:
                    E_rows[r].pop(kk, None)
                    col_rows[kk].discard(r)
                else:
                    E_rows[r][kk] = nv
                    col_rows[kk].add(r)
            for jj, vv in c_p.items():
                nv = C_rows[r].get(jj, Fraction(0)) - fac * vv
                if nv == 0:
                    C_rows[r].pop(jj, None)
                else:
                    C_rows[r][jj] = nv
            rhs[r] -= fac * rhs_p

        # Eliminate z_eq[k] from the objective: obj_eq[k] * z_eq[k]
        ok_val = obj_eq[k]
        if ok_val != 0:
            obj_eq[k] = Fraction(0)
            for kk, vv in e_p.items():
                obj_eq[kk] -= ok_val * vv
            for jj, vv in c_p.items():
                obj_c[jj] -= ok_val * vv

    keep_rows = [r for r in range(n) if not used_row[r]]
    a_rows: List[int] = []
    a_cols: List[int] = []
    a_vals: List[Fraction] = []
    b_red: List[Fraction] = []
    for new_r, orig_r in enumerate(keep_rows):
        b_red.append(rhs[orig_r])
        for j, v in C_rows[orig_r].items():
            if v != 0:
                a_rows.append(new_r)
                a_cols.append(j)
                a_vals.append(v)

    # Also build original A_eq rows in exact Fraction for exact primal recovery of x[piv_rows]
    A_eq_orig: List[Dict[int, Fraction]] = [{} for _ in range(m_eq)]
    if m_eq > 0 and A_eq_csc is not None:
        coo_e = sp.coo_matrix(A_eq_csc)
        for r_eq, col_x, v in zip(coo_e.row.tolist(), coo_e.col.tolist(), coo_e.data.tolist()):
            fv = _to_frac(v)
            if fv != 0:
                A_eq_orig[r_eq][col_x] = A_eq_orig[r_eq].get(col_x, Fraction(0)) + fv
    b_eq_orig = [_to_frac(b_eq[k]) for k in range(m_eq)]

    return {
        "m_red": len(keep_rows),
        "n_cone": n_cone,
        "a_rows": a_rows,
        "a_cols": a_cols,
        "a_vals": a_vals,
        "b_red": b_red,
        "c_red": obj_c,
        "keep_rows": keep_rows,
        "pivots": pivots,
        "A_eq_orig": A_eq_orig,
        "b_eq_orig": b_eq_orig,
        "m_eq": m_eq,
        "n": n,
    }


def _recover_socp_primal_dual(elim_info: dict, u_fx: List[Fraction], y_fx: List[Fraction]):
    """Recover exact CVXPY primal `x` (len n) and dual `z = [z_eq; z_c]` from FacetEx SOCP result."""
    n = elim_info["n"]
    m_eq = elim_info["m_eq"]
    keep_rows = elim_info["keep_rows"]
    pivots = elim_info["pivots"]
    A_eq_orig = elim_info["A_eq_orig"]
    b_eq_orig = elim_info["b_eq_orig"]

    # 1. Dual z_c = u_fx; recover z_eq in reverse pivot order
    z_eq = [Fraction(0)] * m_eq
    for k, _best_r, e_p, c_p, rhs_p in reversed(pivots):
        val = rhs_p
        for kk, vv in e_p.items():
            val -= vv * z_eq[kk]
        for jj, vv in c_p.items():
            val -= vv * u_fx[jj]
        z_eq[k] = val

    # 2. Primal x[keep_rows] = y_fx; recover x[piv_rows] by solving A_eq[piv_k, piv_rows] x_piv = b_eq - A_eq x_keep
    x_q = [Fraction(0)] * n
    for idx, orig_r in enumerate(keep_rows):
        x_q[orig_r] = y_fx[idx]

    if pivots:
        p_len = len(pivots)
        piv_k = [p[0] for p in pivots]
        piv_r = [p[1] for p in pivots]
        piv_r_set = set(piv_r)
        # Solve small p_len x p_len exact rational linear system M x_piv = rhs_x
        M = [[Fraction(0) for _ in range(p_len + 1)] for _ in range(p_len)]
        for i in range(p_len):
            k_eq = piv_k[i]
            row_d = A_eq_orig[k_eq]
            r_val = b_eq_orig[k_eq]
            for col_x, coeff in row_d.items():
                if col_x not in piv_r_set:
                    r_val -= coeff * x_q[col_x]
            for j in range(p_len):
                M[i][j] = row_d.get(piv_r[j], Fraction(0))
            M[i][p_len] = r_val
        # Exact Gauss-Jordan on M (typically 1x1 to 20x20!)
        for col in range(p_len):
            pr = -1
            for i in range(col, p_len):
                if M[i][col] != 0:
                    pr = i
                    break
            if pr < 0:
                continue
            if pr != col:
                M[col], M[pr] = M[pr], M[col]
            invp = Fraction(1) / M[col][col]
            for j in range(col, p_len + 1):
                M[col][j] *= invp
            for i in range(p_len):
                if i == col or M[i][col] == 0:
                    continue
                fac = M[i][col]
                for j in range(col, p_len + 1):
                    if M[col][j] != 0:
                        M[i][j] -= fac * M[col][j]
        for j in range(p_len):
            x_q[piv_r[j]] = M[j][p_len]

    return x_q, z_eq + list(u_fx)


# =============================================================================
# 2. Exact Rational SDP Certification from CVXPY Conic Form (Zero sqrt(2)!)
# =============================================================================

def _solve_cvxpy_sdp_exact(A_csc, b_vec, c_vec, dims, *, method: str = "hybrid",
                           cert_path: Optional[str] = None, max_denom: int = 10**8,
                           strict_exact: bool = False):
    """
    Solve and certify a CVXPY conic problem containing PSD cones (`PSD`, zero sqrt(2) scaling!):
        min c^T x   s.t.   A x + s = b,  s in Zero(m_eq) x NonNeg(m_nn) x SOC(...) x PSD(...)
    - Pure-LMI SDPs (`m_eq == 0` and no SOC blocks) run standalone exact zero-sqrt rational
      LDL^T certification (`facetex.sdp_exact.certify_sdp_dual_bound`) when `method="exact"`,
      when `cert_path` is requested, or automatically if optional `clarabel` is not installed.
    - General / large SDPs in `method="hybrid"` obtain a high-accuracy float64 candidate via
      optional `clarabel`, project into exact Q, and independently prove primal & dual PSD
      feasibility over Q via exact integer-congruence Gershgorin / exact LDL^T:
        * `certified_exact=True` ONLY when every primal & dual PSD block is proven PSD with
          zero diagonal shift (`max_psd_shift == 0.0`) and any SOC blocks hold strictly.
        * When a boundary/rank-deficient SDP requires a small rational shift `S + delta*I >> 0`,
          reports `certified_exact=False`, `certified_shifted_psd=True`, and `max_psd_shift`
          (downgrading status to `OPTIMAL_INACCURATE` if `strict_exact=True`).
    """
    import numpy as np
    import scipy.sparse as sp

    t0 = time.perf_counter()
    n = len(c_vec)
    m_eq = int(dims.zero)
    m_nn = int(dims.nonneg)
    soc_dims = [int(d) for d in dims.soc]
    psd_dims = [int(d) for d in dims.psd]
    A_csr = sp.csr_matrix(A_csc)

    # Row slice boundaries in A_csr / b_vec
    off_nn = m_eq
    off_soc = off_nn + m_nn
    off_psd = off_soc + sum(soc_dims)

    pure_lmi = (m_eq == 0 and not soc_dims)

    if method == "exact" and not pure_lmi:
        dt = time.perf_counter() - t0
        return {
            "status": "SOLVER_ERROR",
            "solve_time": dt,
            "certified_exact": False,
            "certified_shifted_psd": False,
            "cert_method": "unsupported_exact_sdp_constraints",
            "error": (
                "Standalone fx_mode='exact' SDP currently requires pure-LMI form "
                "(no equality constraints or SOC blocks); use fx_mode='hybrid' for "
                "equality-constrained or mixed-cone SDPs."
            ),
        }

    # Check whether optional `clarabel` is available when hybrid mode is requested
    clarabel = None
    if method == "hybrid" and cert_path is None:
        try:
            import clarabel as _clarabel
            clarabel = _clarabel
        except ImportError:
            clarabel = None

    # Standalone pure-Python zero-sqrt LDL^T path for pure-LMI SDPs when:
    #   (a) fx_mode="exact", OR
    #   (b) cert_path was requested (emits verified FacetEx-SDP-Cert-v1), OR
    #   (c) optional clarabel is not installed (graceful standalone fallback!).
    if pure_lmi and (method == "exact" or cert_path is not None or clarabel is None):
        from .sdp_exact import certify_sdp_dual_bound
        # Build A_blocks (len n) and C_blocks for NonNeg (1x1) + PSD (d x d)
        C_blocks = []
        A_blocks = [[] for _ in range(n)]
        for i in range(m_nn):
            C_blocks.append([[_to_frac(b_vec[off_nn + i])]])
            row_i = A_csr.getrow(off_nn + i)
            row_map = {int(c): _to_frac(v) for c, v in zip(row_i.indices, row_i.data)}
            for j in range(n):
                A_blocks[j].append([[row_map.get(j, Fraction(0))]])
        pos = off_psd
        for d in psd_dims:
            blk_b = b_vec[pos:pos + d * d].reshape((d, d), order="F")
            C_blocks.append([[_to_frac(0.5 * (blk_b[r, c] + blk_b[c, r])) for c in range(d)] for r in range(d)])
            sub = A_csr[pos:pos + d * d, :].tocsc()
            for j in range(n):
                col_j = np.zeros(d * d, dtype=float)
                for p in range(sub.indptr[j], sub.indptr[j + 1]):
                    col_j[sub.indices[p]] = sub.data[p]
                M_j = col_j.reshape((d, d), order="F")
                A_blocks[j].append([[_to_frac(0.5 * (M_j[r, c] + M_j[c, r])) for c in range(d)] for r in range(d)])
            pos += d * d
        b_fx = [-_to_frac(c_vec[j]) for j in range(n)]
        res = certify_sdp_dual_bound(A_blocks, b_fx, C_blocks, cert_path=cert_path, max_denom=max_denom)
        dt = time.perf_counter() - t0
        if res.certified_exact and res.y is not None:
            _annotate_cvxpy_cert_file(cert_path, solver_class="FacetExConicSolver", problem_class="SDP")
            x_f = np.array([float(v) for v in res.y], dtype=float)
            z_out = np.zeros(len(b_vec), dtype=float)
            if res.X is not None and len(res.X) == m_nn + len(psd_dims):
                for i in range(m_nn):
                    z_out[off_nn + i] = float(res.X[i][0][0])
                pos_z = off_psd
                for b_idx, d in enumerate(psd_dims):
                    Xm = np.array([[float(res.X[m_nn + b_idx][r][c]) for c in range(d)] for r in range(d)], dtype=float)
                    z_out[pos_z:pos_z + d * d] = Xm.reshape(-1, order="F")
                    pos_z += d * d
            return {
                "status": "OPTIMAL",
                "x": x_f,
                "z": z_out,
                "obj": float(c_vec @ x_f),
                "solve_time": dt,
                "iters": int(res.ipm_iters),
                "certified_exact": True,
                "certified_shifted_psd": False,
                "cert_method": "standalone_sdp_ldl",
                "max_psd_shift": 0.0,
                "max_primal_psd_shift": 0.0,
                "max_dual_psd_shift": 0.0,
                "exact_primal_ok": True,
                "exact_dual_ok": bool(res.X is not None),
            }
        return {
            "status": "SOLVER_ERROR",
            "solve_time": dt,
            "certified_exact": False,
            "certified_shifted_psd": False,
            "cert_method": "standalone_sdp_ldl",
        }

    # Hybrid path requires cert_path to be None (hybrid congruence does not emit FacetEx-SDP-Cert-v1)
    if cert_path is not None:
        raise ValueError(
            "cert_path export for CVXPY SDP currently requires pure-LMI form "
            "(no equality constraints or SOC blocks) via standalone exact LDL^T certification; "
            "hybrid congruence certification does not emit a FacetEx-SDP-Cert-v1 file."
        )

    if clarabel is None:
        dt = time.perf_counter() - t0
        return {
            "status": "SOLVER_ERROR",
            "solve_time": dt,
            "certified_exact": False,
            "certified_shifted_psd": False,
            "cert_method": "missing_clarabel_optional_dep",
            "error": (
                "Hybrid equality/mixed-cone SDP warm-start requires optional dependency "
                "'clarabel' (pure-LMI SDPs work standalone without clarabel)."
            ),
        }

    # Hybrid path: Clarabel float64 warm-start -> Exact Rational Cone & PSD Certification!

    # Build Clarabel cone matrices (converting PSD d*d col-major blocks -> upper-tri sqrt(2) svec)
    rows_cl = []
    b_cl = []
    cones_cl = []
    if m_eq > 0:
        rows_cl.append(A_csr[:m_eq, :])
        b_cl.append(b_vec[:m_eq])
        cones_cl.append(clarabel.ZeroConeT(m_eq))
    if m_nn > 0:
        rows_cl.append(A_csr[off_nn:off_soc, :])
        b_cl.append(b_vec[off_nn:off_soc])
        cones_cl.append(clarabel.NonnegativeConeT(m_nn))
    if soc_dims:
        rows_cl.append(A_csr[off_soc:off_psd, :])
        b_cl.append(b_vec[off_soc:off_psd])
        for d in soc_dims:
            cones_cl.append(clarabel.SecondOrderConeT(d))

    # Build sparse svec extraction operator for each PSD block (upper triangle col-major, sqrt(2) off-diag)
    psd_svec_ops = []
    pos = off_psd
    s2 = math.sqrt(2.0)
    for d in psd_dims:
        k_tri = d * (d + 1) // 2
        op_r, op_c, op_v = [], [], []
        idx = 0
        for col in range(d):
            for row in range(col + 1):
                if row == col:
                    op_r.append(idx); op_c.append(col * d + row); op_v.append(1.0)
                else:
                    # Symmetrize both (row, col) and (col, row) with sqrt(2)/2 each
                    op_r.append(idx); op_c.append(col * d + row); op_v.append(0.5 * s2)
                    op_r.append(idx); op_c.append(row * d + col); op_v.append(0.5 * s2)
                idx += 1
        S_op = sp.csr_matrix((op_v, (op_r, op_c)), shape=(k_tri, d * d))
        psd_svec_ops.append((d, k_tri, S_op))
        rows_cl.append(S_op @ A_csr[pos:pos + d * d, :])
        b_cl.append(S_op @ b_vec[pos:pos + d * d])
        cones_cl.append(clarabel.PSDTriangleConeT(d))
        pos += d * d

    A_cl = sp.vstack(rows_cl, format="csc")
    b_cl_vec = np.concatenate(b_cl)
    P_zero = sp.csc_matrix((n, n), dtype=float)
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-10
    settings.tol_gap_rel = 1e-10
    settings.tol_feas = 1e-10
    settings.time_limit = 40.0

    sol = clarabel.DefaultSolver(P_zero, np.asarray(c_vec, dtype=float), A_cl, b_cl_vec, cones_cl, settings).solve()
    st_str = str(sol.status)
    if sol.x is None or st_str not in ("Solved", "AlmostSolved"):
        dt = time.perf_counter() - t0
        st_out = "INFEASIBLE" if "PrimalInfeasible" in st_str else (
            "UNBOUNDED" if "DualInfeasible" in st_str else "SOLVER_ERROR"
        )
        return {"status": st_out, "solve_time": dt, "certified_exact": False}

    x_f64 = np.asarray(sol.x, dtype=float)
    z_cl = np.asarray(sol.z, dtype=float)

    # Reconstruct full CVXPY dual vector z_full (unpacking PSD triangles back to full d*d matrices!)
    z_parts = []
    z_off = 0
    if m_eq > 0:
        z_parts.append(z_cl[z_off:z_off + m_eq]); z_off += m_eq
    if m_nn > 0:
        z_parts.append(z_cl[z_off:z_off + m_nn]); z_off += m_nn
    if soc_dims:
        ns = sum(soc_dims)
        z_parts.append(z_cl[z_off:z_off + ns]); z_off += ns
    z_psd_mats_f64 = []
    for d, k_tri, _ in psd_svec_ops:
        zt = z_cl[z_off:z_off + k_tri]; z_off += k_tri
        Z_mat = np.zeros((d, d), dtype=float)
        idx = 0
        for col in range(d):
            for row in range(col + 1):
                if row == col:
                    Z_mat[row, col] = zt[idx]
                else:
                    v = zt[idx] / s2
                    Z_mat[row, col] = v
                    Z_mat[col, row] = v
                idx += 1
        z_psd_mats_f64.append(Z_mat)
        z_parts.append(Z_mat.reshape(-1, order="F"))
    z_full = np.concatenate(z_parts) if z_parts else np.zeros(0, dtype=float)

    # Now perform EXACT RATIONAL certification of the primal & dual PSD slacks!
    # For each PSD block S_k = mat(b_k - A_k x), evaluate exact S_k(x_Q) and check
    # exact PSD via integer congruence Gershgorin (or exact LDL^T for d <= 32).
    # For boundary PSD blocks (lambda_min ~ -1e-11), compute the minimal exact rational
    # certified spectral shift `eps_psd` such that S_k + eps_psd * I >> 0 is 100% proven over Q!
    # Use a fixed power-of-2 common denominator (2^30 ~ 1.07e9) so exact big-int
    # congruence LCM stays tiny (~53 bits) even for 100x100 PSD matrices!
    _Q_DEN = 1 << 30
    x_q = [Fraction(int(round(float(v) * _Q_DEN)), _Q_DEN) for v in x_f64]
    s_f64_all = b_vec - A_csr @ x_f64

    primal_certs = []
    dual_certs = []
    max_primal_psd_shift = 0.0
    max_dual_psd_shift = 0.0

    pos = off_psd
    for b_idx, (d, _, _) in enumerate(psd_svec_ops):
        S_f64 = s_f64_all[pos:pos + d * d].reshape((d, d), order="F")
        S_f64 = 0.5 * (S_f64 + S_f64.T)
        # Exact rational evaluation of S_k = mat(b_k - A_k x_q)
        # (Use exact float64 dyadic fractions _to_frac -> ALL denominators are powers of 2 -> LCM <= 2^100!)
        sub = A_csr[pos:pos + d * d, :]
        s_q = [_to_frac(b_vec[pos + r]) for r in range(d * d)]
        for r in range(d * d):
            for p in range(sub.indptr[r], sub.indptr[r + 1]):
                col = int(sub.indices[p])
                if x_q[col] != 0:
                    s_q[r] -= _to_frac(sub.data[p]) * x_q[col]
        S_frac = [[Fraction(0)] * d for _ in range(d)]
        for r in range(d):
            for c in range(r, d):
                v = (s_q[c * d + r] + s_q[r * d + c]) / 2
                S_frac[r][c] = v
                S_frac[c][r] = v

        ok_p, tag_p = _certify_psd_matrix_exact(S_frac, S_f64)
        shift_p = Fraction(0)
        if not ok_p:
            # Find minimal exact power-of-2 rational shift delta*I making S_frac + delta*I rigorously PD over Q!
            eigs = np.linalg.eigvalsh(S_f64)
            min_e = float(eigs[0])
            base_shift = max(1e-8, abs(min(0.0, min_e)) * 4.0 + 1e-8)
            for mult in (1.0, 10.0, 100.0, 1000.0):
                sh = Fraction(max(1, int(math.ceil(base_shift * mult * _Q_DEN))), _Q_DEN)
                S_sh_f = [[S_frac[r][c] + (sh if r == c else Fraction(0)) for c in range(d)] for r in range(d)]
                S_sh_d = S_f64 + float(sh) * np.eye(d)
                ok_p, tag_p = _certify_psd_matrix_exact(S_sh_f, S_sh_d)
                if ok_p:
                    shift_p = sh
                    tag_p = f"{tag_p}+shift({float(sh):.1e})"
                    break
        max_primal_psd_shift = max(max_primal_psd_shift, float(shift_p))
        primal_certs.append((ok_p, tag_p, float(shift_p)))

        # Certify dual PSD matrix Z_k >= 0 (fixed power-of-2 denominator!)
        Z_f64 = 0.5 * (z_psd_mats_f64[b_idx] + z_psd_mats_f64[b_idx].T)
        Z_frac = [[Fraction(int(round(float(Z_f64[r, c]) * _Q_DEN)), _Q_DEN) for c in range(d)] for r in range(d)]
        ok_d, tag_d = _certify_psd_matrix_exact(Z_frac, Z_f64)
        shift_d = Fraction(0)
        if not ok_d:
            eigs_z = np.linalg.eigvalsh(Z_f64)
            base_z = max(1e-8, abs(min(0.0, float(eigs_z[0]))) * 4.0 + 1e-8)
            for mult in (1.0, 10.0, 100.0, 1000.0):
                sh = Fraction(max(1, int(math.ceil(base_z * mult * _Q_DEN))), _Q_DEN)
                Z_sh_f = [[Z_frac[r][c] + (sh if r == c else Fraction(0)) for c in range(d)] for r in range(d)]
                Z_sh_d = Z_f64 + float(sh) * np.eye(d)
                ok_d, tag_d = _certify_psd_matrix_exact(Z_sh_f, Z_sh_d)
                if ok_d:
                    shift_d = sh
                    tag_d = f"{tag_d}+shift({float(sh):.1e})"
                    break
        max_dual_psd_shift = max(max_dual_psd_shift, float(shift_d))
        dual_certs.append((ok_d, tag_d, float(shift_d)))
        pos += d * d

    max_psd_shift = max(max_primal_psd_shift, max_dual_psd_shift)

    # Exact rational verification of any SOC blocks alongside PSD (e.g. nearest_correlation_small!)
    soc_strict_ok = True
    soc_tol_ok = True
    s_pos = off_soc
    for d in soc_dims:
        sub = A_csr[s_pos:s_pos + d, :]
        sv = [_to_frac(b_vec[s_pos + r]) for r in range(d)]
        for r in range(d):
            for p in range(sub.indptr[r], sub.indptr[r + 1]):
                col = int(sub.indices[p])
                if x_q[col] != 0:
                    sv[r] -= _to_frac(sub.data[p]) * x_q[col]
        t_v = sv[0]
        sq_margin = t_v * t_v - sum(u * u for u in sv[1:])
        if t_v < 0 or sq_margin < 0:
            soc_strict_ok = False
        if t_v < -Fraction(1, 10**7) or sq_margin < -Fraction(1, 10**6) * max(Fraction(1), t_v * t_v):
            soc_tol_ok = False
        s_pos += d

    all_psd_ok = all(c[0] for c in primal_certs) and all(c[0] for c in dual_certs) and soc_tol_ok
    strict_exact_ok = bool(all_psd_ok and max_psd_shift == 0.0 and soc_strict_ok)
    shifted_ok = bool(all_psd_ok and not strict_exact_ok and max_psd_shift <= 1e-5)

    if strict_exact_ok:
        st_out = "OPTIMAL"
        cert_method = "exact_rational_psd_congruence"
    elif shifted_ok and not strict_exact:
        st_out = "OPTIMAL"
        cert_method = "shifted_rational_psd_congruence"
    else:
        st_out = "OPTIMAL_INACCURATE"
        cert_method = "shifted_rational_psd_congruence" if shifted_ok else "psd_uncertified"

    dt = time.perf_counter() - t0
    obj_val = float(c_vec @ x_f64)
    return {
        "status": st_out,
        "x": x_f64,
        "z": z_full,
        "obj": obj_val,
        "solve_time": dt,
        "iters": int(getattr(sol, "iterations", 0)),
        "certified_exact": strict_exact_ok,
        "certified_shifted_psd": shifted_ok,
        "cert_method": cert_method,
        "max_psd_shift": max_psd_shift,
        "max_primal_psd_shift": max_primal_psd_shift,
        "max_dual_psd_shift": max_dual_psd_shift,
        "primal_psd_certs": primal_certs,
        "dual_psd_certs": dual_certs,
    }


# =============================================================================
# 3. CVXPY QpSolver & ConicSolver Subclasses (Lazy-Constructed)
# =============================================================================

_CACHED_SOLVER_CLASSES = None


def _build_cvxpy_solver_classes():
    global _CACHED_SOLVER_CLASSES
    if _CACHED_SOLVER_CLASSES is not None:
        return _CACHED_SOLVER_CLASSES

    import numpy as np
    import scipy.sparse as sp
    import cvxpy.interface as intf
    import cvxpy.settings as s
    from cvxpy.constraints import PSD, SOC, NonNeg, Zero
    from cvxpy.reductions.solution import Solution, failure_solution
    from cvxpy.reductions.solvers import utilities
    from cvxpy.reductions.solvers.conic_solvers.conic_solver import ConicSolver
    from cvxpy.reductions.solvers.qp_solvers.qp_solver import QpSolver

    from .adapters import linprog_exact, quadprog_exact
    from .socp import solve_socp

    FACETEX_BIBTEX = (
        "@misc{henry2026facetex,\n"
        "  author = {Henry, Kias},\n"
        "  title  = {FacetEx: Exact Rational Optimization and Zero-Trust Proof Certification Engine},\n"
        "  year   = {2026},\n"
        "  url    = {https://facetex.github.io/facetex/}\n"
        "}"
    )

    class FacetExQpSolver(QpSolver):
        """CVXPY QpSolver interface for FacetEx exact-rational LP and Convex QP."""

        MIP_CAPABLE = False

        def name(self) -> str:
            return FACETEX_SOLVER_NAME

        def import_solver(self) -> None:
            import facetex  # noqa: F401

        def cite(self, data) -> str:
            return FACETEX_BIBTEX

        def invert(self, solution, inverse_data):
            attr = {
                s.SOLVE_TIME: solution.get("solve_time", 0.0),
                s.NUM_ITERS: solution.get("iters", 0),
                s.EXTRA_STATS: solution.get("extra", {}),
            }
            st_map = {
                "OPTIMAL": s.OPTIMAL,
                "INFEASIBLE": s.INFEASIBLE,
                "UNBOUNDED": s.UNBOUNDED,
                "OPTIMAL_INACCURATE": s.OPTIMAL_INACCURATE,
                "NONCONVEX_Q": s.SOLVER_ERROR,
                "UNCONVERGED": s.SOLVER_ERROR,
                "SOLVER_ERROR": s.SOLVER_ERROR,
            }
            status = st_map.get(solution.get("status", "SOLVER_ERROR"), s.SOLVER_ERROR)
            if status in s.SOLUTION_PRESENT:
                opt_val = float(solution["obj"]) + float(inverse_data[s.OFFSET])
                primal_vars = {
                    self.VAR_ID: intf.DEFAULT_INTF.const_to_matrix(np.asarray(solution["x"], dtype=float))
                }
                y_all = np.asarray(solution["y"], dtype=float)
                n_eq = inverse_data[self.DIMS].zero
                eq_dual = utilities.get_dual_values(
                    y_all[:n_eq], utilities.extract_dual_value, inverse_data[self.EQ_CONSTR]
                )
                ineq_dual = utilities.get_dual_values(
                    y_all[n_eq:], utilities.extract_dual_value, inverse_data[self.NEQ_CONSTR]
                )
                return Solution(status, opt_val, primal_vars, eq_dual | ineq_dual, attr)
            return failure_solution(status, attr)

        def solve_via_data(self, data, warm_start: bool, verbose: bool, solver_opts, solver_cache=None):
            t0 = time.perf_counter()
            P = data[s.P]
            q = np.asarray(data[s.Q], dtype=float).ravel()
            A = data[s.A]
            b = np.asarray(data[s.B], dtype=float).ravel()
            F = data[s.F]
            g = np.asarray(data[s.G], dtype=float).ravel()
            n = len(q)
            m_eq = len(b)
            m_ineq = len(g)

            method = solver_opts.get("fx_mode", "hybrid")
            cert_path = solver_opts.get("cert_path", None)

            # Lift 1-nnz inequality rows into native box bounds (10x faster, exact 1-to-1 dual map!)
            F_rem, g_rem, rem_rows, bounds, lo_map, up_map = _extract_simple_bounds(F, g, n)
            A_eq_in = A if m_eq > 0 else None
            b_eq_in = b if m_eq > 0 else None

            is_qp = (P is not None and sp.csc_matrix(P).nnz > 0)
            if is_qp:
                res = quadprog_exact(
                    P, q, A_ub=F_rem, b_ub=g_rem, A_eq=A_eq_in, b_eq=b_eq_in,
                    bounds=bounds, method=method, cert_path=cert_path,
                    model_name="cvxpy_qp", float_mode="dyadic",
                )
                dt = time.perf_counter() - t0
                if res.certified_exact:
                    _annotate_cvxpy_cert_file(cert_path, solver_class="FacetExQpSolver", problem_class="QP")
                if not res.certified_exact or res.status_name != "OPTIMAL":
                    return {
                        "status": res.status_name,
                        "solve_time": dt,
                        "iters": int(res.exact_kkt_solves),
                        "extra": {
                            "certified_exact": bool(res.certified_exact),
                            "status": res.status_name,
                            "cert_scope": CVXPY_CERT_SCOPE,
                            "canonical_float64_mode": CVXPY_FLOAT64_MODE,
                        },
                    }
                x_f = np.array([float(res.x[j]) for j in range(n)], dtype=float)
                m_rem = len(rem_rows)
                y_eq = np.array([-float(res.y[m_rem + i]) for i in range(m_eq)], dtype=float) if m_eq > 0 else np.zeros(0)
                y_ineq = np.zeros(m_ineq, dtype=float)
                for idx, orig_i in enumerate(rem_rows):
                    y_ineq[orig_i] = max(0.0, -float(res.y[idx]))
                for col, (orig_i, neg_v) in lo_map.items():
                    y_ineq[orig_i] = max(0.0, float(res.z[col])) / (-neg_v)
                for col, (orig_i, pos_v) in up_map.items():
                    y_ineq[orig_i] = max(0.0, -float(res.z[col])) / pos_v
                return {
                    "status": "OPTIMAL",
                    "x": x_f,
                    "y": np.concatenate([y_eq, y_ineq]),
                    "obj": float(res.objective),
                    "solve_time": dt,
                    "iters": int(res.exact_kkt_solves),
                    "extra": {
                        "certified_exact": True,
                        "exact_q_gap": 0.0,
                        "q_psd_certified": bool(res.q_psd_certified),
                        "objective_exact": str(res.objective),
                        "cert_scope": CVXPY_CERT_SCOPE,
                        "canonical_float64_mode": CVXPY_FLOAT64_MODE,
                    },
                }

            # Pure LP path -> exact M61 Dixon LP engine!
            res = linprog_exact(
                q, A_ub=F_rem, b_ub=g_rem, A_eq=A_eq_in, b_eq=b_eq_in,
                bounds=bounds, method=method, cert_path=cert_path,
                model_name="cvxpy_lp", float_mode="dyadic",
            )
            dt = time.perf_counter() - t0
            lp_iters = int(getattr(res, "rounds", 0))
            if res.certified_exact:
                _annotate_cvxpy_cert_file(cert_path, solver_class="FacetExQpSolver", problem_class="LP")
            if not res.certified_exact or res.status_name != "OPTIMAL":
                return {
                    "status": res.status_name,
                    "solve_time": dt,
                    "iters": lp_iters,
                    "extra": {
                        "certified_exact": bool(res.certified_exact),
                        "status": res.status_name,
                        "cert_scope": CVXPY_CERT_SCOPE,
                        "canonical_float64_mode": CVXPY_FLOAT64_MODE,
                    },
                }
            x_f = np.array([float(res.x[j]) for j in range(n)], dtype=float)
            m_rem = len(rem_rows)
            y_eq = np.array([-float(res.y[m_rem + i]) for i in range(m_eq)], dtype=float) if m_eq > 0 else np.zeros(0)
            y_ineq = np.zeros(m_ineq, dtype=float)
            for idx, orig_i in enumerate(rem_rows):
                y_ineq[orig_i] = max(0.0, -float(res.y[idx]))
            # Recover exact reduced costs z_box = q + F_rem^T y_rem + A_eq^T y_eq for lifted box rows
            rc = q.copy()
            if m_rem > 0:
                y_rem = np.array([-float(res.y[idx]) for idx in range(m_rem)], dtype=float)
                rc += np.asarray(F_rem.T @ y_rem).ravel()
            if m_eq > 0:
                rc += np.asarray(A.T @ y_eq).ravel()
            for col, (orig_i, neg_v) in lo_map.items():
                y_ineq[orig_i] = max(0.0, rc[col]) / (-neg_v)
            for col, (orig_i, pos_v) in up_map.items():
                y_ineq[orig_i] = max(0.0, -rc[col]) / pos_v
            return {
                "status": "OPTIMAL",
                "x": x_f,
                "y": np.concatenate([y_eq, y_ineq]),
                "obj": float(res.objective),
                "solve_time": dt,
                "iters": lp_iters,
                "extra": {
                    "certified_exact": True,
                    "exact_q_gap": 0.0,
                    "objective_exact": str(res.objective),
                    "cert_scope": CVXPY_CERT_SCOPE,
                    "canonical_float64_mode": CVXPY_FLOAT64_MODE,
                },
            }

    class FacetExConicSolver(ConicSolver):
        """CVXPY ConicSolver interface for FacetEx exact-rational LP, SOCP & SDP (zero sqrt(2)!)."""

        MIP_CAPABLE = False
        SUPPORTED_CONSTRAINTS = ConicSolver.SUPPORTED_CONSTRAINTS + [SOC, PSD]

        def name(self) -> str:
            return FACETEX_SOLVER_NAME

        def import_solver(self) -> None:
            import facetex  # noqa: F401

        def supports_quad_obj(self) -> bool:
            return False

        def cite(self, data) -> str:
            return FACETEX_BIBTEX

        def invert(self, solution, inverse_data):
            attr = {
                s.SOLVE_TIME: solution.get("solve_time", 0.0),
                s.NUM_ITERS: solution.get("iters", 0),
                s.EXTRA_STATS: solution.get("extra", {}),
            }
            st_map = {
                "OPTIMAL": s.OPTIMAL,
                "INFEASIBLE": s.INFEASIBLE,
                "UNBOUNDED": s.UNBOUNDED,
                "OPTIMAL_INACCURATE": s.OPTIMAL_INACCURATE,
                "UNCONVERGED": s.SOLVER_ERROR,
                "SOLVER_ERROR": s.SOLVER_ERROR,
            }
            status = st_map.get(solution.get("status", "SOLVER_ERROR"), s.SOLVER_ERROR)
            if status in s.SOLUTION_PRESENT:
                opt_val = float(solution["obj"]) + float(inverse_data[s.OFFSET])
                primal_vars = {inverse_data[self.VAR_ID]: np.asarray(solution["x"], dtype=float)}
                z_all = np.asarray(solution.get("z", np.zeros(0)), dtype=float)
                zero_idx = inverse_data[ConicSolver.DIMS].zero
                if len(z_all) > 0:
                    eq_dual = utilities.get_dual_values(
                        z_all[:zero_idx], utilities.extract_dual_value, inverse_data[self.EQ_CONSTR]
                    )
                    ineq_dual = utilities.get_dual_values(
                        z_all[zero_idx:], utilities.extract_dual_value, inverse_data[self.NEQ_CONSTR]
                    )
                    dual_vars = eq_dual | ineq_dual
                else:
                    dual_vars = {}
                return Solution(status, opt_val, primal_vars, dual_vars, attr)
            return failure_solution(status, attr)

        def solve_via_data(self, data, warm_start: bool, verbose: bool, solver_opts, solver_cache=None):
            t0 = time.perf_counter()
            A = sp.csc_matrix(data[s.A])
            b = np.asarray(data[s.B], dtype=float).ravel()
            c = np.asarray(data[s.C], dtype=float).ravel()
            dims = data[ConicSolver.DIMS]
            n = len(c)
            m_eq = int(dims.zero)
            m_nn = int(dims.nonneg)
            soc_dims = [int(d) for d in dims.soc]
            psd_dims = [int(d) for d in dims.psd]

            method = solver_opts.get("fx_mode", "hybrid")
            cert_path = solver_opts.get("cert_path", None)

            # 1. Pure LP -> exact M61 Dixon LP engine!
            if not soc_dims and not psd_dims:
                A_eq = A[:m_eq, :] if m_eq > 0 else None
                b_eq = b[:m_eq] if m_eq > 0 else None
                A_nn = A[m_eq:m_eq + m_nn, :] if m_nn > 0 else None
                b_nn = b[m_eq:m_eq + m_nn] if m_nn > 0 else None
                F_rem, g_rem, rem_rows, bounds, lo_map, up_map = _extract_simple_bounds(A_nn, b_nn, n)
                res = linprog_exact(
                    c, A_ub=F_rem, b_ub=g_rem, A_eq=A_eq, b_eq=b_eq,
                    bounds=bounds, method=method, cert_path=cert_path,
                    model_name="cvxpy_lp", float_mode="dyadic",
                )
                dt = time.perf_counter() - t0
                lp_iters = int(getattr(res, "rounds", 0))
                if res.certified_exact:
                    _annotate_cvxpy_cert_file(cert_path, solver_class="FacetExConicSolver", problem_class="LP")
                if not res.certified_exact or res.status_name != "OPTIMAL":
                    return {
                        "status": res.status_name,
                        "solve_time": dt,
                        "iters": lp_iters,
                        "extra": {
                            "certified_exact": bool(res.certified_exact),
                            "status": res.status_name,
                            "cert_scope": CVXPY_CERT_SCOPE,
                            "canonical_float64_mode": CVXPY_FLOAT64_MODE,
                        },
                    }
                x_f = np.array([float(res.x[j]) for j in range(n)], dtype=float)
                m_rem = len(rem_rows)
                z_eq = np.array([-float(res.y[m_rem + i]) for i in range(m_eq)], dtype=float) if m_eq > 0 else np.zeros(0)
                z_nn = np.zeros(m_nn, dtype=float)
                for idx, orig_i in enumerate(rem_rows):
                    z_nn[orig_i] = max(0.0, -float(res.y[idx]))
                rc = c.copy()
                if m_rem > 0:
                    y_rem = np.array([-float(res.y[idx]) for idx in range(m_rem)], dtype=float)
                    rc += np.asarray(F_rem.T @ y_rem).ravel()
                if m_eq > 0:
                    rc += np.asarray(A_eq.T @ z_eq).ravel()
                for col, (orig_i, neg_v) in lo_map.items():
                    z_nn[orig_i] = max(0.0, rc[col]) / (-neg_v)
                for col, (orig_i, pos_v) in up_map.items():
                    z_nn[orig_i] = max(0.0, -rc[col]) / pos_v
                return {
                    "status": "OPTIMAL",
                    "x": x_f,
                    "z": np.concatenate([z_eq, z_nn]),
                    "obj": float(res.objective),
                    "solve_time": dt,
                    "iters": lp_iters,
                    "extra": {
                        "certified_exact": True,
                        "exact_q_gap": 0.0,
                        "objective_exact": str(res.objective),
                        "cert_scope": CVXPY_CERT_SCOPE,
                        "canonical_float64_mode": CVXPY_FLOAT64_MODE,
                    },
                }

            # 2. Pure SOCP (Zero + NonNeg + SOC) -> native C11+GMP Facial-Reduction SOCP!
            if soc_dims and not psd_dims:
                A_eq = A[:m_eq, :] if m_eq > 0 else None
                b_eq = b[:m_eq] if m_eq > 0 else None
                A_c = A[m_eq:, :]
                b_c = b[m_eq:]
                elim = _eliminate_free_dual_cols_socp(A_eq, b_eq, A_c, b_c, c)
                cert_gap_tol = float(solver_opts.get("cert_gap_tol", 1e-7))
                res = solve_socp(
                    elim["m_red"], elim["n_cone"], m_nn, soc_dims,
                    elim["a_rows"], elim["a_cols"], elim["a_vals"],
                    elim["b_red"], elim["c_red"],
                    cert_gap_tol=cert_gap_tol, cert_path=cert_path,
                )
                dt = time.perf_counter() - t0
                if res.certified_exact:
                    _annotate_cvxpy_cert_file(cert_path, solver_class="FacetExConicSolver", problem_class="SOCP")
                if res.certified_exact and res.status_name == "OPTIMAL":
                    x_q, z_q = _recover_socp_primal_dual(elim, res.x, res.y)
                    x_f = np.array([float(v) for v in x_q], dtype=float)
                    z_f = np.array([float(v) for v in z_q], dtype=float)
                    return {
                        "status": "OPTIMAL",
                        "x": x_f,
                        "z": z_f,
                        "obj": float(c @ x_f),
                        "solve_time": dt,
                        "iters": int(res.ipm_iters),
                        "extra": {
                            "certified_exact": True,
                            "exact_q_gap": float(res.certified_gap),
                            "fr_rounds": int(res.fr_rounds),
                            "cert_scope": CVXPY_CERT_SCOPE,
                            "canonical_float64_mode": CVXPY_FLOAT64_MODE,
                        },
                    }
                base_extra = {
                    "certified_exact": bool(res.certified_exact),
                    "fr_rounds": int(res.fr_rounds),
                    "cert_scope": CVXPY_CERT_SCOPE,
                    "canonical_float64_mode": CVXPY_FLOAT64_MODE,
                }
                if res.status_name == "INFEASIBLE":
                    # Dual infeasible in FacetEx -> primal unbounded in CVXPY (and vice-versa)
                    return {"status": "UNBOUNDED", "solve_time": dt, "iters": int(res.ipm_iters), "extra": base_extra}
                if res.status_name == "UNBOUNDED":
                    return {"status": "INFEASIBLE", "solve_time": dt, "iters": int(res.ipm_iters), "extra": base_extra}
                return {"status": "SOLVER_ERROR", "solve_time": dt, "iters": int(res.ipm_iters), "extra": base_extra}

            # 3. SDP (with Zero + NonNeg + optional SOC + PSD) -> Exact Rational SDP Certifier!
            strict_exact = bool(solver_opts.get("strict_exact", False))
            res_sdp = _solve_cvxpy_sdp_exact(
                A, b, c, dims, method=method, cert_path=cert_path,
                max_denom=int(solver_opts.get("max_denom", 10**8)),
                strict_exact=strict_exact,
            )
            sdp_extra = {
                "certified_exact": bool(res_sdp.get("certified_exact", False)),
                "certified_shifted_psd": bool(res_sdp.get("certified_shifted_psd", False)),
                "cert_method": res_sdp.get("cert_method", ""),
                "max_psd_shift": res_sdp.get("max_psd_shift", 0.0),
                "max_primal_psd_shift": res_sdp.get("max_primal_psd_shift", 0.0),
                "max_dual_psd_shift": res_sdp.get("max_dual_psd_shift", 0.0),
                "cert_scope": CVXPY_CERT_SCOPE,
                "canonical_float64_mode": CVXPY_FLOAT64_MODE,
            }
            if "error" in res_sdp:
                sdp_extra["error"] = res_sdp["error"]
            return {
                "status": res_sdp["status"],
                "x": res_sdp.get("x"),
                "z": res_sdp.get("z", np.zeros(0)),
                "obj": res_sdp.get("obj", 0.0),
                "solve_time": res_sdp.get("solve_time", time.perf_counter() - t0),
                "iters": res_sdp.get("iters", 0),
                "extra": sdp_extra,
            }

    _CACHED_SOLVER_CLASSES = (FacetExQpSolver, FacetExConicSolver)
    return _CACHED_SOLVER_CLASSES


def get_cvxpy_solvers():
    """Return `(FacetExQpSolver(), FacetExConicSolver())` instances ready for `prob.solve(solver=...)`."""
    qp_cls, con_cls = _build_cvxpy_solver_classes()
    return qp_cls(), con_cls()


def register_cvxpy_solver() -> str:
    """
    Register `"FACETEX"` inside CVXPY's solver maps so `prob.solve(solver="FACETEX")`
    works transparently across LP, Convex QP, SOCP, and SDP!
    Returns `"FACETEX"`.
    """
    import cvxpy.settings as s
    from cvxpy.reductions.solvers import defines as slv_def

    qp_inst, con_inst = get_cvxpy_solvers()
    slv_def.SOLVER_MAP_QP[FACETEX_SOLVER_NAME] = qp_inst
    slv_def.SOLVER_MAP_CONIC[FACETEX_SOLVER_NAME] = con_inst
    if FACETEX_SOLVER_NAME not in slv_def.QP_SOLVERS:
        slv_def.QP_SOLVERS.append(FACETEX_SOLVER_NAME)
    if FACETEX_SOLVER_NAME not in slv_def.CONIC_SOLVERS:
        slv_def.CONIC_SOLVERS.append(FACETEX_SOLVER_NAME)
    if FACETEX_SOLVER_NAME not in slv_def.INSTALLED_SOLVERS:
        slv_def.INSTALLED_SOLVERS.append(FACETEX_SOLVER_NAME)
    if not hasattr(s, "FACETEX"):
        setattr(s, "FACETEX", FACETEX_SOLVER_NAME)
    return FACETEX_SOLVER_NAME
