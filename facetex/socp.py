"""
FacetEx v3.0 — Exact Facial-Reduction SOCP & Robust Ellipsoidal Portfolio Engine.

Provides:
  - `SocpResult`: exact rational SOCP solution & duality-gap certificate metadata
  - `solve_socp(...)`: direct interface to native C11+GMP `fx_solve_socp_str`
    (Iterative Lorentz-Cone Facial Reduction + Nesterov-Todd HSD IPM + exact
    rational quadratic cone verification `t_q^2 >= ||u_q||^2` with zero sqrt error)
  - `solve_robust_socp_portfolio(...)`: Goldfarb-Iyengar worst-case ellipsoidal
    robust portfolio allocation with hard volatility cone cap & L1 turnover cost:
        max_w   mu^T w - kappa * ||L_mu^T w||_2 - risk_aversion * ||L^T w||_2
                       - turn_pen * ||w - w_prev||_1
        s.t.    ||L^T w||_2 <= vol_cap    (optional)
                sum_i w_i <= gross_cap    (or sum_i w_i == sum_eq)
                lb_i <= w_i <= ub_i
"""

from dataclasses import dataclass
from fractions import Fraction
from typing import List, Optional, Sequence, Tuple, Union
import ctypes
import math
import time

from ._core import (
    _lib,
    FX_OK,
    FX_ERR_INFEASIBLE,
    FX_ERR_UNBOUNDED,
    SocpStats,
    pack_vec,
    unpack_q_array,
)
from .verify import (
    build_socp_certificate_dict,
    export_certificate,
    verify_socp_certificate_dict,
)


@dataclass
class SocpResult:
    status: int
    certified_exact: bool
    status_name: str
    x: Optional[List[Fraction]]
    y: Optional[List[Fraction]]
    s: Optional[List[Fraction]]
    primal_objective: Optional[Fraction]
    dual_objective: Optional[Fraction]
    certified_gap: float
    fr_rounds: int
    cones_zeroed: int
    cones_collapsed: int
    ipm_iters: int
    elapsed_ms: float
    fr_ms: float
    ipm_ms: float
    exact_ms: float


@dataclass
class RobustSocpPortfolioResult:
    certified_exact: bool
    status_name: str
    weights: List[float]
    weights_exact: List[Fraction]
    expected_return: float
    uncertainty_penalty: float
    worst_case_return: float
    portfolio_vol: float
    turnover: float
    certified_gap: float
    fr_rounds: int
    ipm_iters: int
    elapsed_ms: float
    certificate: Optional[dict] = None
    verified_ok: bool = False
    verified_msg: str = ""


def _to_q(val, scale: int = 1_000_000) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val)
    return Fraction(int(round(float(val) * scale)), scale)


def solve_socp(
    m: int,
    n: int,
    n_lin: int,
    cone_dims: Sequence[int],
    a_rows: Sequence[int],
    a_cols: Sequence[int],
    a_vals: Sequence,
    b: Sequence,
    c: Sequence,
    cert_gap_tol: float = 1e-7,
    cert_path: Optional[str] = None,
) -> SocpResult:
    """
    Solve and certify a standard-form SOCP in exact rational arithmetic (Q):
      min  c^T x
      s.t. A x = b
           x in R_+^{n_lin} x Q_{cone_dims[0]} x ... x Q_{cone_dims[r-1]}

    Returns `SocpResult` with exact rational `x, y, s, primal_objective, dual_objective`
    satisfying Ax == b, A^T y + s == c, exact squared Lorentz cone inequalities
    t_q^2 >= ||u_q||^2, and exact gap bound (c^Tx - b^Ty)/(1 + |c^Tx|) <= cert_gap_tol
    (or an exact conic Farkas infeasibility certificate).
    """
    cone_dims_list = [int(k) for k in cone_dims]
    n_cones = len(cone_dims_list)
    if n_lin + sum(cone_dims_list) != n:
        raise ValueError(f"n_lin ({n_lin}) + sum(cone_dims) ({sum(cone_dims_list)}) != n ({n})")

    a_nnz = len(a_vals)
    cd_arr = (ctypes.c_int * max(1, n_cones))(*cone_dims_list) if n_cones > 0 else (ctypes.c_int * 1)(0)
    ar_arr = (ctypes.c_int * max(1, a_nnz))(*[int(r) for r in a_rows]) if a_nnz > 0 else (ctypes.c_int * 1)(0)
    ac_arr = (ctypes.c_int * max(1, a_nnz))(*[int(col) for col in a_cols]) if a_nnz > 0 else (ctypes.c_int * 1)(0)
    av_arr, _ka = pack_vec(a_vals) if a_nnz > 0 else ((ctypes.c_char_p * 1)(b"0"), [])
    b_arr, _kb = pack_vec(b) if m > 0 else ((ctypes.c_char_p * 1)(b"0"), [])
    c_arr, _kc = pack_vec(c)

    x_ptrs = (ctypes.c_void_p * n)()
    y_ptrs = (ctypes.c_void_p * max(1, m))()
    s_ptrs = (ctypes.c_void_p * n)()
    pobj_ptr = ctypes.c_void_p()
    dobj_ptr = ctypes.c_void_p()
    st = SocpStats()

    rc = _lib.fx_solve_socp_str(
        int(m),
        int(n),
        int(n_lin),
        int(n_cones),
        cd_arr if n_cones > 0 else None,
        int(a_nnz),
        ar_arr,
        ac_arr,
        av_arr,
        b_arr,
        c_arr,
        ctypes.c_double(float(cert_gap_tol)),
        x_ptrs,
        y_ptrs if m > 0 else None,
        s_ptrs,
        ctypes.byref(pobj_ptr),
        ctypes.byref(dobj_ptr),
        ctypes.byref(st),
    )

    cert = bool(st.certified_exact)
    x = y = s = None
    pobj = dobj = None
    if cert and rc == FX_OK:
        status_name = "OPTIMAL"
        x = unpack_q_array(x_ptrs, n)
        y = unpack_q_array(y_ptrs, m) if m > 0 else []
        s = unpack_q_array(s_ptrs, n)
        pobj = Fraction(ctypes.cast(pobj_ptr, ctypes.c_char_p).value.decode("ascii"))
        dobj = Fraction(ctypes.cast(dobj_ptr, ctypes.c_char_p).value.decode("ascii"))
        _lib.fx_free_str(pobj_ptr)
        _lib.fx_free_str(dobj_ptr)
    elif cert and rc == FX_ERR_INFEASIBLE:
        status_name = "INFEASIBLE"
        y = unpack_q_array(y_ptrs, m) if m > 0 else []
        s = unpack_q_array(s_ptrs, n)
        if dobj_ptr.value:
            dobj = Fraction(ctypes.cast(dobj_ptr, ctypes.c_char_p).value.decode("ascii"))
            _lib.fx_free_str(dobj_ptr)
    elif rc == FX_ERR_UNBOUNDED:
        status_name = "UNBOUNDED"
    else:
        status_name = "UNCONVERGED"

    res = SocpResult(
        status=int(rc),
        certified_exact=cert,
        status_name=status_name,
        x=x,
        y=y,
        s=s,
        primal_objective=pobj,
        dual_objective=dobj,
        certified_gap=float(st.certified_gap),
        fr_rounds=int(st.fr_rounds),
        cones_zeroed=int(st.cones_zeroed),
        cones_collapsed=int(st.cones_collapsed),
        ipm_iters=int(st.ipm_iters),
        elapsed_ms=float(st.elapsed_ms),
        fr_ms=float(st.fr_ms),
        ipm_ms=float(st.ipm_ms),
        exact_ms=float(st.exact_ms),
    )

    if cert_path is not None and cert and status_name in ("OPTIMAL", "INFEASIBLE"):
        cert_dict = build_socp_certificate_dict(
            m, n, n_lin, cone_dims_list, a_rows, a_cols, a_vals, b, c, res, cert_gap_tol=cert_gap_tol
        )
        export_certificate(cert_dict, cert_path)

    return res


def _psd_factor_rows(mat, tol: float = 1e-12) -> List[List[float]]:
    """
    Compute factor F (shape r x d) such that F^T F = mat (up to PSD truncation tol),
    so ||F w||_2 = sqrt(w^T mat w). Uses numpy eigh if available, else pure-Python Cholesky.
    """
    d = len(mat)
    try:
        import numpy as np

        M = np.asarray(mat, dtype=float)
        M = 0.5 * (M + M.T)
        evals, evecs = np.linalg.eigh(M)
        rows = []
        for idx in range(d - 1, -1, -1):
            ev = float(evals[idx])
            if ev > tol:
                s = math.sqrt(ev)
                rows.append([s * float(evecs[j, idx]) for j in range(d)])
        return rows
    except ImportError:
        # Pure-Python Cholesky fallback for PSD matrix
        L = [[0.0] * d for _ in range(d)]
        for i in range(d):
            for j in range(i + 1):
                s = float(mat[i][j]) - sum(L[i][k] * L[j][k] for k in range(j))
                if i == j:
                    L[i][j] = math.sqrt(max(0.0, s))
                elif L[j][j] > tol:
                    L[i][j] = s / L[j][j]
        # Return L^T rows (so ||L^T w||_2^2 = w^T L L^T w = w^T Sigma w)
        return [[L[j][i] for j in range(d)] for i in range(d) if L[i][i] > tol]


def solve_robust_socp_portfolio(
    mu: Sequence[float],
    Sigma: Sequence[Sequence[float]],
    Sigma_mu: Optional[Sequence[Sequence[float]]] = None,
    n_obs: float = 100.0,
    kappa: float = 1.0,
    risk_aversion: float = 0.0,
    vol_cap: Optional[float] = None,
    w_prev: Optional[Sequence[float]] = None,
    turn_pen: float = 0.0,
    lb: Union[float, Sequence[float]] = 0.0,
    ub: Union[float, Sequence[float]] = 1.0,
    gross_cap: Optional[float] = 1.0,
    sum_eq: Optional[float] = None,
    quant_scale: int = 100_000,
    cert_gap_tol: float = 1e-6,
    verify_zero_trust: bool = True,
    cert_path: Optional[str] = None,
) -> RobustSocpPortfolioResult:
    """
    Goldfarb-Iyengar Worst-Case Ellipsoidal Robust Portfolio Optimization via FacetEx-SOCP.

    Solves in exact rational arithmetic (Q):
        max_w   mu^T w - kappa * ||L_mu^T w||_2 - risk_aversion * ||L^T w||_2
                       - turn_pen * ||w - w_prev||_1
        s.t.    ||L^T w||_2 <= vol_cap            (if vol_cap is not None)
                sum_i w_i == sum_eq               (if sum_eq is not None)
                sum_i w_i <= gross_cap            (if sum_eq is None and gross_cap is not None;
                                                   assumes long-only lb >= 0 or caps sum(w))
                lb_i <= w_i <= ub_i

    where Sigma = L L^T and Sigma_mu = L_mu L_mu^T (defaults to Sigma / n_obs).
    """
    t0 = time.perf_counter()
    d = len(mu)
    lb_vec = [float(lb)] * d if isinstance(lb, (int, float, Fraction)) else [float(v) for v in lb]
    ub_vec = [float(ub)] * d if isinstance(ub, (int, float, Fraction)) else [float(v) for v in ub]
    if any(lb_vec[i] > ub_vec[i] for i in range(d)):
        raise ValueError("Inconsistent portfolio bounds: lb > ub")

    # Build PSD factors F_vol (||F_vol w||_2 = sqrt(w^T Sigma w)) and F_unc (||F_unc w||_2 = sqrt(w^T Sigma_mu w))
    F_vol = _psd_factor_rows(Sigma)
    if Sigma_mu is None:
        inv_n = 1.0 / max(1.0, float(n_obs))
        Sigma_mu_eff = [[float(Sigma[i][j]) * inv_n for j in range(d)] for i in range(d)]
    else:
        Sigma_mu_eff = Sigma_mu
    F_unc = _psd_factor_rows(Sigma_mu_eff) if kappa > 0.0 else []

    use_unc = (kappa > 0.0) and (len(F_unc) > 0)
    use_vol = ((vol_cap is not None) or (risk_aversion > 0.0)) and (len(F_vol) > 0)
    use_turn = (w_prev is not None) and (turn_pen > 0.0)
    use_gross_ineq = (sum_eq is None) and (gross_cap is not None)
    use_vol_cap = use_vol and (vol_cap is not None)

    # Exact rational data
    mu_q = [_to_q(v, quant_scale) for v in mu]
    lb_q = [_to_q(v, quant_scale) for v in lb_vec]
    ub_q = [_to_q(v, quant_scale) for v in ub_vec]
    kappa_q = _to_q(kappa, quant_scale)
    ra_q = _to_q(risk_aversion, quant_scale)
    tpen_q = _to_q(turn_pen, quant_scale)
    F_unc_q = [[_to_q(v, quant_scale) for v in row] for row in F_unc]
    F_vol_q = [[_to_q(v, quant_scale) for v in row] for row in F_vol]

    # Variable layout:
    # Linear nonnegative vars (n_lin):
    #   0 .. d-1            : w_tilde[i] = w[i] - lb[i] >= 0
    #   d .. 2d-1           : u_sl[i]    = ub[i] - w[i] >= 0
    #   optional 2d .. 4d-1 : d_pos[i], d_neg[i] >= 0 (if use_turn)
    #   optional s_gross    : gross cap slack >= 0 (if use_gross_ineq)
    #   optional s_vol      : vol cap slack >= 0 (if use_vol_cap)
    # Lorentz cones:
    #   optional Q_{r_unc+1}: (t_unc, z_unc_0 .. z_unc_{r_unc-1})
    #   optional Q_{r_vol+1}: (t_vol, z_vol_0 .. z_vol_{r_vol-1})
    col = 0
    idx_w = list(range(col, col + d)); col += d
    idx_u = list(range(col, col + d)); col += d
    if use_turn:
        idx_dp = list(range(col, col + d)); col += d
        idx_dn = list(range(col, col + d)); col += d
    else:
        idx_dp = idx_dn = []
    idx_sg = col if use_gross_ineq else -1
    if use_gross_ineq:
        col += 1
    idx_sv = col if use_vol_cap else -1
    if use_vol_cap:
        col += 1
    n_lin = col

    cone_dims = []
    idx_t_unc = -1
    idx_z_unc = []
    if use_unc:
        r_u = len(F_unc_q)
        cone_dims.append(r_u + 1)
        idx_t_unc = col; col += 1
        idx_z_unc = list(range(col, col + r_u)); col += r_u

    idx_t_vol = -1
    idx_z_vol = []
    if use_vol:
        r_v = len(F_vol_q)
        cone_dims.append(r_v + 1)
        idx_t_vol = col; col += 1
        idx_z_vol = list(range(col, col + r_v)); col += r_v

    n_total = col
    c_q = [Fraction(0)] * n_total
    for i in range(d):
        c_q[idx_w[i]] = -mu_q[i]
    if use_turn:
        for i in range(d):
            c_q[idx_dp[i]] = tpen_q
            c_q[idx_dn[i]] = tpen_q
    if use_unc:
        c_q[idx_t_unc] = kappa_q
    if use_vol and risk_aversion > 0.0:
        c_q[idx_t_vol] = ra_q

    a_rows: List[int] = []
    a_cols: List[int] = []
    a_vals: List[Fraction] = []
    b_q: List[Fraction] = []

    def add_row(entries: List[Tuple[int, Fraction]], rhs: Fraction):
        r = len(b_q)
        for c_i, v in entries:
            if v != 0:
                a_rows.append(r)
                a_cols.append(c_i)
                a_vals.append(v)
        b_q.append(rhs)

    # 1. Upper-bound slacks: w_tilde[i] + u_sl[i] = ub[i] - lb[i]
    for i in range(d):
        add_row([(idx_w[i], Fraction(1)), (idx_u[i], Fraction(1))], ub_q[i] - lb_q[i])

    # 2. Budget equality or gross cap inequality
    sum_lb = sum(lb_q, Fraction(0))
    if sum_eq is not None:
        add_row([(idx_w[i], Fraction(1)) for i in range(d)], _to_q(sum_eq, quant_scale) - sum_lb)
    elif use_gross_ineq:
        entries = [(idx_w[i], Fraction(1)) for i in range(d)] + [(idx_sg, Fraction(1))]
        add_row(entries, _to_q(gross_cap, quant_scale) - sum_lb)

    # 3. L1 turnover equalities: w_tilde[i] - d_pos[i] + d_neg[i] = w_prev[i] - lb[i]
    if use_turn:
        wp_q = [_to_q(v, quant_scale) for v in w_prev]
        for i in range(d):
            add_row(
                [(idx_w[i], Fraction(1)), (idx_dp[i], Fraction(-1)), (idx_dn[i], Fraction(1))],
                wp_q[i] - lb_q[i],
            )

    # 4. Uncertainty cone equalities: z_unc[r] - sum_i F_unc[r][i] * w_tilde[i] = sum_i F_unc[r][i] * lb[i]
    if use_unc:
        for r_i, frow in enumerate(F_unc_q):
            rhs = sum(frow[i] * lb_q[i] for i in range(d))
            entries = [(idx_z_unc[r_i], Fraction(1))] + [(idx_w[i], -frow[i]) for i in range(d)]
            add_row(entries, rhs)

    # 5. Volatility cone equalities: z_vol[r] - sum_i F_vol[r][i] * w_tilde[i] = sum_i F_vol[r][i] * lb[i]
    if use_vol:
        for r_i, frow in enumerate(F_vol_q):
            rhs = sum(frow[i] * lb_q[i] for i in range(d))
            entries = [(idx_z_vol[r_i], Fraction(1))] + [(idx_w[i], -frow[i]) for i in range(d)]
            add_row(entries, rhs)
        if use_vol_cap:
            add_row([(idx_t_vol, Fraction(1)), (idx_sv, Fraction(1))], _to_q(vol_cap, quant_scale))

    m_total = len(b_q)
    res = solve_socp(
        m_total, n_total, n_lin, cone_dims, a_rows, a_cols, a_vals, b_q, c_q,
        cert_gap_tol=cert_gap_tol, cert_path=cert_path,
    )

    cert_dict = None
    ver_ok = False
    ver_msg = ""
    if res.certified_exact and res.status_name in ("OPTIMAL", "INFEASIBLE"):
        cert_dict = build_socp_certificate_dict(
            m_total, n_total, n_lin, cone_dims, a_rows, a_cols, a_vals, b_q, c_q, res,
            cert_gap_tol=cert_gap_tol,
        )
        if verify_zero_trust:
            ver_ok, ver_msg = verify_socp_certificate_dict(cert_dict)

    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    if not res.certified_exact or res.status_name != "OPTIMAL" or res.x is None:
        return RobustSocpPortfolioResult(
            certified_exact=res.certified_exact,
            status_name=res.status_name,
            weights=[0.0] * d,
            weights_exact=[Fraction(0)] * d,
            expected_return=0.0,
            uncertainty_penalty=0.0,
            worst_case_return=0.0,
            portfolio_vol=0.0,
            turnover=0.0,
            certified_gap=res.certified_gap,
            fr_rounds=res.fr_rounds,
            ipm_iters=res.ipm_iters,
            elapsed_ms=elapsed_ms,
            certificate=cert_dict,
            verified_ok=ver_ok,
            verified_msg=ver_msg,
        )

    w_exact = [lb_q[i] + res.x[idx_w[i]] for i in range(d)]
    w_f = [float(v) for v in w_exact]
    exp_ret = sum(float(mu[i]) * w_f[i] for i in range(d))
    unc_norm = math.sqrt(sum(sum(frow[i] * w_f[i] for i in range(d)) ** 2 for frow in F_unc)) if F_unc else 0.0
    unc_pen = float(kappa) * unc_norm
    pvol = math.sqrt(sum(sum(frow[i] * w_f[i] for i in range(d)) ** 2 for frow in F_vol)) if F_vol else 0.0
    turn = sum(abs(w_f[i] - float(w_prev[i])) for i in range(d)) if w_prev is not None else 0.0

    return RobustSocpPortfolioResult(
        certified_exact=res.certified_exact,
        status_name=res.status_name,
        weights=w_f,
        weights_exact=w_exact,
        expected_return=exp_ret,
        uncertainty_penalty=unc_pen,
        worst_case_return=exp_ret - unc_pen,
        portfolio_vol=pvol,
        turnover=turn,
        certified_gap=res.certified_gap,
        fr_rounds=res.fr_rounds,
        ipm_iters=res.ipm_iters,
        elapsed_ms=elapsed_ms,
        certificate=cert_dict,
        verified_ok=ver_ok,
        verified_msg=ver_msg,
    )
