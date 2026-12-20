"""
FacetEx — Unified C11+GMP Hybrid Exact Facial-Reduction Solver.

Public API:
  - solve_plcp(M, q, ...)       : Engine 1 — Exact q-independent P-Matrix LCP & USO
  - solve_lp(A, b, c)           : Engine 2 — Exact multi-scale rational LP
  - solve_ilp_delta(A, b, c)    : Engine 3 — Exact large-RHS Delta-modular ILP
  - solve_mps_file(path, ...)   : Read & solve standard MPS/QPS file in exact Q
  - solve_qps_file(path, ...)   : Read & solve convex QP (.qps) in exact Q
  - solve_lp_file(path, ...)    : Read & solve CPLEX .lp file in exact Q
  - solve_sdpa_file(path, ...)  : Read & certify SDPA (.dat-s / .dat) SDP in exact Q
  - solve_cbf_file(path, ...)   : Read & certify CBF (.cbf) LP / SOCP / SDP in exact Q
  - read_mps, read_qps, read_lp_file, read_sdpa, read_cbf
"""
import ctypes
from dataclasses import dataclass
from fractions import Fraction
from typing import Optional

from ._core import (
    _lib,
    FX_OK,
    FX_ERR_INFEASIBLE,
    FX_ERR_UNBOUNDED,
    FX_VSTAT_BASIC,
    FX_VSTAT_AT_LO,
    FX_VSTAT_AT_UP,
    FX_VSTAT_FIXED,
    FX_VSTAT_FREE,
    PlcpStats,
    PlcpBaseStats,
    LpStats,
    IlpStats,
    QpStats,
    pack_flat_matrix,
    pack_vec,
    pack_opt_vec,
    unpack_q_array,
)
from .io_formats import (
    ParsedModel,
    ParsedSDPA,
    ParsedCBF,
    StandardFormLP,
    StandardFormSparseLP,
    BoundedFormSparseLP,
    BoundedFormSparseQP,
    StandardFormSOCP,
    CanonicalSDP,
    read_mps,
    read_qps,
    read_lp_file,
    read_sdpa,
    read_cbf,
    canonicalize_to_standard_form,
    canonicalize_to_sparse_standard_form,
    canonicalize_to_bounded_form,
    canonicalize_to_bounded_qp,
    canonicalize_cbf_to_lp,
    canonicalize_cbf_to_socp,
    canonicalize_cbf_to_sdp,
    recover_original_solution,
    recover_cbf_socp_solution,
)

from .verify import (
    compute_problem_sha256,
    build_certificate_dict,
    export_certificate,
    verify_certificate_dict,
    verify_certificate_file,
    compute_qp_problem_sha256,
    build_qp_certificate_dict,
    verify_qp_certificate_dict,
    compute_socp_problem_sha256,
    build_socp_certificate_dict,
    verify_socp_certificate_dict,
    compute_sdp_problem_sha256,
    build_sdp_certificate_dict,
    verify_sdp_certificate_dict,
    compute_sos_problem_sha256,
    build_sos_certificate_dict,
    verify_sos_certificate_dict,
    compute_interval_sdp_problem_sha256,
    build_interval_sdp_certificate_dict,
    verify_interval_sdp_certificate_dict,
    compute_polytope_psd_problem_sha256,
    build_polytope_psd_certificate_dict,
    verify_polytope_psd_certificate_dict,
    compute_hybrid_modp_problem_sha256,
    build_hybrid_modp_certificate_dict,
    verify_hybrid_modp_certificate_dict,
    compute_ilp_problem_sha256,
    build_ilp_certificate_dict,
    verify_ilp_certificate_dict,
)
from .socp import (
    SocpResult,
    RobustSocpPortfolioResult,
    solve_socp,
    solve_robust_socp_portfolio,
)
from .socp_exact import (
    SingleConeSocpResult,
    SingleConeLpFeasResult,
    MultiScaleSocpResult,
    solve_single_cone_socp,
    certify_single_cone_lp_feasibility,
    solve_socp_multiscale,
)
from .sdp_exact import (
    PsdCertResult,
    SdpCertResult,
    SosCertResult,
    MultiScaleSdpResult,
    IntervalPsdCertResult,
    IntervalSpectralUbResult,
    PolytopePsdExclusionResult,
    PolytopeBatchResult,
    certify_psd_ldl,
    nt_ipm_sdp_f64,
    certify_sdp_dual_bound,
    certify_sdp_fr_chain,
    certify_sos_polynomial,
    solve_sdp_multiscale,
    certify_interval_psd,
    certify_interval_spectral_ub,
    certify_polytope_psd_exclusion,
    certify_polytope_psd_exclusion_batch,
)
from .adapters import (
    certify_highs_bounded,
    certify_file,
    linprog_exact,
    certify_clarabel_qp,
    certify_highs_qp,
    quadprog_exact,
)
from .qpsolvers_adapter import (
    facetex_solve_problem,
    facetex_solve_qp,
)
from .cvxpy_adapter import (
    get_cvxpy_solvers,
    register_cvxpy_solver,
)
from .robust import (
    RobustFitResult,
    BestKResult,
    fit_robust_l1,
    fit_quantile_lp,
    fit_huber_qp,
    select_best_k_portfolio,
)
from .lean_bridge import (
    LeanVerifyResult,
    cert_to_lean_source,
    export_fxcert_to_lean,
    verify_lean_module,
    verify_fxcert_dict_in_lean,
    verify_fxcert_in_lean,
)
from .hybrid_modp import (
    ModPResult,
    HybridModPCertResult,
    solve_modp_linear,
    certify_hybrid_lp_modp_infeasibility,
    certify_hybrid_sos_modp_infeasibility,
)
from .ilp_binary import (
    BinaryIlpResult,
    solve_ilp_binary,
)

__version__ = "4.5.0"


@dataclass
class PlcpResult:
    status: int
    certified_exact: bool
    basis: set
    w: Optional[list]
    z: Optional[list]
    rounds: int
    total_ipm_iters: int
    squaring_guesses: int
    elapsed_ms: float
    ipm_ms: float
    exact_ms: float


@dataclass
class LpResult:
    status: int
    certified_exact: bool
    basis: Optional[list]
    x: Optional[list]
    y: Optional[list]
    objective: Optional[Fraction]
    rounds: int
    total_ipm_iters: int
    cleanup_steps: int
    elapsed_ms: float
    ipm_ms: float
    exact_ms: float
    named_x: Optional[dict] = None
    status_name: str = "OPTIMAL"
    vstat: Optional[list] = None
    ray: Optional[list] = None


@dataclass
class IlpResult:
    status: int
    certified_exact: bool
    x: Optional[list]
    objective: Optional[Fraction]
    basis_det: int
    used_gomory_collapse: bool
    dijkstra_pops: int
    elapsed_ms: float
    lp_ms: float
    group_ms: float
    named_x: Optional[dict] = None


@dataclass
class QpResult:
    status: int
    certified_exact: bool
    q_psd_certified: bool
    q_rank: int
    x: Optional[list]
    y: Optional[list]
    z: Optional[list]
    objective: Optional[Fraction]
    admm_iters: int
    exact_kkt_solves: int
    n_active_bounds: int
    elapsed_ms: float
    warm_ms: float
    exact_ms: float
    status_name: str = "OPTIMAL"
    vstat: Optional[list] = None
    ray: Optional[list] = None
    named_x: Optional[dict] = None


def solve_qp_bounded(m, n, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals,
                     b, c, lb=None, ub=None, *, q_is_upper: bool = True,
                     warm_vstat=None) -> QpResult:
    """
    Engine 4 (v3.0): Exact Rational Sparse Convex QP Solver & Certifier.
      min  0.5 * x^T Q x + c^T x   s.t.   A x = b,   lb <= x <= ub
    Certifies OPTIMAL (exact Q>=0 + KKT + gap=0), INFEASIBLE (Farkas ray), or UNBOUNDED (Qr=0, Ar=0, c^Tr<0).
    """
    q_nnz = len(q_vals)
    a_nnz = len(a_vals)
    qr_arr = (ctypes.c_int * max(1, q_nnz))(*([int(v) for v in q_rows] if q_nnz else [0]))
    qc_arr = (ctypes.c_int * max(1, q_nnz))(*([int(v) for v in q_cols] if q_nnz else [0]))
    qv_arr, _qv = pack_vec(q_vals) if q_nnz else ((ctypes.c_char_p * 1)(b"0"), None)

    ar_arr = (ctypes.c_int * max(1, a_nnz))(*([int(v) for v in a_rows] if a_nnz else [0]))
    ac_arr = (ctypes.c_int * max(1, a_nnz))(*([int(v) for v in a_cols] if a_nnz else [0]))
    av_arr, _av = pack_vec(a_vals) if a_nnz else ((ctypes.c_char_p * 1)(b"0"), None)

    b_arr, _b = pack_vec(b) if m > 0 else ((ctypes.c_char_p * 1)(b"0"), None)
    c_arr, _c = pack_vec(c)
    lb_arr, _lb = pack_opt_vec([Fraction(0)] * n if lb is None else lb)
    ub_arr, _ub = pack_opt_vec([None] * n if ub is None else ub)

    wvs_ptr = (ctypes.c_int * n)(*[int(v) for v in warm_vstat]) if warm_vstat is not None else None
    vs_out = (ctypes.c_int * n)()
    x_ptrs = (ctypes.c_void_p * n)()
    y_ptrs = (ctypes.c_void_p * max(1, m))()
    z_ptrs = (ctypes.c_void_p * n)()
    r_ptrs = (ctypes.c_void_p * n)()
    obj_ptr = ctypes.c_void_p()
    st = QpStats()

    rc = _lib.fx_solve_qp_bounded_str(
        int(m), int(n),
        int(q_nnz), qr_arr, qc_arr, qv_arr, 1 if q_is_upper else 0,
        int(a_nnz), ar_arr, ac_arr, av_arr,
        b_arr if m > 0 else None, c_arr, lb_arr, ub_arr,
        wvs_ptr, vs_out, x_ptrs, y_ptrs if m > 0 else None, z_ptrs, r_ptrs,
        ctypes.byref(obj_ptr), ctypes.byref(st),
    )

    x = y = z = ray = obj = None
    if st.certified_exact and rc == FX_OK:
        status_name = "OPTIMAL"
        x = unpack_q_array(x_ptrs, n)
        y = unpack_q_array(y_ptrs, m) if m > 0 else []
        z = unpack_q_array(z_ptrs, n)
        obj = Fraction(ctypes.cast(obj_ptr, ctypes.c_char_p).value.decode("ascii"))
        _lib.fx_free_str(obj_ptr)
    elif st.certified_exact and rc == FX_ERR_INFEASIBLE:
        status_name = "INFEASIBLE"
        y = unpack_q_array(y_ptrs, m) if m > 0 else []
    elif st.certified_exact and rc == FX_ERR_UNBOUNDED:
        status_name = "UNBOUNDED"
        x = unpack_q_array(x_ptrs, n)
        ray = unpack_q_array(r_ptrs, n)
    elif not st.q_psd_certified and rc == -1:
        status_name = "NONCONVEX_Q"
    else:
        status_name = "UNCONVERGED"

    return QpResult(
        status=rc,
        certified_exact=bool(st.certified_exact),
        q_psd_certified=bool(st.q_psd_certified),
        q_rank=st.q_rank,
        x=x,
        y=y,
        z=z,
        objective=obj,
        admm_iters=st.admm_iters,
        exact_kkt_solves=st.exact_kkt_solves,
        n_active_bounds=st.n_active_bounds,
        elapsed_ms=st.elapsed_ms,
        warm_ms=st.warm_ms,
        exact_ms=st.exact_ms,
        status_name=status_name,
        vstat=list(vs_out) if st.certified_exact else None,
        ray=ray,
    )


def solve_plcp(M, q, chi_ub=50.0, auto_condition=True) -> PlcpResult:
    n = len(M)
    M_arr, _ = pack_flat_matrix(M)
    q_arr, _ = pack_vec(q)
    B_out = (ctypes.c_uint8 * n)()
    w_ptrs = (ctypes.c_void_p * n)()
    z_ptrs = (ctypes.c_void_p * n)()
    st = PlcpStats()
    rc = _lib.fx_solve_plcp_str(
        n, M_arr, q_arr, float(chi_ub), 1 if auto_condition else 0,
        B_out, w_ptrs, z_ptrs, ctypes.byref(st)
    )
    B_set = {i for i in range(n) if B_out[i]}
    w = unpack_q_array(w_ptrs, n) if rc == 0 else None
    z = unpack_q_array(z_ptrs, n) if rc == 0 else None
    return PlcpResult(
        status=rc,
        certified_exact=(rc == 0),
        basis=B_set,
        w=w,
        z=z,
        rounds=st.rounds,
        total_ipm_iters=st.total_ipm_iters,
        squaring_guesses=st.squaring_guesses,
        elapsed_ms=st.elapsed_ms,
        ipm_ms=st.ipm_ms,
        exact_ms=st.exact_ms,
    )


def baseline_plcp_direct_ipm(M, q, max_iters=400):
    n = len(M)
    M_arr, _ = pack_flat_matrix(M)
    q_arr, _ = pack_vec(q)
    B_out = (ctypes.c_uint8 * n)()
    st = PlcpBaseStats()
    rc = _lib.fx_baseline_plcp_direct_ipm_str(n, M_arr, q_arr, max_iters, B_out, ctypes.byref(st))
    return rc, {i for i in range(n) if B_out[i]}, st


def baseline_plcp_murty(M, q, max_pivots=100000):
    n = len(M)
    M_arr, _ = pack_flat_matrix(M)
    q_arr, _ = pack_vec(q)
    B_out = (ctypes.c_uint8 * n)()
    st = PlcpBaseStats()
    rc = _lib.fx_baseline_plcp_murty_str(n, M_arr, q_arr, max_pivots, B_out, ctypes.byref(st))
    return rc, {i for i in range(n) if B_out[i]}, st


def baseline_plcp_lemke(M, q, max_pivots=100000):
    n = len(M)
    M_arr, _ = pack_flat_matrix(M)
    q_arr, _ = pack_vec(q)
    B_out = (ctypes.c_uint8 * n)()
    st = PlcpBaseStats()
    rc = _lib.fx_baseline_plcp_lemke_str(n, M_arr, q_arr, max_pivots, B_out, ctypes.byref(st))
    return rc, {i for i in range(n) if B_out[i]}, st


def solve_lp(A, b, c) -> LpResult:
    m = len(A)
    n = len(A[0])
    A_arr, _ = pack_flat_matrix(A)
    b_arr, _ = pack_vec(b)
    c_arr, _ = pack_vec(c)
    B_out = (ctypes.c_int * m)()
    x_ptrs = (ctypes.c_void_p * n)()
    y_ptrs = (ctypes.c_void_p * m)()
    obj_ptr = ctypes.c_void_p()
    st = LpStats()
    rc = _lib.fx_solve_lp_str(
        m, n, A_arr, b_arr, c_arr, B_out, x_ptrs, y_ptrs,
        ctypes.byref(obj_ptr), ctypes.byref(st)
    )
    if rc == 0:
        x = unpack_q_array(x_ptrs, n)
        y = unpack_q_array(y_ptrs, m)
        obj = Fraction(ctypes.cast(obj_ptr, ctypes.c_char_p).value.decode("ascii"))
        _lib.fx_free_str(obj_ptr)
        B = [B_out[i] for i in range(m)]
    else:
        B, x, y, obj = None, None, None, None
    return LpResult(
        status=rc,
        certified_exact=(rc == 0 and bool(st.certified_exact)),
        basis=B,
        x=x,
        y=y,
        objective=obj,
        rounds=st.rounds,
        total_ipm_iters=st.total_ipm_iters,
        cleanup_steps=st.cleanup_steps,
        elapsed_ms=st.elapsed_ms,
        ipm_ms=st.ipm_ms,
        exact_ms=st.exact_ms,
    )


def solve_lp_sparse(m, n, rows, cols, vals, b, c, warm_basis=None) -> LpResult:
    """True sparse COO exact LP solver (zero dense m*n allocation; scales to n = 5,000+!)."""
    nnz = len(vals)
    r_arr = (ctypes.c_int * (nnz if nnz > 0 else 1))(*rows)
    c_arr = (ctypes.c_int * (nnz if nnz > 0 else 1))(*cols)
    v_arr, _v_keep = pack_vec(vals)
    b_arr, _b_keep = pack_vec(b)
    cost_arr, _c_keep = pack_vec(c)
    warm_ptr = (ctypes.c_int * m)(*warm_basis) if warm_basis is not None else None
    B_out = (ctypes.c_int * m)()
    x_ptrs = (ctypes.c_void_p * n)()
    y_ptrs = (ctypes.c_void_p * m)()
    obj_ptr = ctypes.c_void_p()
    st = LpStats()
    rc = _lib.fx_solve_lp_sparse_str(
        m, n, nnz, r_arr, c_arr, v_arr, b_arr, cost_arr, warm_ptr,
        B_out, x_ptrs, y_ptrs, ctypes.byref(obj_ptr), ctypes.byref(st)
    )
    if rc == 0:
        x = unpack_q_array(x_ptrs, n)
        y = unpack_q_array(y_ptrs, m)
        obj = Fraction(ctypes.cast(obj_ptr, ctypes.c_char_p).value.decode("ascii"))
        _lib.fx_free_str(obj_ptr)
        B = [B_out[i] for i in range(m)]
    else:
        B, x, y, obj = None, None, None, None
    return LpResult(
        status=rc,
        certified_exact=(rc == 0 and bool(st.certified_exact)),
        basis=B,
        x=x,
        y=y,
        objective=obj,
        rounds=st.rounds,
        total_ipm_iters=st.total_ipm_iters,
        cleanup_steps=st.cleanup_steps,
        elapsed_ms=st.elapsed_ms,
        ipm_ms=st.ipm_ms,
        exact_ms=st.exact_ms,
    )


def solve_lp_bounded(m, n, rows, cols, vals, b, c, lb=None, ub=None,
                     warm_basis=None, warm_vstat=None) -> LpResult:
    """
    Native Bounded-Variable Exact Sparse LP Solver (FacetEx v2.0):
      min c^T x   s.t.   A x = b,   lb <= x <= ub
    Certifies ALL 3 outcomes in exact Q (61-bit M61 Sparse Markowitz Dixon):
      - OPTIMAL    (status == 0) : exact primal x, dual y, objective
      - INFEASIBLE (status == -4): exact Farkas dual ray y
      - UNBOUNDED  (status == -5): exact feasible point x and recession ray `ray`
    """
    nnz = len(vals)
    r_arr = (ctypes.c_int * (nnz if nnz > 0 else 1))(*rows)
    c_arr = (ctypes.c_int * (nnz if nnz > 0 else 1))(*cols)
    v_arr, _v_keep = pack_vec(vals)
    b_arr, _b_keep = pack_vec(b)
    cost_arr, _c_keep = pack_vec(c)
    lb_list = [Fraction(0)] * n if lb is None else lb
    ub_list = [None] * n if ub is None else ub
    lb_arr, _lb_keep = pack_opt_vec(lb_list)
    ub_arr, _ub_keep = pack_opt_vec(ub_list)

    warm_b_ptr = (ctypes.c_int * m)(*warm_basis) if warm_basis is not None else None
    warm_v_ptr = (ctypes.c_int * n)(*warm_vstat) if warm_vstat is not None else None

    B_out = (ctypes.c_int * m)()
    vstat_out = (ctypes.c_int * n)()
    x_ptrs = (ctypes.c_void_p * n)()
    y_ptrs = (ctypes.c_void_p * m)()
    ray_ptrs = (ctypes.c_void_p * n)()
    obj_ptr = ctypes.c_void_p()
    st = LpStats()

    rc = _lib.fx_solve_lp_bounded_str(
        m, n, nnz, r_arr, c_arr, v_arr, b_arr, cost_arr, lb_arr, ub_arr,
        warm_b_ptr, warm_v_ptr, B_out, vstat_out,
        x_ptrs, y_ptrs, ray_ptrs, ctypes.byref(obj_ptr), ctypes.byref(st)
    )

    cert = bool(st.certified_exact)
    B, x, y, ray, obj = None, None, None, None, None
    vs = [vstat_out[j] for j in range(n)]
    if cert and rc == FX_OK:
        status_name = "OPTIMAL"
        x = unpack_q_array(x_ptrs, n)
        y = unpack_q_array(y_ptrs, m)
        obj = Fraction(ctypes.cast(obj_ptr, ctypes.c_char_p).value.decode("ascii"))
        _lib.fx_free_str(obj_ptr)
        B = [B_out[i] for i in range(m)]
    elif cert and rc == FX_ERR_INFEASIBLE:
        status_name = "INFEASIBLE"
        y = unpack_q_array(y_ptrs, m)
        B = [B_out[i] for i in range(m)]
    elif cert and rc == FX_ERR_UNBOUNDED:
        status_name = "UNBOUNDED"
        x = unpack_q_array(x_ptrs, n)
        ray = unpack_q_array(ray_ptrs, n)
        B = [B_out[i] for i in range(m)]
    else:
        status_name = "UNCONVERGED"

    return LpResult(
        status=rc,
        certified_exact=cert,
        basis=B,
        x=x,
        y=y,
        objective=obj,
        rounds=st.rounds,
        total_ipm_iters=st.total_ipm_iters,
        cleanup_steps=st.cleanup_steps,
        elapsed_ms=st.elapsed_ms,
        ipm_ms=st.ipm_ms,
        exact_ms=st.exact_ms,
        status_name=status_name,
        vstat=vs,
        ray=ray,
    )


def solve_ilp_delta(A, b, c) -> IlpResult:
    m = len(A)
    n = len(A[0])
    A_arr, _ = pack_flat_matrix(A)
    b_arr, _ = pack_vec(b)
    c_arr, _ = pack_vec(c)
    x_ptrs = (ctypes.c_void_p * n)()
    obj_ptr = ctypes.c_void_p()
    st = IlpStats()
    rc = _lib.fx_solve_ilp_delta_str(
        m, n, A_arr, b_arr, c_arr, x_ptrs, ctypes.byref(obj_ptr), ctypes.byref(st)
    )
    if rc == 0:
        x = unpack_q_array(x_ptrs, n)
        obj = Fraction(ctypes.cast(obj_ptr, ctypes.c_char_p).value.decode("ascii"))
        _lib.fx_free_str(obj_ptr)
    else:
        x, obj = None, None
    return IlpResult(
        status=rc,
        certified_exact=(rc == 0 and bool(st.certified_exact)),
        x=x,
        objective=obj,
        basis_det=st.basis_det,
        used_gomory_collapse=bool(st.used_gomory_collapse),
        dijkstra_pops=st.dijkstra_pops,
        elapsed_ms=st.elapsed_ms,
        lp_ms=st.lp_ms,
        group_ms=st.group_ms,
    )


def solve_parsed_model(model: ParsedModel, mode: str = "auto"):
    """Solve any ParsedModel (from MPS, QPS, or LP file) in exact rational arithmetic."""
    if mode == "auto":
        if model.quad_obj:
            is_pure_nonneg_unconstrained = (
                not model.row_names
                and model.sense == "min"
                and model.obj_const == 0
                and all(
                    model.lb.get(v, Fraction(0)) == 0 and model.ub.get(v) is None
                    for v in model.var_names
                )
            )
            mode = "plcp" if is_pure_nonneg_unconstrained else "qp"
        elif model.integrality:
            mode = "ilp"
        else:
            mode = "lp"

    if mode == "plcp":
        # Nonnegative QP min 0.5 z^T Q z + q^T z s.t. z >= 0 -> LCP(Q, q)
        n = len(model.var_names)
        vidx = {v: i for i, v in enumerate(model.var_names)}
        M = [[Fraction(0)] * n for _ in range(n)]
        for (v1, v2), val in model.quad_obj.items():
            M[vidx[v1]][vidx[v2]] = val
        q = [model.obj_coeffs.get(v, Fraction(0)) for v in model.var_names]
        return solve_plcp(M, q, auto_condition=True)

    if mode == "qp":
        bp_qp = canonicalize_to_bounded_qp(model)
        res = solve_qp_bounded(
            bp_qp.m, bp_qp.n,
            bp_qp.q_rows, bp_qp.q_cols, bp_qp.q_vals,
            bp_qp.rows, bp_qp.cols, bp_qp.vals,
            bp_qp.b, bp_qp.c, bp_qp.lb, bp_qp.ub,
            q_is_upper=True,
        )
        if res.certified_exact and res.status == FX_OK:
            res.named_x = {v: res.x[i] for i, v in enumerate(bp_qp.orig_var_names)}
            res.objective = bp_qp.sense_sign * (res.objective + bp_qp.obj_shift)
        return res

    if mode == "ilp":
        std_lp = canonicalize_to_standard_form(model)
        res = solve_ilp_delta(std_lp.A, std_lp.b, std_lp.c)
        if res.certified_exact:
            named_x, orig_obj = recover_original_solution(std_lp, res.x, res.objective)
            res.named_x = named_x
            res.objective = orig_obj
        return res

    bp_lp = canonicalize_to_bounded_form(model)
    res = solve_lp_bounded(bp_lp.m, bp_lp.n, bp_lp.rows, bp_lp.cols, bp_lp.vals,
                           bp_lp.b, bp_lp.c, bp_lp.lb, bp_lp.ub)
    if res.certified_exact and res.status == FX_OK:
        res.named_x = {v: res.x[i] for i, v in enumerate(bp_lp.orig_var_names)}
        res.objective = bp_lp.sense_sign * (res.objective + bp_lp.obj_shift)
    return res


def solve_mps_file(path: str, mode: str = "auto"):
    return solve_parsed_model(read_mps(path), mode=mode)


def solve_qps_file(path: str, mode: str = "auto"):
    return solve_parsed_model(read_qps(path), mode=mode)


def solve_lp_file(path: str, mode: str = "auto"):
    return solve_parsed_model(read_lp_file(path), mode=mode)


def _bit_spread(values) -> int:
    """Overflow-safe bit-length dynamic-range spread across arbitrary-precision Fractions."""
    lo, hi = None, None
    for v in values:
        if v == 0:
            continue
        f = v if isinstance(v, Fraction) else Fraction(v)
        bl = abs(f.numerator).bit_length() - f.denominator.bit_length()
        if lo is None or bl < lo:
            lo = bl
        if hi is None or bl > hi:
            hi = bl
    return 0 if lo is None else (hi - lo)


def solve_sdpa_file(
    path: str,
    mode: str = "auto",
    *,
    cert_path: Optional[str] = None,
    max_denom: int = 10**8,
    ipm_tol: float = 1e-11,
):
    """
    Read and certify an SDPA sparse (`.dat-s`) or dense (`.dat`) file in exact rational arithmetic.
    Maps SDPA primal/dual cleanly into FacetEx canonical SDP (`C = -F_0, A_i = F_i, b = c`)
    and attaches SDPA-convention fields `sdpa_primal_obj`, `sdpa_dual_obj`, and `sdpa_x` on the result.
    """
    sdpa = read_sdpa(path)
    vals = list(sdpa.b) + [
        v for M in sdpa.C_blocks for row in M for v in row
    ]
    is_multiscale = (mode == "multiscale") or (_bit_spread(vals) > 40)

    if is_multiscale:
        res = solve_sdp_multiscale(
            sdpa.A_blocks, sdpa.b, sdpa.C_blocks,
            model_name=sdpa.name, cert_path=cert_path,
        )
        if not res.certified_exact and mode != "multiscale":
            res = certify_sdp_dual_bound(
                sdpa.A_blocks, sdpa.b, sdpa.C_blocks,
                max_denom=max_denom, ipm_tol=ipm_tol,
                model_name=sdpa.name, cert_path=cert_path,
            )
    else:
        res = certify_sdp_dual_bound(
            sdpa.A_blocks, sdpa.b, sdpa.C_blocks,
            max_denom=max_denom, ipm_tol=ipm_tol,
            model_name=sdpa.name, cert_path=cert_path,
        )
        if not res.certified_exact:
            ms_res = solve_sdp_multiscale(
                sdpa.A_blocks, sdpa.b, sdpa.C_blocks,
                model_name=sdpa.name, cert_path=cert_path,
            )
            if ms_res.certified_exact:
                res = ms_res

    # Attach SDPA-convention objectives & primal vector (x_sdpa = -y_fx, obj_sdpa = -obj_fx)
    fx_d = getattr(res, "dual_bound", None)
    if fx_d is None:
        fx_d = getattr(res, "d_obj", None)
    fx_p = getattr(res, "primal_objective", None)
    if fx_p is None:
        fx_p = getattr(res, "p_obj", None)
    res.sdpa_primal_obj = (-fx_d) if fx_d is not None else None
    res.sdpa_dual_obj = (-fx_p) if fx_p is not None else None
    res.sdpa_x = ([-yi for yi in res.y] if getattr(res, "y", None) is not None else None)
    return res


def solve_cbf_file(
    path: str,
    mode: str = "auto",
    *,
    cert_path: Optional[str] = None,
    cert_gap_tol: float = 1e-7,
    max_denom: int = 10**8,
    ipm_tol: float = 1e-11,
):
    """
    Read and solve/certify a Conic Benchmark Format (`.cbf` / `.cbf.gz`) file in exact Q.
    Automatically dispatches:
      - Pure LP  -> `certify_highs_bounded` / `solve_lp_bounded` (`FacetEx-Cert-v1`)
      - SOCP     -> `solve_socp` / `solve_socp_multiscale` (`FacetEx-SOCP-Cert-v1`, incl. zero-sqrt QR)
      - SDP      -> `certify_sdp_dual_bound` / `solve_sdp_multiscale` (`FacetEx-SDP-Cert-v1`, PSDVAR & PSDCON)
    """
    cbf = read_cbf(path)
    pclass = cbf.problem_class
    if pclass == "unsupported":
        raise NotImplementedError(
            f"CBF file {cbf.name} uses unsupported cone domains (only F, L+, L-, L=, Q, QR, PSDVAR, PSDCON are supported)"
        )
    if mode in ("lp", "socp", "sdp"):
        pclass = mode

    if pclass == "lp":
        bp = canonicalize_cbf_to_lp(cbf)
        if mode == "hybrid":
            res, _ = certify_highs_bounded(bp, cert_path=cert_path, model_name=cbf.name)
        else:
            res = solve_lp_bounded(bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub)
            if cert_path and res.certified_exact:
                cert = build_certificate_dict(
                    bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub, res,
                    sense_sign=bp.sense_sign, obj_shift=bp.obj_shift, model_name=cbf.name,
                )
                export_certificate(cert, cert_path)
        if res.certified_exact and res.status == FX_OK:
            res.named_x = {v: res.x[i] for i, v in enumerate(bp.orig_var_names)}
            res.objective = bp.sense_sign * (res.objective + bp.obj_shift)
        return res

    if pclass == "socp":
        std = canonicalize_cbf_to_socp(cbf)
        spread = _bit_spread(list(std.b) + list(std.c) + list(std.a_vals))
        use_ms = (mode == "multiscale") or (spread > 40 and std.n_lin == 0 and len(std.cone_dims) > 0)

        res = None
        if use_ms and std.n_lin == 0 and len(std.cone_dims) > 0:
            A_dense = [[Fraction(0)] * std.n for _ in range(std.m)]
            for r, col, val in zip(std.a_rows, std.a_cols, std.a_vals):
                A_dense[r][col] += val
            res = solve_socp_multiscale(
                A_dense, std.b, std.c, std.cone_dims,
                core_cert_gap_tol=cert_gap_tol, cert_path=cert_path,
            )
        if res is None or (not res.certified_exact and mode != "multiscale"):
            res = solve_socp(
                std.m, std.n, std.n_lin, std.cone_dims,
                std.a_rows, std.a_cols, std.a_vals, std.b, std.c,
                cert_gap_tol=cert_gap_tol, cert_path=cert_path,
            )
            if not res.certified_exact and std.n_lin == 0 and len(std.cone_dims) > 0 and std.n <= 200:
                A_dense = [[Fraction(0)] * std.n for _ in range(std.m)]
                for r, col, val in zip(std.a_rows, std.a_cols, std.a_vals):
                    A_dense[r][col] += val
                ms_res = solve_socp_multiscale(
                    A_dense, std.b, std.c, std.cone_dims,
                    core_cert_gap_tol=cert_gap_tol, cert_path=cert_path,
                )
                if ms_res.certified_exact:
                    res = ms_res

        if res.certified_exact and getattr(res, "x", None) is not None:
            res.cbf_x = recover_cbf_socp_solution(std, res.x)
            if res.primal_objective is not None:
                res.cbf_objective = std.sense_sign * (res.primal_objective + std.obj_shift)
            if res.dual_objective is not None:
                res.cbf_dual_objective = std.sense_sign * (res.dual_objective + std.obj_shift)
        return res

    # pclass == "sdp"
    csdp = canonicalize_cbf_to_sdp(cbf)
    vals = list(csdp.b) + [v for M in csdp.C_blocks for row in M for v in row]
    use_ms = (mode == "multiscale") or (_bit_spread(vals) > 40)

    if use_ms:
        res = solve_sdp_multiscale(
            csdp.A_blocks, csdp.b, csdp.C_blocks,
            model_name=csdp.name, cert_path=cert_path,
        )
        if not res.certified_exact and mode != "multiscale":
            res = certify_sdp_dual_bound(
                csdp.A_blocks, csdp.b, csdp.C_blocks,
                max_denom=max_denom, ipm_tol=ipm_tol,
                model_name=csdp.name, cert_path=cert_path,
            )
    else:
        res = certify_sdp_dual_bound(
            csdp.A_blocks, csdp.b, csdp.C_blocks,
            max_denom=max_denom, ipm_tol=ipm_tol,
            model_name=csdp.name, cert_path=cert_path,
        )
        if not res.certified_exact:
            ms_res = solve_sdp_multiscale(
                csdp.A_blocks, csdp.b, csdp.C_blocks,
                model_name=csdp.name, cert_path=cert_path,
            )
            if ms_res.certified_exact:
                res = ms_res

    fx_d = getattr(res, "dual_bound", None)
    if fx_d is None:
        fx_d = getattr(res, "d_obj", None)
    fx_p = getattr(res, "primal_objective", None)
    if fx_p is None:
        fx_p = getattr(res, "p_obj", None)

    if csdp.is_lmi_dual:
        if fx_d is not None:
            res.cbf_objective = csdp.sense_sign * (-fx_d + csdp.obj_shift)
        if fx_p is not None:
            res.cbf_dual_objective = csdp.sense_sign * (-fx_p + csdp.obj_shift)
        if getattr(res, "y", None) is not None:
            z = [-yi for yi in res.y]
            x_cbf = list(csdp.lmi_x0)
            for k, zk in enumerate(z):
                if zk != 0:
                    nk = csdp.lmi_null[k]
                    for j in range(len(x_cbf)):
                        x_cbf[j] += zk * nk[j]
            res.cbf_x = x_cbf
    else:
        if fx_p is not None:
            res.cbf_objective = csdp.sense_sign * (fx_p + csdp.obj_shift)
        if fx_d is not None:
            res.cbf_dual_objective = csdp.sense_sign * (fx_d + csdp.obj_shift)
    return res


__all__ = [
    "__version__",
    "PlcpResult",
    "LpResult",
    "IlpResult",
    "QpResult",
    "SocpResult",
    "RobustSocpPortfolioResult",
    "SingleConeSocpResult",
    "SingleConeLpFeasResult",
    "MultiScaleSocpResult",
    "RobustFitResult",
    "BestKResult",
    "ParsedModel",
    "ParsedSDPA",
    "ParsedCBF",
    "StandardFormLP",
    "StandardFormSparseLP",
    "BoundedFormSparseLP",
    "BoundedFormSparseQP",
    "StandardFormSOCP",
    "CanonicalSDP",
    "FX_OK",
    "FX_ERR_INFEASIBLE",
    "FX_ERR_UNBOUNDED",
    "FX_VSTAT_BASIC",
    "FX_VSTAT_AT_LO",
    "FX_VSTAT_AT_UP",
    "FX_VSTAT_FIXED",
    "FX_VSTAT_FREE",
    "solve_plcp",
    "solve_lp",
    "solve_lp_sparse",
    "solve_lp_bounded",
    "solve_ilp_delta",
    "solve_qp_bounded",
    "solve_socp",
    "solve_robust_socp_portfolio",
    "solve_single_cone_socp",
    "certify_single_cone_lp_feasibility",
    "solve_socp_multiscale",
    "baseline_plcp_direct_ipm",
    "baseline_plcp_murty",
    "baseline_plcp_lemke",
    "read_mps",
    "read_qps",
    "read_lp_file",
    "read_sdpa",
    "read_cbf",
    "canonicalize_to_standard_form",
    "canonicalize_to_sparse_standard_form",
    "canonicalize_to_bounded_form",
    "canonicalize_to_bounded_qp",
    "canonicalize_cbf_to_lp",
    "canonicalize_cbf_to_socp",
    "canonicalize_cbf_to_sdp",
    "recover_original_solution",
    "recover_cbf_socp_solution",
    "solve_parsed_model",
    "solve_mps_file",
    "solve_qps_file",
    "solve_lp_file",
    "solve_sdpa_file",
    "solve_cbf_file",
    "certify_highs_bounded",
    "certify_file",
    "linprog_exact",
    "certify_clarabel_qp",
    "certify_highs_qp",
    "quadprog_exact",
    "facetex_solve_problem",
    "facetex_solve_qp",
    "get_cvxpy_solvers",
    "register_cvxpy_solver",
    "fit_robust_l1",
    "fit_quantile_lp",
    "fit_huber_qp",
    "select_best_k_portfolio",
    "compute_problem_sha256",
    "build_certificate_dict",
    "export_certificate",
    "verify_certificate_dict",
    "verify_certificate_file",
    "compute_qp_problem_sha256",
    "build_qp_certificate_dict",
    "verify_qp_certificate_dict",
    "compute_socp_problem_sha256",
    "build_socp_certificate_dict",
    "verify_socp_certificate_dict",
    "compute_sdp_problem_sha256",
    "build_sdp_certificate_dict",
    "verify_sdp_certificate_dict",
    "compute_sos_problem_sha256",
    "build_sos_certificate_dict",
    "verify_sos_certificate_dict",
    "PsdCertResult",
    "SdpCertResult",
    "SosCertResult",
    "MultiScaleSdpResult",
    "certify_psd_ldl",
    "nt_ipm_sdp_f64",
    "certify_sdp_dual_bound",
    "certify_sdp_fr_chain",
    "certify_sos_polynomial",
    "solve_sdp_multiscale",
    "LeanVerifyResult",
    "cert_to_lean_source",
    "export_fxcert_to_lean",
    "verify_lean_module",
]
