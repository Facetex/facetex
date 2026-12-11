"""
FacetEx — Unified C11+GMP Hybrid Exact Facial-Reduction Solver.

Public API:
  - solve_plcp(M, q, ...)       : Engine 1 — Exact q-independent P-Matrix LCP & USO
  - solve_lp(A, b, c)           : Engine 2 — Exact multi-scale rational LP
  - solve_ilp_delta(A, b, c)    : Engine 3 — Exact large-RHS Delta-modular ILP
  - solve_mps_file(path, ...)   : Read & solve standard MPS/QPS file in exact Q
  - solve_lp_file(path, ...)    : Read & solve CPLEX .lp file in exact Q
  - read_mps, read_qps, read_lp_file, canonicalize_to_standard_form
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
    pack_flat_matrix,
    pack_vec,
    pack_opt_vec,
    unpack_q_array,
)
from .io_formats import (
    ParsedModel,
    StandardFormLP,
    StandardFormSparseLP,
    BoundedFormSparseLP,
    read_mps,
    read_qps,
    read_lp_file,
    canonicalize_to_standard_form,
    canonicalize_to_sparse_standard_form,
    canonicalize_to_bounded_form,
    recover_original_solution,
)

from .verify import (
    compute_problem_sha256,
    build_certificate_dict,
    export_certificate,
    verify_certificate_dict,
    verify_certificate_file,
)
from .adapters import (
    certify_highs_bounded,
    certify_file,
    linprog_exact,
)

__version__ = "2.0.1"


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
        if model.quad_obj and not model.row_names:
            mode = "plcp"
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


__all__ = [
    "__version__",
    "PlcpResult",
    "LpResult",
    "IlpResult",
    "ParsedModel",
    "StandardFormLP",
    "StandardFormSparseLP",
    "BoundedFormSparseLP",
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
    "baseline_plcp_direct_ipm",
    "baseline_plcp_murty",
    "baseline_plcp_lemke",
    "read_mps",
    "read_qps",
    "read_lp_file",
    "canonicalize_to_standard_form",
    "canonicalize_to_sparse_standard_form",
    "canonicalize_to_bounded_form",
    "recover_original_solution",
    "solve_parsed_model",
    "solve_mps_file",
    "solve_qps_file",
    "solve_lp_file",
    "certify_highs_bounded",
    "certify_file",
    "linprog_exact",
    "compute_problem_sha256",
    "build_certificate_dict",
    "export_certificate",
    "verify_certificate_dict",
    "verify_certificate_file",
]
