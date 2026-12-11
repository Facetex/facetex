"""
Drop-in Commercial Ecosystem Adapters for FacetEx v2.0:
  - `certify_highs_bounded`: ~4% overhead exact Q certification on top of HiGHS float64 basis
  - `certify_file`: 1-line MPS / QPS / LP exact solve + optional `.fxcert.json` proof export
  - `linprog_exact`: drop-in exact rational equivalent of `scipy.optimize.linprog`
"""
from fractions import Fraction
import time

from ._core import (
    FX_OK,
    FX_VSTAT_BASIC,
    FX_VSTAT_AT_LO,
    FX_VSTAT_AT_UP,
    FX_VSTAT_FIXED,
    FX_VSTAT_FREE,
)
from .io_formats import (
    BoundedFormSparseLP,
    read_mps,
    read_qps,
    read_lp_file,
    canonicalize_to_bounded_form,
)
from .verify import build_certificate_dict, export_certificate


def _to_frac(v):
    if v is None:
        return None
    if isinstance(v, Fraction):
        return v
    if isinstance(v, int):
        return Fraction(v)
    if isinstance(v, str):
        return Fraction(v.strip())
    # float/numpy scalar: convert via repr/str to preserve exact decimal representation when sensible
    return Fraction(str(float(v)))


def certify_highs_bounded(bp: BoundedFormSparseLP, *, cert_path: str = None, model_name: str = "unnamed"):
    """
    Hybrid Exact Certification (`HiGHS float64 basis` -> `FacetEx 61-bit M61 Sparse Dixon`):
    Solves the native bounded LP with HiGHS, extracts the basis and bound statuses (kBasic/kLower/kUpper),
    and certifies OPTIMAL / INFEASIBLE (Farkas) / UNBOUNDED (Ray) in exact GMP rational arithmetic!
    Returns `(LpResult, highs_ms)`.
    """
    import highspy
    import numpy as np
    import scipy.sparse as sp_lib
    from . import solve_lp_bounded

    h = highspy.Highs()
    h.silent()
    INF = highspy.kHighsInf
    lb_f = np.array([-INF if v is None else float(v) for v in bp.lb], dtype=np.float64)
    ub_f = np.array([INF if v is None else float(v) for v in bp.ub], dtype=np.float64)
    c_f = np.array([float(v) for v in bp.c], dtype=np.float64)
    b_f = np.array([float(v) for v in bp.b], dtype=np.float64)
    csc = sp_lib.csc_matrix(([float(v) for v in bp.vals], (bp.rows, bp.cols)), shape=(bp.m, bp.n))
    csr = csc.tocsr()

    t0 = time.perf_counter()
    h.addCols(bp.n, c_f, lb_f, ub_f, 0,
              np.array([], dtype=np.int32), np.array([], dtype=np.int32), np.array([]))
    h.addRows(bp.m, b_f, b_f, csr.nnz, csr.indptr.astype(np.int32), csr.indices.astype(np.int32), csr.data)
    h.run()
    bas = h.getBasis()
    if not bas.valid:
        # Presolve terminated early (e.g. infeasible/unbounded); re-run without presolve for terminal basis
        h.setOptionValue("presolve", "off")
        h.run()
        bas = h.getBasis()
    highs_ms = (time.perf_counter() - t0) * 1000.0

    warm_B = None
    warm_vstat = None
    if bas.valid:
        B_cols = []
        vstat = []
        for j, st in enumerate(bas.col_status):
            if st == highspy.HighsBasisStatus.kBasic:
                B_cols.append(j)
                vstat.append(FX_VSTAT_BASIC)
            elif st == highspy.HighsBasisStatus.kUpper:
                vstat.append(FX_VSTAT_AT_UP if bp.ub[j] is not None else FX_VSTAT_AT_LO)
            elif st == highspy.HighsBasisStatus.kLower:
                if bp.lb[j] is not None and bp.ub[j] is not None and bp.lb[j] == bp.ub[j]:
                    vstat.append(FX_VSTAT_FIXED)
                elif bp.lb[j] is not None:
                    vstat.append(FX_VSTAT_AT_LO)
                elif bp.ub[j] is not None:
                    vstat.append(FX_VSTAT_AT_UP)
                else:
                    vstat.append(FX_VSTAT_FREE)
            else:
                if bp.lb[j] is None and bp.ub[j] is None:
                    vstat.append(FX_VSTAT_FREE)
                elif bp.lb[j] is not None:
                    vstat.append(FX_VSTAT_AT_LO)
                else:
                    vstat.append(FX_VSTAT_AT_UP)
        warm_B = B_cols[:bp.m] + [-1] * max(0, bp.m - len(B_cols))
        warm_vstat = vstat

    res = solve_lp_bounded(
        bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub,
        warm_basis=warm_B, warm_vstat=warm_vstat,
    )
    if cert_path and res.certified_exact:
        cert = build_certificate_dict(
            bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub, res,
            sense_sign=bp.sense_sign, obj_shift=bp.obj_shift, model_name=model_name,
        )
        export_certificate(cert, cert_path)
    return res, highs_ms


def certify_file(path: str, *, mode: str = "hybrid", cert_path: str = None):
    """Read an .mps, .qps, or .lp file and certify its exact rational LP solution + optional proof export."""
    import os
    from . import solve_lp_bounded

    ext = os.path.splitext(path)[1].lower()
    if ext == ".lp":
        model = read_lp_file(path)
    elif ext == ".qps":
        model = read_qps(path)
    else:
        model = read_mps(path)

    bp = canonicalize_to_bounded_form(model)
    if mode == "hybrid":
        res, _ = certify_highs_bounded(bp, cert_path=cert_path, model_name=model.name)
    else:
        res = solve_lp_bounded(bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub)
        if cert_path and res.certified_exact:
            cert = build_certificate_dict(
                bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub, res,
                sense_sign=bp.sense_sign, obj_shift=bp.obj_shift, model_name=model.name,
            )
            export_certificate(cert, cert_path)

    if res.certified_exact and res.status == FX_OK:
        res.named_x = {v: res.x[i] for i, v in enumerate(bp.orig_var_names)}
        res.objective = bp.sense_sign * (res.objective + bp.obj_shift)
    return res


def linprog_exact(c, A_ub=None, b_ub=None, A_eq=None, b_eq=None, bounds=(0, None),
                  *, method: str = "hybrid", cert_path: str = None):
    """
    Drop-in exact rational equivalent of `scipy.optimize.linprog`:
      min c^T x   s.t.   A_ub x <= b_ub,  A_eq x == b_eq,  lb <= x <= ub
    Accepts exact Fractions, ints, numeric strings, dense lists/ndarrays, or SciPy sparse matrices.
    Returns `LpResult` with exact `Fraction` vectors and optional `.fxcert.json` proof export.
    """
    from . import solve_lp_bounded

    c_q = [_to_frac(v) for v in c]
    n_orig = len(c_q)

    # Parse SciPy-style bounds: (lb, ub) or sequence of (lb_j, ub_j)
    if isinstance(bounds, tuple) and len(bounds) == 2 and not isinstance(bounds[0], (tuple, list)):
        lb_q = [_to_frac(bounds[0]) for _ in range(n_orig)]
        ub_q = [_to_frac(bounds[1]) for _ in range(n_orig)]
    else:
        lb_q = [_to_frac(b[0]) for b in bounds]
        ub_q = [_to_frac(b[1]) for b in bounds]

    rows, cols, vals, b_q = [], [], [], []
    cur_r = 0

    def _append_matrix(mat, rhs, is_ub):
        nonlocal cur_r
        if mat is None:
            return
        if hasattr(mat, "tocoo"):
            coo = mat.tocoo()
            m_add = coo.shape[0]
            for r, col, v in zip(coo.row.tolist(), coo.col.tolist(), coo.data.tolist()):
                fv = _to_frac(v)
                if fv != 0:
                    rows.append(cur_r + r); cols.append(col); vals.append(fv)
        else:
            m_add = len(mat)
            for r, row in enumerate(mat):
                for col, v in enumerate(row):
                    fv = _to_frac(v)
                    if fv != 0:
                        rows.append(cur_r + r); cols.append(col); vals.append(fv)
        for i in range(m_add):
            b_q.append(_to_frac(rhs[i]))
            if is_ub:
                s_idx = len(c_q)
                c_q.append(Fraction(0))
                lb_q.append(Fraction(0))
                ub_q.append(None)
                rows.append(cur_r + i); cols.append(s_idx); vals.append(Fraction(1))
        cur_r += m_add

    _append_matrix(A_ub, b_ub, is_ub=True)
    _append_matrix(A_eq, b_eq, is_ub=False)

    bp = BoundedFormSparseLP(
        m=cur_r, n=len(c_q), rows=rows, cols=cols, vals=vals,
        b=b_q, c=c_q, lb=lb_q, ub=ub_q, sense_sign=1, obj_shift=Fraction(0),
        var_names=[f"x{j}" for j in range(len(c_q))],
        orig_var_names=[f"x{j}" for j in range(n_orig)],
    )

    if method == "hybrid":
        try:
            res, _ = certify_highs_bounded(bp, cert_path=cert_path, model_name="linprog_exact")
        except ImportError:
            res = solve_lp_bounded(bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub)
    else:
        res = solve_lp_bounded(bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub)
        if cert_path and res.certified_exact:
            cert = build_certificate_dict(
                bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub, res,
                sense_sign=1, obj_shift=Fraction(0), model_name="linprog_exact",
            )
            export_certificate(cert, cert_path)

    # Slice x and ray back to original n_orig decision variables in named_x while preserving full vectors
    if res.certified_exact and res.status == FX_OK:
        res.named_x = {f"x{j}": res.x[j] for j in range(n_orig)}
    return res
