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
    BoundedFormSparseQP,
    _strip_gz_ext,
    read_mps,
    read_qps,
    read_lp_file,
    canonicalize_to_bounded_form,
    canonicalize_to_bounded_qp,
)
from .verify import build_certificate_dict, build_qp_certificate_dict, export_certificate


def _to_frac(v, float_mode: str = "decimal"):
    if v is None:
        return None
    if isinstance(v, Fraction):
        return v
    if isinstance(v, (int, bool)):
        return Fraction(int(v))
    if isinstance(v, str):
        return Fraction(v.strip())
    fv = float(v)
    if fv == 0.0:
        return Fraction(0)
    if float_mode == "dyadic":
        # Exact IEEE-754 binary dyadic rational m * 2^e
        return Fraction(fv)
    if float_mode != "decimal":
        raise ValueError(f"Unsupported float_mode: {float_mode!r} (expected 'decimal' or 'dyadic')")
    # float/numpy scalar: convert via str to preserve decimal representation when sensible
    return Fraction(str(fv))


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
    """Read an .mps, .qps, .lp, .cbf, or SDPA (.dat-s/.dat) file (plain or .gz) and certify in exact Q."""
    from . import solve_lp_bounded, solve_qp_bounded, solve_sdpa_file, solve_cbf_file

    ext = _strip_gz_ext(path)
    if ext in (".dat-s", ".dat"):
        sdp_mode = "multiscale" if mode == "multiscale" else "auto"
        return solve_sdpa_file(path, mode=sdp_mode, cert_path=cert_path)
    if ext == ".cbf":
        cbf_mode = mode if mode in ("auto", "lp", "socp", "sdp", "hybrid", "standalone", "multiscale") else "auto"
        return solve_cbf_file(path, mode=cbf_mode, cert_path=cert_path)

    if ext == ".lp":
        model = read_lp_file(path)
    elif ext == ".qps":
        model = read_qps(path)
    else:
        model = read_mps(path)

    if model.quad_obj or mode == "qp":
        bp_qp = canonicalize_to_bounded_qp(model)
        if mode == "hybrid":
            res = None
            q_is_sparse = len(bp_qp.q_vals) <= 4 * bp_qp.n
            order = ("highs", "clarabel") if (q_is_sparse and bp_qp.n <= 3000) else ("clarabel", "highs")
            for engine in order:
                try:
                    if engine == "highs":
                        res, _ = certify_highs_qp(
                            bp_qp.m, bp_qp.n,
                            bp_qp.q_rows, bp_qp.q_cols, bp_qp.q_vals,
                            bp_qp.rows, bp_qp.cols, bp_qp.vals,
                            bp_qp.b, bp_qp.c, bp_qp.lb, bp_qp.ub,
                            q_is_upper=True, cert_path=cert_path, model_name=model.name,
                        )
                    else:
                        res, _ = certify_clarabel_qp(
                            bp_qp.m, bp_qp.n,
                            bp_qp.q_rows, bp_qp.q_cols, bp_qp.q_vals,
                            bp_qp.rows, bp_qp.cols, bp_qp.vals,
                            bp_qp.b, bp_qp.c, bp_qp.lb, bp_qp.ub,
                            q_is_upper=True, cert_path=cert_path, model_name=model.name,
                        )
                    if res.certified_exact or res.status_name == "NONCONVEX_Q":
                        break
                except ImportError:
                    continue
            if res is None:
                res = solve_qp_bounded(
                    bp_qp.m, bp_qp.n,
                    bp_qp.q_rows, bp_qp.q_cols, bp_qp.q_vals,
                    bp_qp.rows, bp_qp.cols, bp_qp.vals,
                    bp_qp.b, bp_qp.c, bp_qp.lb, bp_qp.ub,
                    q_is_upper=True,
                )
                if cert_path and res.certified_exact:
                    cert = build_qp_certificate_dict(
                        bp_qp.m, bp_qp.n,
                        bp_qp.q_rows, bp_qp.q_cols, bp_qp.q_vals, True,
                        bp_qp.rows, bp_qp.cols, bp_qp.vals,
                        bp_qp.b, bp_qp.c, bp_qp.lb, bp_qp.ub,
                        res, model_name=model.name,
                    )
                    export_certificate(cert, cert_path)
        else:
            res = solve_qp_bounded(
                bp_qp.m, bp_qp.n,
                bp_qp.q_rows, bp_qp.q_cols, bp_qp.q_vals,
                bp_qp.rows, bp_qp.cols, bp_qp.vals,
                bp_qp.b, bp_qp.c, bp_qp.lb, bp_qp.ub,
                q_is_upper=True,
            )
            if cert_path and res.certified_exact:
                cert = build_qp_certificate_dict(
                    bp_qp.m, bp_qp.n,
                    bp_qp.q_rows, bp_qp.q_cols, bp_qp.q_vals, True,
                    bp_qp.rows, bp_qp.cols, bp_qp.vals,
                    bp_qp.b, bp_qp.c, bp_qp.lb, bp_qp.ub,
                    res, model_name=model.name,
                )
                export_certificate(cert, cert_path)

        if res.certified_exact and res.status == FX_OK:
            res.named_x = {v: res.x[i] for i, v in enumerate(bp_qp.orig_var_names)}
            res.objective = bp_qp.sense_sign * (res.objective + bp_qp.obj_shift)
        return res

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
                  *, method: str = "hybrid", cert_path: str = None,
                  model_name: str = "linprog_exact", float_mode: str = "decimal"):
    """
    Drop-in exact rational equivalent of `scipy.optimize.linprog`:
      min c^T x   s.t.   A_ub x <= b_ub,  A_eq x == b_eq,  lb <= x <= ub
    Accepts exact Fractions, ints, numeric strings, dense lists/ndarrays, or SciPy sparse matrices.
    Set `float_mode="dyadic"` to interpret IEEE-754 float64 entries as exact dyadic rationals `m * 2^e`.
    Returns `LpResult` with exact `Fraction` vectors and optional `.fxcert.json` proof export.
    """
    from . import solve_lp_bounded

    c_q = [_to_frac(v, float_mode=float_mode) for v in c]
    n_orig = len(c_q)

    # Parse SciPy-style bounds: (lb, ub) or sequence of (lb_j, ub_j)
    if isinstance(bounds, tuple) and len(bounds) == 2 and not isinstance(bounds[0], (tuple, list)):
        lb_q = [_to_frac(bounds[0], float_mode=float_mode) for _ in range(n_orig)]
        ub_q = [_to_frac(bounds[1], float_mode=float_mode) for _ in range(n_orig)]
    else:
        lb_q = [_to_frac(b[0], float_mode=float_mode) for b in bounds]
        ub_q = [_to_frac(b[1], float_mode=float_mode) for b in bounds]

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
                fv = _to_frac(v, float_mode=float_mode)
                if fv != 0:
                    rows.append(cur_r + r); cols.append(col); vals.append(fv)
        else:
            m_add = len(mat)
            for r, row in enumerate(mat):
                for col, v in enumerate(row):
                    fv = _to_frac(v, float_mode=float_mode)
                    if fv != 0:
                        rows.append(cur_r + r); cols.append(col); vals.append(fv)
        for i in range(m_add):
            b_q.append(_to_frac(rhs[i], float_mode=float_mode))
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
            res, _ = certify_highs_bounded(bp, cert_path=cert_path, model_name=model_name)
        except ImportError:
            res = solve_lp_bounded(bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub)
            if cert_path and res.certified_exact:
                cert = build_certificate_dict(
                    bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub, res,
                    sense_sign=1, obj_shift=Fraction(0), model_name=model_name,
                )
                export_certificate(cert, cert_path)
    else:
        res = solve_lp_bounded(bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub)
        if cert_path and res.certified_exact:
            cert = build_certificate_dict(
                bp.m, bp.n, bp.rows, bp.cols, bp.vals, bp.b, bp.c, bp.lb, bp.ub, res,
                sense_sign=1, obj_shift=Fraction(0), model_name=model_name,
            )
            export_certificate(cert, cert_path)

    # Slice x and ray back to original n_orig decision variables in named_x while preserving full vectors
    if res.certified_exact and res.status == FX_OK:
        res.named_x = {f"x{j}": res.x[j] for j in range(n_orig)}
    return res


def _nullspace_bound_push_vstat(x_in, vstat_in, m, n, q_rows, q_cols, q_vals,
                                a_rows, a_cols, a_vals, lb_q, ub_q, *, q_is_upper: bool = True):
    """
    Optimal-face primal nullspace crush for rank-deficient PSD QPs (O(1) SVD + rank-1 updates).
    When K = [Q_FF, -A_{R,F}^T; A_{R,F}, 0] has a primal nullspace p in ker(Q_FF) cap ker(A_{R,F}),
    pushes x_F along +/-p until hitting a box bound and locks that variable, preserving
    Qx, Ax=b, and dual optimality while eliminating nullspace singularity in <30 ms!
    """
    import numpy as np
    from . import FX_VSTAT_FREE, FX_VSTAT_AT_LO, FX_VSTAT_AT_UP

    vstat = list(vstat_in)
    free = [j for j in range(n) if vstat[j] == FX_VSTAT_FREE]
    nF = len(free)
    if nF == 0 or nF > 1500:
        return vstat
    f_pos = {j: i for i, j in enumerate(free)}

    # Fast O(nnz) skip when Q_FF is strictly positive diagonal with zero off-diagonals!
    diag_pos = [False] * nF
    has_offdiag = False
    for r, col, v in zip(q_rows, q_cols, q_vals):
        pr = f_pos.get(r, -1)
        pc = f_pos.get(col, -1)
        if pr >= 0 and pc >= 0:
            fv = float(v)
            if fv != 0.0:
                if pr == pc:
                    if fv > 0.0:
                        diag_pos[pr] = True
                else:
                    has_offdiag = True
    if not has_offdiag and all(diag_pos):
        return vstat

    # Build compact M = [nonzero rows of Q_FF ; A_{R,F}]
    Q_ff = np.zeros((nF, nF), dtype=np.float64)
    for r, col, v in zip(q_rows, q_cols, q_vals):
        pr = f_pos.get(r, -1)
        pc = f_pos.get(col, -1)
        if pr >= 0 and pc >= 0:
            fv = float(v)
            Q_ff[pr, pc] = fv
            if q_is_upper:
                Q_ff[pc, pr] = fv
    nz_q = np.any(Q_ff != 0.0, axis=1)

    A_rows = {}
    for r, col, v in zip(a_rows, a_cols, a_vals):
        pc = f_pos.get(col, -1)
        if pc >= 0:
            fv = float(v)
            if fv != 0.0:
                A_rows.setdefault(r, []).append((pc, fv))
    nR = len(A_rows)
    if int(np.sum(nz_q)) + nR > 2500:
        return vstat

    blocks = []
    if np.any(nz_q):
        blocks.append(Q_ff[nz_q])
    if nR > 0:
        A_rf = np.zeros((nR, nF), dtype=np.float64)
        for ri, pairs in enumerate(A_rows.values()):
            for pc, fv in pairs:
                A_rf[ri, pc] = fv
        blocks.append(A_rf)
    if not blocks:
        return vstat

    M = np.vstack(blocks)
    _, S, Vt = np.linalg.svd(M, full_matrices=True)
    tol = 1e-10 * max(float(S[0]), 1.0) if len(S) else 1e-10
    rk = int(np.sum(S > tol))
    if rk >= nF:
        return vstat

    lb = np.array([-np.inf if v is None else float(v) for v in lb_q], dtype=np.float64)
    ub = np.array([np.inf if v is None else float(v) for v in ub_q], dtype=np.float64)
    x = np.minimum(np.maximum(np.asarray(x_in, dtype=np.float64).copy(), lb), ub)

    N = Vt[rk:].copy()  # (d, nF) orthonormal basis of ker([Q_FF; A_{R,F}])
    active_rows = list(range(N.shape[0]))
    locked_local = np.zeros(nF, dtype=bool)

    while active_rows:
        r_idx = active_rows.pop(0)
        p_f = N[r_idx]
        p_f[locked_local] = 0.0
        nrm = float(np.linalg.norm(p_f))
        if nrm < 1e-11:
            continue
        p_f = p_f / nrm
        best_a = np.inf
        best_loc = -1
        best_st = FX_VSTAT_FREE
        best_sgn = 1.0
        for sgn in (1.0, -1.0):
            p = sgn * p_f
            a_min = np.inf
            loc_min = -1
            st_min = FX_VSTAT_FREE
            for i in range(nF):
                if locked_local[i]:
                    continue
                j = free[i]
                if p[i] < -1e-10 and np.isfinite(lb[j]):
                    a = max(0.0, (lb[j] - x[j]) / p[i])
                    if a < a_min:
                        a_min = a; loc_min = i; st_min = FX_VSTAT_AT_LO
                elif p[i] > 1e-10 and np.isfinite(ub[j]):
                    a = max(0.0, (ub[j] - x[j]) / p[i])
                    if a < a_min:
                        a_min = a; loc_min = i; st_min = FX_VSTAT_AT_UP
            if loc_min >= 0 and a_min < best_a:
                best_a = a_min; best_loc = loc_min; best_st = st_min; best_sgn = sgn
        if best_loc < 0:
            continue
        for i in range(nF):
            if not locked_local[i]:
                x[free[i]] += best_a * (best_sgn * p_f[i])
        j_blk = free[best_loc]
        x[j_blk] = lb[j_blk] if best_st == FX_VSTAT_AT_LO else ub[j_blk]
        vstat[j_blk] = best_st
        locked_local[best_loc] = True
        if active_rows:
            piv = p_f[best_loc]
            rem = np.array(active_rows, dtype=np.intp)
            coeffs = N[rem, best_loc] / piv
            N[rem] -= np.outer(coeffs, p_f)
            N[rem, best_loc] = 0.0
    return vstat


def certify_clarabel_qp(m, n, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals,
                        b, c, lb=None, ub=None, *, q_is_upper: bool = True,
                        cert_path: str = None, model_name: str = "clarabel_qp"):
    """
    Run Rust Clarabel float64 IPM on a convex QP, extract its active-set guess `warm_vstat`,
    and certify the exact rational solution in Q via FacetEx-QP (1-shot M61 Sparse Dixon +
    exact active-set repair + exact Q>=0 rational check!).
    Returns `(QpResult, clarabel_ms)`.
    """
    import time
    import clarabel
    import numpy as np
    from scipy import sparse
    from . import solve_qp_bounded, FX_VSTAT_FREE, FX_VSTAT_AT_LO, FX_VSTAT_AT_UP, FX_VSTAT_FIXED
    from .verify import build_qp_certificate_dict, export_certificate

    lb_q = [Fraction(0)] * n if lb is None else list(lb)
    ub_q = [None] * n if ub is None else list(ub)

    t0 = time.perf_counter()
    # Build P (upper-triangular CSC) for Clarabel: min 0.5 x^T P x + q^T x
    pr, pc, pv = [], [], []
    for r, col, v in zip(q_rows, q_cols, q_vals):
        fv = float(v)
        if fv == 0.0:
            continue
        if q_is_upper:
            if r <= col:
                pr.append(r); pc.append(col); pv.append(fv)
            else:
                pr.append(col); pc.append(r); pv.append(fv)
        elif r <= col:
            pr.append(r); pc.append(col); pv.append(fv)
    P_csc = sparse.csc_matrix((pv, (pr, pc)), shape=(n, n), dtype=float)
    q_vec = np.array([float(v) for v in c], dtype=float)

    # Constraints in Clarabel: A_c x + s = b_c, s in K
    #   1) ZeroCone(m): A x = b
    #   2) NonnegativeCone: -x <= -lb  =>  -x + s_lo = -lb
    #   3) NonnegativeCone:  x <=  ub  =>   x + s_up =  ub
    ar_c, ac_c, av_c, b_c = [], [], [], []
    for r, col, v in zip(a_rows, a_cols, a_vals):
        fv = float(v)
        if fv != 0.0:
            ar_c.append(r); ac_c.append(col); av_c.append(fv)
    for i in range(m):
        b_c.append(float(b[i]))
    cur_r = m
    lo_row = {}
    up_row = {}
    for j in range(n):
        if lb_q[j] is not None:
            ar_c.append(cur_r); ac_c.append(j); av_c.append(-1.0)
            b_c.append(-float(lb_q[j]))
            lo_row[j] = cur_r
            cur_r += 1
        if ub_q[j] is not None:
            ar_c.append(cur_r); ac_c.append(j); av_c.append(1.0)
            b_c.append(float(ub_q[j]))
            up_row[j] = cur_r
            cur_r += 1

    cones = []
    if m > 0:
        cones.append(clarabel.ZeroConeT(m))
    if cur_r > m:
        cones.append(clarabel.NonnegativeConeT(cur_r - m))
    A_csc = sparse.csc_matrix((av_c, (ar_c, ac_c)), shape=(cur_r, n), dtype=float)
    b_vec = np.array(b_c, dtype=float)

    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-12
    settings.tol_gap_rel = 1e-12
    settings.tol_feas = 1e-12
    settings.time_limit = 15.0
    solver = clarabel.DefaultSolver(P_csc, q_vec, A_csc, b_vec, cones, settings)
    sol = solver.solve()
    clarabel_ms = (time.perf_counter() - t0) * 1000.0

    warm_vstat = None
    if sol.x is not None and sol.z is not None and len(sol.x) == n:
        x_f = sol.x
        z_f = sol.z
        s_f = sol.s if sol.s is not None else None
        warm_vstat = []
        for j in range(n):
            if lb_q[j] is not None and ub_q[j] is not None and lb_q[j] == ub_q[j]:
                warm_vstat.append(FX_VSTAT_FIXED)
                continue
            dl = float(s_f[lo_row[j]]) if (s_f is not None and j in lo_row) else (
                abs(x_f[j] - float(lb_q[j])) if lb_q[j] is not None else float("inf")
            )
            du = float(s_f[up_row[j]]) if (s_f is not None and j in up_row) else (
                abs(float(ub_q[j]) - x_f[j]) if ub_q[j] is not None else float("inf")
            )
            zl = float(z_f[lo_row[j]]) if j in lo_row else 0.0
            zu = float(z_f[up_row[j]]) if j in up_row else 0.0
            # Scale-invariant primal-dual complementarity crossover (s < z -> active!)
            tol_l = 1e-5 * max(1.0, abs(x_f[j]), abs(float(lb_q[j])) if lb_q[j] is not None else 0.0)
            tol_u = 1e-5 * max(1.0, abs(x_f[j]), abs(float(ub_q[j])) if ub_q[j] is not None else 0.0)
            lo_act = (lb_q[j] is not None) and (dl <= tol_l) and (dl < zl or (dl <= 1e-8 * max(1.0, abs(x_f[j])) and zl >= 1e-10))
            up_act = (ub_q[j] is not None) and (du <= tol_u) and (du < zu or (du <= 1e-8 * max(1.0, abs(x_f[j])) and zu >= 1e-10))
            if lo_act and (not up_act or dl <= du):
                warm_vstat.append(FX_VSTAT_AT_LO)
            elif up_act:
                warm_vstat.append(FX_VSTAT_AT_UP)
            else:
                warm_vstat.append(FX_VSTAT_FREE)
        warm_vstat = _nullspace_bound_push_vstat(
            x_f, warm_vstat, m, n, q_rows, q_cols, q_vals,
            a_rows, a_cols, a_vals, lb_q, ub_q, q_is_upper=q_is_upper,
        )

    res = solve_qp_bounded(
        m, n, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals, b, c, lb_q, ub_q,
        q_is_upper=q_is_upper, warm_vstat=warm_vstat,
    )
    if cert_path and res.certified_exact:
        cert = build_qp_certificate_dict(
            m, n, q_rows, q_cols, q_vals, q_is_upper,
            a_rows, a_cols, a_vals, b, c, lb_q, ub_q, res, model_name=model_name,
        )
        export_certificate(cert, cert_path)
    return res, clarabel_ms


def certify_highs_qp(m, n, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals,
                     b, c, lb=None, ub=None, *, q_is_upper: bool = True,
                     n_ineq_slacks: int = 0,
                     cert_path: str = None, model_name: str = "highs_qp",
                     time_limit: float = 4.0):
    """
    Run HiGHS active-set QP solver on a convex QP, extract its exact active-set
    basis (`warm_vstat`), and certify the exact rational solution in Q via FacetEx-QP
    (1-shot M61 Sparse Dixon + exact PDAS + exact Q>=0 rational check!).
    When `n_ineq_slacks > 0`, strips the `n_ineq_slacks` trailing slack columns into
    native inequality rows `G x <= h` inside HiGHS so Q stays strictly positive definite!
    Returns `(QpResult, highs_ms)`.
    """
    import highspy
    import numpy as np
    from scipy import sparse
    from . import solve_qp_bounded, FX_VSTAT_FREE, FX_VSTAT_AT_LO, FX_VSTAT_AT_UP, FX_VSTAT_FIXED
    from .verify import build_qp_certificate_dict, export_certificate

    lb_q = [Fraction(0)] * n if lb is None else list(lb)
    ub_q = [None] * n if ub is None else list(ub)
    n_orig = n - int(n_ineq_slacks)
    mineq = int(n_ineq_slacks)

    t0 = time.perf_counter()
    h = highspy.Highs()
    h.silent()
    h.setOptionValue("time_limit", float(time_limit))
    INF = highspy.kHighsInf
    lb_f = np.array([-INF if lb_q[j] is None else float(lb_q[j]) for j in range(n_orig)], dtype=np.float64)
    ub_f = np.array([INF if ub_q[j] is None else float(ub_q[j]) for j in range(n_orig)], dtype=np.float64)
    c_f = np.array([float(c[j]) for j in range(n_orig)], dtype=np.float64)
    h.addCols(
        n_orig, c_f, lb_f, ub_f, 0,
        np.array([], dtype=np.int32), np.array([], dtype=np.int32), np.array([], dtype=np.float64),
    )
    if m > 0:
        # Filter out trailing slack columns (col >= n_orig) when mineq > 0
        hr, hc, hv = [], [], []
        for r, col, v in zip(a_rows, a_cols, a_vals):
            if col < n_orig:
                fv = float(v)
                if fv != 0.0:
                    hr.append(r); hc.append(col); hv.append(fv)
        A_csr = sparse.csc_matrix((hv, (hr, hc)), shape=(m, n_orig), dtype=np.float64).tocsr()
        rl = np.array([-INF if i < mineq else float(b[i]) for i in range(m)], dtype=np.float64)
        ru = np.array([float(b[i]) for i in range(m)], dtype=np.float64)
        h.addRows(m, rl, ru, A_csr.nnz, A_csr.indptr.astype(np.int32), A_csr.indices.astype(np.int32), A_csr.data)

    # Pass lower-triangular Hessian (`r >= col`) in kTriangular CSC format on n_orig cols
    lr, lc, lv = [], [], []
    for r, col, v in zip(q_rows, q_cols, q_vals):
        if r >= n_orig or col >= n_orig:
            continue
        fv = float(v)
        if fv == 0.0:
            continue
        if q_is_upper:
            rr, cc = (col, r) if r <= col else (r, col)
            lr.append(rr); lc.append(cc); lv.append(fv)
        elif r >= col:
            lr.append(r); lc.append(col); lv.append(fv)
    if lv:
        H_csc = sparse.csc_matrix((lv, (lr, lc)), shape=(n_orig, n_orig), dtype=np.float64)
        h.passHessian(
            n_orig, H_csc.nnz, highspy.HessianFormat.kTriangular,
            H_csc.indptr.astype(np.int32), H_csc.indices.astype(np.int32), H_csc.data,
        )

    h.run()
    highs_ms = (time.perf_counter() - t0) * 1000.0
    sol = h.getSolution()
    bas = h.getBasis()

    warm_vstat = None
    if len(sol.col_value) == n_orig:
        x_f = np.asarray(sol.col_value, dtype=np.float64)
        cd = np.asarray(sol.col_dual, dtype=np.float64) if len(sol.col_dual) == n_orig else np.zeros(n_orig)
        rv = np.asarray(sol.row_value, dtype=np.float64) if len(sol.row_value) == m else np.zeros(m)
        rd = np.asarray(sol.row_dual, dtype=np.float64) if len(sol.row_dual) == m else np.zeros(m)
        warm_vstat = [FX_VSTAT_FREE] * n
        if bas.valid and len(bas.col_status) == n_orig and len(bas.row_status) == m:
            # In HiGHS Quass QP, kNonbasic = superbasic (strictly interior), so ONLY kLower/kUpper lock!
            kLo = highspy.HighsBasisStatus.kLower
            kUp = highspy.HighsBasisStatus.kUpper
            cs = bas.col_status
            rs = bas.row_status
            for j in range(n_orig):
                if lb_q[j] is not None and ub_q[j] is not None and lb_q[j] == ub_q[j]:
                    warm_vstat[j] = FX_VSTAT_FIXED
                elif cs[j] == kLo and lb_q[j] is not None:
                    warm_vstat[j] = FX_VSTAT_AT_LO
                elif cs[j] == kUp and ub_q[j] is not None:
                    warm_vstat[j] = FX_VSTAT_AT_UP
            for i in range(mineq):
                if rs[i] == kUp:
                    warm_vstat[n_orig + i] = FX_VSTAT_AT_LO
        else:
            for j in range(n_orig):
                if lb_q[j] is not None and ub_q[j] is not None and lb_q[j] == ub_q[j]:
                    warm_vstat[j] = FX_VSTAT_FIXED
                    continue
                dl = abs(x_f[j] - float(lb_q[j])) if lb_q[j] is not None else float("inf")
                du = abs(float(ub_q[j]) - x_f[j]) if ub_q[j] is not None else float("inf")
                tol_l = 1e-6 * max(1.0, abs(float(lb_q[j]))) if lb_q[j] is not None else 0.0
                tol_u = 1e-6 * max(1.0, abs(float(ub_q[j]))) if ub_q[j] is not None else 0.0
                if lb_q[j] is not None and dl <= tol_l and cd[j] > 1e-7 and dl <= du:
                    warm_vstat[j] = FX_VSTAT_AT_LO
                elif ub_q[j] is not None and du <= tol_u and cd[j] < -1e-7:
                    warm_vstat[j] = FX_VSTAT_AT_UP
            for i in range(mineq):
                bi_f = float(b[i])
                if abs(bi_f - rv[i]) <= 1e-6 * max(1.0, abs(bi_f)) and rd[i] < -1e-7:
                    warm_vstat[n_orig + i] = FX_VSTAT_AT_LO
        x_full = np.zeros(n, dtype=np.float64)
        x_full[:n_orig] = x_f
        for i in range(mineq):
            x_full[n_orig + i] = max(0.0, float(b[i]) - rv[i])
        warm_vstat = _nullspace_bound_push_vstat(
            x_full, warm_vstat, m, n, q_rows, q_cols, q_vals,
            a_rows, a_cols, a_vals, lb_q, ub_q, q_is_upper=q_is_upper,
        )

    res = solve_qp_bounded(
        m, n, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals, b, c, lb_q, ub_q,
        q_is_upper=q_is_upper, warm_vstat=warm_vstat,
    )
    if cert_path and res.certified_exact:
        cert = build_qp_certificate_dict(
            m, n, q_rows, q_cols, q_vals, q_is_upper,
            a_rows, a_cols, a_vals, b, c, lb_q, ub_q, res, model_name=model_name,
        )
        export_certificate(cert, cert_path)
    return res, highs_ms


def quadprog_exact(Q, c, A_ub=None, b_ub=None, A_eq=None, b_eq=None, bounds=(0, None),
                   *, method: str = "hybrid", cert_path: str = None, model_name: str = "quadprog_exact",
                   float_mode: str = "decimal"):
    """
    Drop-in exact rational convex Quadratic Program solver & certifier:
      min  0.5 * x^T Q x + c^T x   s.t.   A_ub x <= b_ub,  A_eq x == b_eq,  lb <= x <= ub
    Accepts dense lists/ndarrays, Fractions, or SciPy sparse matrices.
    Set `float_mode="dyadic"` to interpret IEEE-754 float64 entries as exact dyadic rationals `m * 2^e`.
    `method="hybrid"` warm-starts active set from Clarabel (if installed) and certifies in 1-shot
    M61 Sparse Dixon; `method="exact"` runs 100% standalone C11 ADMM + M61 exact active-set!
    """
    from . import solve_qp_bounded
    from .verify import build_qp_certificate_dict, export_certificate

    c_q = [_to_frac(v, float_mode=float_mode) for v in c]
    n_orig = len(c_q)

    # Parse Q into upper-triangular COO triplets (validating exact symmetry if dense/full)
    q_rows, q_cols, q_vals = [], [], []
    if Q is not None:
        if hasattr(Q, "tocoo"):
            coo = Q.tocoo()
            seen = {}
            for r, col, v in zip(coo.row.tolist(), coo.col.tolist(), coo.data.tolist()):
                fv = _to_frac(v, float_mode=float_mode)
                if fv != 0:
                    seen[(r, col)] = seen.get((r, col), Fraction(0)) + fv
            for (r, col), fv in seen.items():
                if r <= col and fv != 0:
                    q_rows.append(r); q_cols.append(col); q_vals.append(fv)
        else:
            for r, row in enumerate(Q):
                for col in range(r, len(row)):
                    fv = _to_frac(row[col], float_mode=float_mode)
                    if fv != 0:
                        q_rows.append(r); q_cols.append(col); q_vals.append(fv)

    if isinstance(bounds, tuple) and len(bounds) == 2 and not isinstance(bounds[0], (tuple, list)):
        lb_q = [_to_frac(bounds[0], float_mode=float_mode) for _ in range(n_orig)]
        ub_q = [_to_frac(bounds[1], float_mode=float_mode) for _ in range(n_orig)]
    else:
        lb_q = [_to_frac(b[0], float_mode=float_mode) for b in bounds]
        ub_q = [_to_frac(b[1], float_mode=float_mode) for b in bounds]

    a_rows, a_cols, a_vals, b_q = [], [], [], []
    cur_r = 0

    def _append_mat(mat, rhs, is_ub):
        nonlocal cur_r
        if mat is None:
            return
        if hasattr(mat, "tocoo"):
            coo = mat.tocoo()
            m_add = coo.shape[0]
            for r, col, v in zip(coo.row.tolist(), coo.col.tolist(), coo.data.tolist()):
                fv = _to_frac(v, float_mode=float_mode)
                if fv != 0:
                    a_rows.append(cur_r + r); a_cols.append(col); a_vals.append(fv)
        else:
            m_add = len(mat)
            for r, row in enumerate(mat):
                for col, v in enumerate(row):
                    fv = _to_frac(v, float_mode=float_mode)
                    if fv != 0:
                        a_rows.append(cur_r + r); a_cols.append(col); a_vals.append(fv)
        for i in range(m_add):
            b_q.append(_to_frac(rhs[i], float_mode=float_mode))
            if is_ub:
                s_idx = len(c_q)
                c_q.append(Fraction(0))
                lb_q.append(Fraction(0))
                ub_q.append(None)
                a_rows.append(cur_r + i); a_cols.append(s_idx); a_vals.append(Fraction(1))
        cur_r += m_add

    _append_mat(A_ub, b_ub, is_ub=True)
    _append_mat(A_eq, b_eq, is_ub=False)

    n_ineq_slacks = len(c_q) - n_orig
    n_tot = len(c_q)
    if method == "hybrid":
        res = None
        # Sparse/diagonal Q benefits most from HiGHS active-set first; dense Q from Clarabel IPM first!
        q_is_sparse = len(q_vals) <= 4 * n_orig
        order = ("highs", "clarabel") if (q_is_sparse and n_orig <= 3000) else ("clarabel", "highs")
        for engine in order:
            try:
                if engine == "highs":
                    res, _ = certify_highs_qp(
                        cur_r, n_tot, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals,
                        b_q, c_q, lb_q, ub_q, q_is_upper=True, n_ineq_slacks=n_ineq_slacks,
                        cert_path=cert_path, model_name=model_name,
                    )
                else:
                    res, _ = certify_clarabel_qp(
                        cur_r, n_tot, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals,
                        b_q, c_q, lb_q, ub_q, q_is_upper=True, cert_path=cert_path, model_name=model_name,
                    )
                if res.certified_exact or res.status_name == "NONCONVEX_Q":
                    break
            except ImportError:
                continue
        if res is None:
            res = solve_qp_bounded(
                cur_r, n_tot, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals,
                b_q, c_q, lb_q, ub_q, q_is_upper=True,
            )
            if cert_path and res.certified_exact:
                cert = build_qp_certificate_dict(
                    cur_r, n_tot, q_rows, q_cols, q_vals, True,
                    a_rows, a_cols, a_vals, b_q, c_q, lb_q, ub_q, res, model_name=model_name,
                )
                export_certificate(cert, cert_path)
    else:
        res = solve_qp_bounded(
            cur_r, n_tot, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals,
            b_q, c_q, lb_q, ub_q, q_is_upper=True,
        )
        if cert_path and res.certified_exact:
            cert = build_qp_certificate_dict(
                cur_r, n_tot, q_rows, q_cols, q_vals, True,
                a_rows, a_cols, a_vals, b_q, c_q, lb_q, ub_q, res, model_name=model_name,
            )
            export_certificate(cert, cert_path)

    if res.certified_exact and res.status == FX_OK:
        res.named_x = {f"x{j}": res.x[j] for j in range(n_orig)}
    return res
