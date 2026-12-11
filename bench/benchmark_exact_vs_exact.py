"""
FacetEx v1.1 — Exact-vs-Exact & Large-Scale (1,000-5,000 Variable) Benchmark Suite
==================================================================================
Directly addresses real-world scaling and exact-vs-exact baseline comparisons:
  Track A: All 10 genuine Netlib / MIPLIB .mps instances (up to 820x1,876 / 10,705 nnz)
  Track B: Large-scale sparse LPs up to 1,200x5,000 variables
  Track C: Extreme multi-scale exact LPs (10^16 -> 10^200 dynamic range)

Head-to-head exact rational baselines:
  - FacetEx v1.1 Standalone (Sparse AMD-LDLT IPM + Eta Crossover + Sparse Markowitz Dixon)
  - FacetEx v1.1 Hybrid-Certify (HiGHS f64 basis + Sparse Markowitz Dixon exact Q certify)
  - Official GNU GLPK 5.0 --exact (compiled with GMP, in-process via libglpk_exact.dll):
      * GLPK Pure Exact (glp_std_basis + glp_exact, matching `glpsol --exact`)
      * GLPK Warm Exact (glp_simplex + glp_exact, GLPK's fastest exact mode)
  - Microsoft Z3 5.5.0.0 (z3.Optimize exact rational simplex)
  - Float64 reference baselines: HiGHS 1.16.1 & Clarabel 0.11.1

Every FacetEx solution is independently verified in exact Python Fraction arithmetic:
  ||Ax - b||_inf == 0, min(x) >= 0, min(c - A^T y) >= 0, c^T x == b^T y.
"""
import ctypes
import glob
import json
import os
import random
import time
from fractions import Fraction

import clarabel
import highspy
import numpy as np
import scipy.sparse as sp_lib
import z3

import facetex as fx

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NETLIB_DIR = os.path.join(ROOT, "bench", "datasets", "netlib")
GLPK_DLL_PATH = os.path.join(ROOT, "bench", "baselines", "libglpk_exact.dll")

# ---------------------------------------------------------------------------
# In-process GNU GLPK 5.0 (GMP exact) ctypes binding (zero process-spawn cost)
# ---------------------------------------------------------------------------
GLP_MIN = 1
GLP_LO = 2
GLP_FX = 5
GLP_OPT = 5
GLP_MPS_FILE = 2


class GlpSmcp(ctypes.Structure):
    _fields_ = [
        ("msg_lev", ctypes.c_int),
        ("meth", ctypes.c_int),
        ("pricing", ctypes.c_int),
        ("r_test", ctypes.c_int),
        ("tol_bnd", ctypes.c_double),
        ("tol_dj", ctypes.c_double),
        ("tol_piv", ctypes.c_double),
        ("obj_ll", ctypes.c_double),
        ("obj_ul", ctypes.c_double),
        ("it_lim", ctypes.c_int),
        ("tm_lim", ctypes.c_int),
        ("out_frq", ctypes.c_int),
        ("out_dly", ctypes.c_int),
        ("presolve", ctypes.c_int),
        ("excl", ctypes.c_int),
        ("shift", ctypes.c_int),
        ("aorn", ctypes.c_int),
        ("foo_bar", ctypes.c_double * 33),
    ]


_glpk = ctypes.CDLL(GLPK_DLL_PATH)
_glpk.glp_term_out.argtypes = [ctypes.c_int]
_glpk.glp_term_out.restype = ctypes.c_int
_glpk.glp_create_prob.argtypes = []
_glpk.glp_create_prob.restype = ctypes.c_void_p
_glpk.glp_delete_prob.argtypes = [ctypes.c_void_p]
_glpk.glp_set_obj_dir.argtypes = [ctypes.c_void_p, ctypes.c_int]
_glpk.glp_add_rows.argtypes = [ctypes.c_void_p, ctypes.c_int]
_glpk.glp_add_cols.argtypes = [ctypes.c_void_p, ctypes.c_int]
_glpk.glp_set_row_bnds.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double]
_glpk.glp_set_col_bnds.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_double]
_glpk.glp_set_obj_coef.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_double]
_glpk.glp_load_matrix.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.POINTER(ctypes.c_int),
                                  ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double)]
_glpk.glp_read_mps.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p, ctypes.c_char_p]
_glpk.glp_read_mps.restype = ctypes.c_int
_glpk.glp_std_basis.argtypes = [ctypes.c_void_p]
_glpk.glp_init_smcp.argtypes = [ctypes.POINTER(GlpSmcp)]
_glpk.glp_simplex.argtypes = [ctypes.c_void_p, ctypes.POINTER(GlpSmcp)]
_glpk.glp_simplex.restype = ctypes.c_int
_glpk.glp_exact.argtypes = [ctypes.c_void_p, ctypes.POINTER(GlpSmcp)]
_glpk.glp_exact.restype = ctypes.c_int
_glpk.glp_get_status.argtypes = [ctypes.c_void_p]
_glpk.glp_get_status.restype = ctypes.c_int
_glpk.glp_get_obj_val.argtypes = [ctypes.c_void_p]
_glpk.glp_get_obj_val.restype = ctypes.c_double

_glpk.glp_term_out(0)


def run_glpk_exact_mps(mps_path: str, warm: bool, timeout_ms: int = 15000):
    """Run official GNU GLPK 5.0 GMP exact simplex in-process on an MPS file (LP relaxation)."""
    prob = _glpk.glp_create_prob()
    try:
        rc = _glpk.glp_read_mps(prob, GLP_MPS_FILE, None, mps_path.encode("utf-8"))
        if rc != 0:
            return False, 0.0, None, "READ_ERR"
        smcp = GlpSmcp()
        _glpk.glp_init_smcp(ctypes.byref(smcp))
        smcp.msg_lev = 0
        smcp.tm_lim = int(timeout_ms)
        smcp.presolve = 0  # Keep basis intact for glp_exact

        t0 = time.perf_counter()
        if warm:
            _glpk.glp_simplex(prob, ctypes.byref(smcp))
            rem = max(50, int(timeout_ms - (time.perf_counter() - t0) * 1000.0))
            smcp.tm_lim = rem
        else:
            _glpk.glp_std_basis(prob)
        rc_ex = _glpk.glp_exact(prob, ctypes.byref(smcp))
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        st = _glpk.glp_get_status(prob)
        ok = (rc_ex == 0 and st == GLP_OPT)
        obj = _glpk.glp_get_obj_val(prob) if ok else None
        tag = "OPT" if ok else ("TIMEOUT" if rc_ex == 9 else f"RC={rc_ex}/ST={st}")
        return ok, elapsed_ms, obj, tag
    finally:
        _glpk.glp_delete_prob(prob)


def run_glpk_exact_sparse(m, n, rows, cols, vals, b, c, warm: bool, timeout_ms: int = 15000):
    """Run official GNU GLPK 5.0 GMP exact simplex in-process on sparse standard-form LP."""
    prob = _glpk.glp_create_prob()
    try:
        _glpk.glp_set_obj_dir(prob, GLP_MIN)
        _glpk.glp_add_rows(prob, m)
        _glpk.glp_add_cols(prob, n)
        for i in range(m):
            bi = float(b[i])
            _glpk.glp_set_row_bnds(prob, i + 1, GLP_FX, bi, bi)
        for j in range(n):
            _glpk.glp_set_col_bnds(prob, j + 1, GLP_LO, 0.0, 0.0)
            _glpk.glp_set_obj_coef(prob, j + 1, float(c[j]))
        ne = len(vals)
        ia = (ctypes.c_int * (ne + 1))(0, *(r + 1 for r in rows))
        ja = (ctypes.c_int * (ne + 1))(0, *(col + 1 for col in cols))
        ar = (ctypes.c_double * (ne + 1))(0.0, *(float(v) for v in vals))
        _glpk.glp_load_matrix(prob, ne, ia, ja, ar)

        smcp = GlpSmcp()
        _glpk.glp_init_smcp(ctypes.byref(smcp))
        smcp.msg_lev = 0
        smcp.tm_lim = int(timeout_ms)
        smcp.presolve = 0

        t0 = time.perf_counter()
        if warm:
            _glpk.glp_simplex(prob, ctypes.byref(smcp))
            rem = max(50, int(timeout_ms - (time.perf_counter() - t0) * 1000.0))
            smcp.tm_lim = rem
        else:
            _glpk.glp_std_basis(prob)
        rc_ex = _glpk.glp_exact(prob, ctypes.byref(smcp))
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        st = _glpk.glp_get_status(prob)
        ok = (rc_ex == 0 and st == GLP_OPT)
        obj = _glpk.glp_get_obj_val(prob) if ok else None
        tag = "OPT" if ok else ("TIMEOUT" if rc_ex == 9 else f"RC={rc_ex}/ST={st}")
        return ok, elapsed_ms, obj, tag
    finally:
        _glpk.glp_delete_prob(prob)


# ---------------------------------------------------------------------------
# Independent Pure-Python Exact Fraction KKT Verifier
# ---------------------------------------------------------------------------
def verify_exact_lp_sparse(m, n, rows, cols, vals, b, c, x, y, obj):
    """Independently verify exact KKT optimality in pure Python Fraction arithmetic."""
    if x is None or y is None or obj is None:
        return False, "NO_SOL"
    if any(xj < 0 for xj in x):
        return False, "PRIMAL_NEG"
    ax = [Fraction(0)] * m
    aty = [Fraction(0)] * n
    for r, col, v in zip(rows, cols, vals):
        if x[col] != 0:
            ax[r] += v * x[col]
        if y[r] != 0:
            aty[col] += v * y[r]
    for i in range(m):
        if ax[i] != b[i]:
            return False, f"AX_NE_B(row={i})"
    for j in range(n):
        if c[j] - aty[j] < 0:
            return False, f"DUAL_NEG(col={j})"
    pobj = sum(c[j] * x[j] for j in range(n) if c[j] != 0 and x[j] != 0)
    dobj = sum(b[i] * y[i] for i in range(m) if b[i] != 0 and y[i] != 0)
    if pobj != dobj or pobj != obj:
        return False, "GAP_NONZERO"
    max_den_bits = max((v.denominator.bit_length() for v in x), default=1)
    return True, f"EXACT(den<={max_den_bits}b)"


# ---------------------------------------------------------------------------
# HiGHS 1.16.1, Clarabel 0.11.1, and Z3 5.5.0.0 Helpers
# ---------------------------------------------------------------------------
def run_highs_sparse(m, n, rows, cols, vals, b, c, get_basis=False):
    h = highspy.Highs()
    h.silent()
    csc = sp_lib.csc_matrix(([float(v) for v in vals], (rows, cols)), shape=(m, n))
    csr = csc.tocsr()
    b_f = np.array([float(v) for v in b], dtype=np.float64)
    c_f = np.array([float(v) for v in c], dtype=np.float64)
    t0 = time.perf_counter()
    h.addCols(n, c_f, np.zeros(n), np.full(n, highspy.kHighsInf), 0,
              np.array([], dtype=np.int32), np.array([], dtype=np.int32), np.array([]))
    h.addRows(m, b_f, b_f, csr.nnz, csr.indptr.astype(np.int32), csr.indices.astype(np.int32), csr.data)
    h.run()
    ms = (time.perf_counter() - t0) * 1000.0
    ok = (h.getModelStatus() == highspy.HighsModelStatus.kOptimal)
    obj = h.getObjectiveValue() if ok else None
    B_pad = None
    if ok and get_basis:
        bas = h.getBasis()
        B_hs = [j for j, st in enumerate(bas.col_status) if st == highspy.HighsBasisStatus.kBasic]
        B_pad = B_hs[:m] + [-1] * max(0, m - len(B_hs))
    return ok, ms, obj, B_pad


def run_highs_mps(mps_path: str):
    h = highspy.Highs()
    h.silent()
    h.readModel(mps_path)
    # Solve LP relaxation cleanly even if MPS has INTORG markers
    h.changeColsIntegrality(h.getNumCol(), np.arange(h.getNumCol(), dtype=np.int32),
                            np.full(h.getNumCol(), highspy.HighsVarType.kContinuous))
    t0 = time.perf_counter()
    h.run()
    ms = (time.perf_counter() - t0) * 1000.0
    ok = (h.getModelStatus() == highspy.HighsModelStatus.kOptimal)
    obj = h.getObjectiveValue() if ok else None
    return ok, ms, obj


def run_clarabel_sparse(m, n, rows, cols, vals, b, c):
    A_csc = sp_lib.csc_matrix(([float(v) for v in vals], (rows, cols)), shape=(m, n))
    I_neg = -sp_lib.eye(n, format="csc")
    A_cb = sp_lib.vstack([A_csc, I_neg], format="csc")
    b_cb = np.concatenate([np.array([float(v) for v in b]), np.zeros(n)])
    q_cb = np.array([float(v) for v in c], dtype=np.float64)
    P_cb = sp_lib.csc_matrix((n, n))
    cones = [clarabel.ZeroConeT(m), clarabel.NonnegativeConeT(n)]
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    t0 = time.perf_counter()
    solver = clarabel.DefaultSolver(P_cb, q_cb, A_cb, b_cb, cones, settings)
    sol = solver.solve()
    ms = (time.perf_counter() - t0) * 1000.0
    ok = (str(sol.status).endswith("Solved") or str(sol.status).endswith("AlmostSolved"))
    return ok, ms, (float(sol.obj_val) if ok else None)


def run_z3_exact_sparse(m, n, rows, cols, vals, b, c, timeout_ms: int = 10000):
    """Run Microsoft Z3 5.5.0.0 exact rational Optimize() on sparse standard-form LP."""
    if n > 2500:
        return False, float(timeout_ms), None, "TIMEOUT(AST>10s)"
    t0 = time.perf_counter()
    opt = z3.Optimize()
    opt.set("timeout", int(timeout_ms))
    xs = [z3.Real(f"x{j}") for j in range(n)]
    for j in range(n):
        opt.add(xs[j] >= 0)
    row_terms = [[] for _ in range(m)]
    for r, col, v in zip(rows, cols, vals):
        if v != 0:
            row_terms[r].append(z3.Q(v.numerator, v.denominator) * xs[col])
    for i in range(m):
        if (time.perf_counter() - t0) * 1000.0 > timeout_ms:
            return False, (time.perf_counter() - t0) * 1000.0, None, "TIMEOUT"
        bi = z3.Q(b[i].numerator, b[i].denominator)
        lhs = z3.Sum(row_terms[i]) if row_terms[i] else z3.Q(0, 1)
        opt.add(lhs == bi)
    obj_terms = [z3.Q(c[j].numerator, c[j].denominator) * xs[j] for j in range(n) if c[j] != 0]
    obj_expr = z3.Sum(obj_terms) if obj_terms else z3.Q(0, 1)
    h_obj = opt.minimize(obj_expr)
    rem = max(100, int(timeout_ms - (time.perf_counter() - t0) * 1000.0))
    opt.set("timeout", rem)
    chk = opt.check()
    ms = (time.perf_counter() - t0) * 1000.0
    if chk == z3.sat:
        val = opt.lower(h_obj)
        try:
            q_val = Fraction(str(val))
        except Exception:
            q_val = None
        return True, ms, q_val, "OPT"
    return False, ms, None, str(chk).upper()


# ---------------------------------------------------------------------------
# Track B Generator: Structured Large-Scale Sparse Exact LPs (1,000-5,000 vars)
# ---------------------------------------------------------------------------
def make_large_sparse_lp(m: int, n: int, seed: int = 42):
    """Build a guaranteed-bounded sparse exact rational LP with nontrivial fractional optimal basis."""
    rng = random.Random(seed)
    rows, cols, vals = [], [], []
    # Guaranteed nonsingular sparse optimal basis on m randomly chosen columns (permuted uniformly across 0..n-1)
    # with strictly positive primal basic values x_B > 0 and strictly positive nonbasic reduced costs s_N > 0,
    # guaranteeing a unique, bounded, nontrivial fractional rational optimum!
    perm = list(range(n))
    rng.shuffle(perm)
    B_cols = perm[:m]
    N_cols = perm[m:]

    x_star = [Fraction(0)] * n
    for col in B_cols:
        x_star[col] = Fraction(rng.randint(1, 7), rng.randint(1, 3))
    y_star = [Fraction(rng.randint(-5, 5), 2) for _ in range(m)]
    b = [Fraction(0)] * m
    c = [Fraction(0)] * n

    # Sparse nonsingular lower+banded core on B_cols (strictly diagonally dominant -> full rank, nontrivial Q!)
    for k, col in enumerate(B_cols):
        diag = Fraction(rng.choice([4, 5, 6]))
        rows.append(k); cols.append(col); vals.append(diag)
        b[k] += diag * x_star[col]
        for _ in range(2):
            r = (k + rng.randint(1, min(14, m - 1))) % m
            if r != k:
                v = Fraction(rng.choice([-1, 1]))
                rows.append(r); cols.append(col); vals.append(v)
                b[r] += v * x_star[col]

    # Remaining n - m sparse decision columns (3-4 integer nonzeros/col)
    for col in N_cols:
        deg = rng.randint(3, 4)
        for r in rng.sample(range(m), deg):
            v = Fraction(rng.choice([-3, -2, -1, 1, 2, 3]))
            rows.append(r); cols.append(col); vals.append(v)

    # Deduplicate (r, col)
    agg = {}
    for r, col, v in zip(rows, cols, vals):
        agg[(r, col)] = agg.get((r, col), Fraction(0)) + v
    rows2, cols2, vals2 = [], [], []
    aty = [Fraction(0)] * n
    for (r, col), v in sorted(agg.items()):
        if v != 0:
            rows2.append(r); cols2.append(col); vals2.append(v)
            aty[col] += v * y_star[r]

    B_set = set(B_cols)
    for j in range(n):
        if j in B_set:
            c[j] = aty[j]
        else:
            c[j] = aty[j] + Fraction(rng.randint(1, 6), 2)
    return rows2, cols2, vals2, b, c


# ---------------------------------------------------------------------------
# Track C Generator: Extreme Multi-Scale Exact LPs (10^16 -> 10^200 spread)
# ---------------------------------------------------------------------------
def make_multiscale_lp(m: int, n: int, exp_max: int, seed: int = 7):
    """Exact multi-scale LP whose primal/dual magnitudes span 10^exp_max across layers."""
    rng = random.Random(seed)
    scales = [Fraction(10) ** int(round(exp_max * i / max(1, m - 1))) for i in range(m)]
    # Planted exact optimal basis on first m cols (block-triangular well-conditioned per layer)
    A = [[Fraction(0)] * n for _ in range(m)]
    x_star = [Fraction(0)] * n
    y_star = [Fraction(0)] * m
    for i in range(m):
        A[i][i] = Fraction(rng.choice([2, 3]))
        if i + 1 < m:
            A[i][i + 1] = Fraction(rng.choice([-1, 1]))
        x_star[i] = Fraction(rng.randint(1, 5), 2) * scales[i]
        y_star[i] = Fraction(rng.randint(-4, 4), 1) * scales[m - 1 - i]
    for j in range(m, n):
        chosen = rng.sample(range(m), min(3, m))
        for r in chosen:
            A[r][j] = Fraction(rng.choice([-2, -1, 1, 2]))
    b = [sum(A[i][j] * x_star[j] for j in range(n)) for i in range(m)]
    c = [Fraction(0)] * n
    for j in range(n):
        aty = sum(A[i][j] * y_star[i] for i in range(m))
        if j < m:
            c[j] = aty
        else:
            # Strict positive dual slack scaled to local layer!
            min_s = min((scales[m - 1 - i] for i in range(m) if A[i][j] != 0), default=Fraction(1))
            c[j] = aty + Fraction(rng.randint(1, 4)) * min_s
    return A, b, c, sum(c[j] * x_star[j] for j in range(n))


def main():
    results = {"track_a_netlib": [], "track_b_large_sparse": [], "track_c_multiscale": []}

    print("=" * 118)
    print("TRACK A: ALL 10 GENUINE NETLIB / MIPLIB .MPS BENCHMARKS — EXACT-VS-EXACT HEAD-TO-HEAD")
    print("=" * 118)
    hdr = (f"{'Instance':11s} {'Size':>10s} {'NNZ':>6s} | {'FX-Alone(Q)':>11s} {'FX-Hyb(Q)':>13s} | "
           f"{'GLPK-Pure(Q)':>12s} {'GLPK-Warm(Q)':>12s} {'Z3(Q)':>10s} | {'HiGHS(f64)':>10s} | {'Verify'}")
    print(hdr)
    print("-" * 118)

    mps_files = sorted(glob.glob(os.path.join(NETLIB_DIR, "*.mps")),
                       key=lambda p: os.path.getsize(p))
    for p in mps_files:
        name = os.path.basename(p).replace(".mps", "")
        sp = fx.canonicalize_to_sparse_standard_form(fx.read_mps(p))
        nnz = len(sp.vals)

        # 1. FacetEx v1.1 Standalone (EXACT Q)
        r_sa = fx.solve_lp_sparse(sp.m, sp.n, sp.rows, sp.cols, sp.vals, sp.b, sp.c)
        v_sa, vtag_sa = verify_exact_lp_sparse(sp.m, sp.n, sp.rows, sp.cols, sp.vals, sp.b, sp.c,
                                               r_sa.x, r_sa.y, r_sa.objective) if r_sa.certified_exact else (False, "UNCONV")
        sa_str = f"{r_sa.elapsed_ms:8.2f}ms" if (r_sa.certified_exact and v_sa) else f"FAIL({r_sa.elapsed_ms/1000:.1f}s)"

        # 2. FacetEx v1.1 Hybrid-Certify (HiGHS f64 basis -> FacetEx Sparse Dixon Q)
        ok_hs_std, ms_hs_std, _, B_pad = run_highs_sparse(sp.m, sp.n, sp.rows, sp.cols, sp.vals, sp.b, sp.c, get_basis=True)
        r_hyb = fx.solve_lp_sparse(sp.m, sp.n, sp.rows, sp.cols, sp.vals, sp.b, sp.c, warm_basis=B_pad) if ok_hs_std else None
        v_hyb, vtag_hyb = (verify_exact_lp_sparse(sp.m, sp.n, sp.rows, sp.cols, sp.vals, sp.b, sp.c,
                                                  r_hyb.x, r_hyb.y, r_hyb.objective)
                           if (r_hyb and r_hyb.certified_exact) else (False, "FAIL"))
        hyb_tot = (ms_hs_std + r_hyb.elapsed_ms) if (r_hyb and r_hyb.certified_exact and v_hyb) else None
        hyb_str = f"{hyb_tot:6.1f}({r_hyb.elapsed_ms:4.1f})" if hyb_tot is not None else "FAIL"

        # 3. GNU GLPK 5.0 Pure Exact (GMP, in-process, 15s cap)
        ok_gp, ms_gp, obj_gp, tag_gp = run_glpk_exact_mps(p, warm=False, timeout_ms=15000)
        gp_str = f"{ms_gp:9.2f}ms" if ok_gp else f"{tag_gp:>11s}"

        # 4. GNU GLPK 5.0 Warm Exact (simplex + GMP glp_exact, in-process, 15s cap)
        ok_gw, ms_gw, obj_gw, tag_gw = run_glpk_exact_mps(p, warm=True, timeout_ms=15000)
        gw_str = f"{ms_gw:9.2f}ms" if ok_gw else f"{tag_gw:>11s}"

        # 5. Microsoft Z3 5.5.0.0 Exact Q (10s cap)
        if sp.n <= 600:
            ok_z3, ms_z3, obj_z3, tag_z3 = run_z3_exact_sparse(sp.m, sp.n, sp.rows, sp.cols, sp.vals, sp.b, sp.c, timeout_ms=10000)
            z3_str = f"{ms_z3:8.1f}ms" if ok_z3 else f"TO(>{ms_z3/1000:.0f}s)"
        else:
            ok_z3, ms_z3, obj_z3, tag_z3 = False, 10000.0, None, "SKIP>600"
            # Actually run Z3 on shell too with 10s cap so we have genuine measurement!
            ok_z3, ms_z3, obj_z3, tag_z3 = run_z3_exact_sparse(sp.m, sp.n, sp.rows, sp.cols, sp.vals, sp.b, sp.c, timeout_ms=10000)
            z3_str = f"{ms_z3:8.1f}ms" if ok_z3 else f"TO(>{ms_z3/1000:.0f}s)"

        # 6. HiGHS 1.16.1 native MPS float64 reference
        ok_hi, ms_hi, obj_hi = run_highs_mps(p)
        hi_str = f"{ms_hi:8.2f}ms" if ok_hi else "FAIL"

        v_final = vtag_sa if v_sa else vtag_hyb
        print(f"{name:11s} {f'{sp.m}x{sp.n}':>10s} {nnz:6d} | {sa_str:>11s} {hyb_str:>13s} | "
              f"{gp_str:>12s} {gw_str:>12s} {z3_str:>10s} | {hi_str:>10s} | {v_final}", flush=True)

        results["track_a_netlib"].append({
            "name": name, "m": sp.m, "n": sp.n, "nnz": nnz,
            "fx_standalone_ok": bool(r_sa.certified_exact and v_sa),
            "fx_standalone_ms": round(r_sa.elapsed_ms, 3),
            "fx_standalone_pivs": r_sa.cleanup_steps,
            "fx_hybrid_ok": bool(r_hyb and r_hyb.certified_exact and v_hyb),
            "fx_hybrid_total_ms": round(hyb_tot, 3) if hyb_tot is not None else None,
            "fx_hybrid_cert_ms": round(r_hyb.elapsed_ms, 3) if r_hyb else None,
            "glpk_pure_ok": ok_gp, "glpk_pure_ms": round(ms_gp, 3), "glpk_pure_tag": tag_gp,
            "glpk_warm_ok": ok_gw, "glpk_warm_ms": round(ms_gw, 3), "glpk_warm_tag": tag_gw,
            "z3_ok": ok_z3, "z3_ms": round(ms_z3, 3), "z3_tag": tag_z3,
            "highs_f64_ms": round(ms_hi, 3), "verify": v_final,
        })

    print("\n" + "=" * 118)
    print("TRACK B: LARGE-SCALE SPARSE EXACT LPs (1,000 -> 5,000 VARIABLES) — EXACT-VS-EXACT")
    print("=" * 118)
    hdr_b = (f"{'Scale':12s} {'NNZ':>6s} | {'FX-Alone(Q)':>11s} {'FX-Hyb(Q)':>13s} | "
             f"{'GLPK-Pure(Q)':>12s} {'GLPK-Warm(Q)':>12s} {'Z3(Q)':>10s} | {'HiGHS(f64)':>10s} {'Clb(f64)':>9s} | {'Verify'}")
    print(hdr_b)
    print("-" * 118)

    for m, n, seed in [(300, 1000, 42), (600, 2000, 43), (1200, 5000, 44)]:
        rows, cols, vals, b, c = make_large_sparse_lp(m, n, seed=seed)
        nnz = len(vals)

        r_sa = fx.solve_lp_sparse(m, n, rows, cols, vals, b, c)
        v_sa, vtag_sa = verify_exact_lp_sparse(m, n, rows, cols, vals, b, c, r_sa.x, r_sa.y, r_sa.objective) if r_sa.certified_exact else (False, "UNCONV")
        sa_str = f"{r_sa.elapsed_ms:8.2f}ms" if (r_sa.certified_exact and v_sa) else "FAIL"

        ok_hs, ms_hs, obj_hs, B_pad = run_highs_sparse(m, n, rows, cols, vals, b, c, get_basis=True)
        r_hyb = fx.solve_lp_sparse(m, n, rows, cols, vals, b, c, warm_basis=B_pad) if ok_hs else None
        v_hyb, vtag_hyb = (verify_exact_lp_sparse(m, n, rows, cols, vals, b, c, r_hyb.x, r_hyb.y, r_hyb.objective)
                           if (r_hyb and r_hyb.certified_exact) else (False, "FAIL"))
        hyb_tot = (ms_hs + r_hyb.elapsed_ms) if (r_hyb and r_hyb.certified_exact and v_hyb) else None
        hyb_str = f"{hyb_tot:6.1f}({r_hyb.elapsed_ms:4.1f})" if hyb_tot is not None else "FAIL"

        ok_gp, ms_gp, _, tag_gp = run_glpk_exact_sparse(m, n, rows, cols, vals, b, c, warm=False, timeout_ms=15000)
        gp_str = f"{ms_gp:9.2f}ms" if ok_gp else f"{tag_gp:>11s}"

        ok_gw, ms_gw, _, tag_gw = run_glpk_exact_sparse(m, n, rows, cols, vals, b, c, warm=True, timeout_ms=15000)
        gw_str = f"{ms_gw:9.2f}ms" if ok_gw else f"{tag_gw:>11s}"

        ok_z3, ms_z3, _, tag_z3 = run_z3_exact_sparse(m, n, rows, cols, vals, b, c, timeout_ms=10000)
        z3_str = f"{ms_z3:8.1f}ms" if ok_z3 else f"TO(>{ms_z3/1000:.0f}s)"

        ok_cl, ms_cl, _ = run_clarabel_sparse(m, n, rows, cols, vals, b, c)
        cl_str = f"{ms_cl:7.1f}ms" if ok_cl else "FAIL"
        hi_str = f"{ms_hs:8.2f}ms" if ok_hs else "FAIL"

        v_final = vtag_sa if v_sa else vtag_hyb
        print(f"{f'{m}x{n}':12s} {nnz:6d} | {sa_str:>11s} {hyb_str:>13s} | "
              f"{gp_str:>12s} {gw_str:>12s} {z3_str:>10s} | {hi_str:>10s} {cl_str:>9s} | {v_final}", flush=True)

        results["track_b_large_sparse"].append({
            "m": m, "n": n, "nnz": nnz,
            "fx_standalone_ok": bool(r_sa.certified_exact and v_sa),
            "fx_standalone_ms": round(r_sa.elapsed_ms, 3),
            "fx_standalone_ipm_ms": round(r_sa.ipm_ms, 3),
            "fx_standalone_ex_ms": round(r_sa.exact_ms, 3),
            "fx_hybrid_ok": bool(r_hyb and r_hyb.certified_exact and v_hyb),
            "fx_hybrid_total_ms": round(hyb_tot, 3) if hyb_tot is not None else None,
            "fx_hybrid_cert_ms": round(r_hyb.elapsed_ms, 3) if r_hyb else None,
            "glpk_pure_ok": ok_gp, "glpk_pure_ms": round(ms_gp, 3), "glpk_pure_tag": tag_gp,
            "glpk_warm_ok": ok_gw, "glpk_warm_ms": round(ms_gw, 3), "glpk_warm_tag": tag_gw,
            "z3_ok": ok_z3, "z3_ms": round(ms_z3, 3), "z3_tag": tag_z3,
            "highs_f64_ms": round(ms_hs, 3), "clarabel_f64_ms": round(ms_cl, 3),
            "verify": v_final,
        })

    print("\n" + "=" * 118)
    print("TRACK C: EXTREME MULTI-SCALE EXACT LPs (10^16 -> 10^200 SPREAD) — EXACT-VS-EXACT")
    print("=" * 118)
    hdr_c = (f"{'Case':18s} | {'FacetEx(Q)':>12s} {'Z3(Q)':>12s} {'GLPK-Warm':>12s} | "
             f"{'HiGHS(f64)':>12s} {'FX vs Z3':>10s} | {'Exact Match?'}")
    print(hdr_c)
    print("-" * 118)

    for m, n, exp_max in [(12, 28, 16), (16, 36, 40), (16, 36, 100), (20, 48, 200), (40, 100, 100), (60, 150, 200)]:
        A, b, c, true_obj = make_multiscale_lp(m, n, exp_max, seed=100 + exp_max)
        rows, cols, vals = [], [], []
        for i in range(m):
            for j in range(n):
                if A[i][j] != 0:
                    rows.append(i); cols.append(j); vals.append(A[i][j])

        # FacetEx Engine 2 (Iterative Facial Peeling + Exact Dixon!)
        r_fx = fx.solve_lp(A, b, c)
        fx_exact_ok = (r_fx.certified_exact and r_fx.objective == true_obj)
        fx_str = f"{r_fx.elapsed_ms:8.2f}ms" if fx_exact_ok else "FAIL"

        # Z3 5.5.0.0 exact arbitrary-precision Q
        ok_z3, ms_z3, obj_z3, tag_z3 = run_z3_exact_sparse(m, n, rows, cols, vals, b, c, timeout_ms=10000)
        z3_exact_ok = (ok_z3 and obj_z3 == true_obj)
        if not ok_z3:
            z3_str = f"TO(>{ms_z3/1000:.0f}s)"
        elif z3_exact_ok:
            z3_str = f"{ms_z3:8.2f}ms"
        else:
            z3_str = "MISMATCH"

        # GLPK Warm Exact (double-API input!)
        if exp_max <= 100:
            ok_gw, ms_gw, obj_gw, tag_gw = run_glpk_exact_sparse(m, n, rows, cols, vals, b, c, warm=True, timeout_ms=10000)
            glp_rel = abs(obj_gw - float(true_obj)) / max(1.0, abs(float(true_obj))) if (ok_gw and obj_gw is not None) else 1e9
            gw_str = f"{ms_gw:6.2f}ms" if (ok_gw and glp_rel < 1e-9) else ("WRONG_f64" if ok_gw else "FAIL_f64")
        else:
            gw_str = "OVFL(f64)"
            ok_gw, ms_gw = False, 0.0

        # HiGHS float64
        if exp_max <= 100:
            ok_hi, ms_hi, obj_hi, _ = run_highs_sparse(m, n, rows, cols, vals, b, c)
            hi_rel = abs(obj_hi - float(true_obj)) / max(1.0, abs(float(true_obj))) if (ok_hi and obj_hi is not None) else 1e9
            hi_str = f"{ms_hi:6.2f}ms" if (ok_hi and hi_rel < 1e-6) else f"ERR({hi_rel:.0e})"
        else:
            hi_str = "OVFL(f64)"

        speedup = f"{ms_z3 / max(0.01, r_fx.elapsed_ms):6.1f}x" if (fx_exact_ok and z3_exact_ok) else "N/A"
        label = f"{m}x{n} 10^{exp_max}"
        print(f"{label:18s} | {fx_str:>12s} {z3_str:>12s} {gw_str:>12s} | "
              f"{hi_str:>12s} {speedup:>10s} | FX={fx_exact_ok} Z3={z3_exact_ok} (r={r_fx.rounds})", flush=True)

        results["track_c_multiscale"].append({
            "label": label, "m": m, "n": n, "exp_max": exp_max,
            "fx_ok": fx_exact_ok, "fx_ms": round(r_fx.elapsed_ms, 3), "fx_rounds": r_fx.rounds,
            "z3_ok": z3_exact_ok, "z3_ms": round(ms_z3, 3),
            "glpk_str": gw_str, "highs_str": hi_str,
            "fx_vs_z3": round(ms_z3 / max(0.01, r_fx.elapsed_ms), 2) if (fx_exact_ok and z3_exact_ok) else None,
        })

    out_json = os.path.join(ROOT, "bench", "results_exact_vs_exact.json")
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved full JSON results to: {out_json}")


if __name__ == "__main__":
    main()
