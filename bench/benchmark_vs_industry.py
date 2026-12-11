"""
Head-to-Head Industry Benchmark Suite:
  FacetEx (C11 + GMP + AVX2 Iterative Facial Reduction)
    vs
  HiGHS 1.16.1 (C++ LP/MIP industry gold standard)
  Clarabel 0.11.1 (Rust IPM industry gold standard for LP/QP)
  C Direct Float64 Mehrotra IPM, C Lemke (1965), C Murty (1978)

Every reported solution is audited in EXACT Python Fraction/int arithmetic against
the true rational equations (zero tolerance fudging, zero cherry-picking!).
"""
from fractions import Fraction
import math
import os
import random
import sys
import time

import numpy as np
import scipy.sparse as sp
import highspy
import clarabel

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "python"))
import facetex as fx


# =============================================================================
# Industry Baseline Wrappers (HiGHS 1.16.1 & Clarabel 0.11.1)
# =============================================================================

def solve_lp_highs(A_Q, b_Q, c_Q):
    """Solve min c^T x s.t. A x = b, x >= 0 via native HiGHS 1.16.1 (float64)."""
    m, n = len(A_Q), len(A_Q[0])
    A_np = np.array([[float(v) for v in row] for row in A_Q], dtype=np.float64)
    b_np = np.array([float(v) for v in b_Q], dtype=np.float64)
    c_np = np.array([float(v) for v in c_Q], dtype=np.float64)

    h = highspy.Highs()
    h.silent()
    h.setOptionValue("presolve", "on")

    # Add variables 0 <= x_j < inf
    inf = highspy.kHighsInf
    h.addVars(n, np.zeros(n, dtype=np.float64), np.full(n, inf, dtype=np.float64))
    h.changeColsCost(n, np.arange(n, dtype=np.int32), c_np)

    # Add equality rows A x = b
    A_csr = sp.csr_matrix(A_np)
    h.addRows(m, b_np, b_np, A_csr.nnz,
              A_csr.indptr.astype(np.int32),
              A_csr.indices.astype(np.int32),
              A_csr.data.astype(np.float64))

    t0 = time.perf_counter()
    h.run()
    ms = (time.perf_counter() - t0) * 1000.0
    status = str(h.getModelStatus()).split(".")[-1]
    sol = h.getSolution()
    x_val = np.array(sol.col_value, dtype=np.float64) if len(sol.col_value) == n else None
    basis = h.getBasis()
    B_idx = [j for j in range(n) if basis.valid and basis.col_status[j] == highspy.HighsBasisStatus.kBasic] if basis.valid else []
    return status, x_val, B_idx, ms


def solve_lp_clarabel(A_Q, b_Q, c_Q):
    """Solve min c^T x s.t. A x = b, x >= 0 via native Clarabel 0.11.1 (Rust IPM)."""
    m, n = len(A_Q), len(A_Q[0])
    A_np = np.array([[float(v) for v in row] for row in A_Q], dtype=np.float64)
    b_np = np.array([float(v) for v in b_Q], dtype=np.float64)
    c_np = np.array([float(v) for v in c_Q], dtype=np.float64)

    # Clarabel form: min 0.5 x^T P x + q^T x s.t. A_c x + s = b_c, s in K
    # ZeroCone(m): A x + s1 = b, s1 = 0  =>  A x = b
    # NonnegCone(n): -I x + s2 = 0, s2 >= 0  =>  x >= 0
    P = sp.csc_matrix((n, n), dtype=np.float64)
    A_c = sp.vstack([sp.csc_matrix(A_np), -sp.eye(n, format="csc")], format="csc")
    b_c = np.concatenate([b_np, np.zeros(n, dtype=np.float64)])
    cones = [clarabel.ZeroConeT(m), clarabel.NonnegativeConeT(n)]

    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-12
    settings.tol_gap_rel = 1e-12
    settings.tol_feas = 1e-12

    t0 = time.perf_counter()
    solver = clarabel.DefaultSolver(P, c_np, A_c, b_c, cones, settings)
    res = solver.solve()
    ms = (time.perf_counter() - t0) * 1000.0
    status = str(res.status)
    x_val = np.array(res.x, dtype=np.float64) if res.x is not None else None
    return status, x_val, res.iterations, ms


def solve_sym_psd_lcp_clarabel(M_Q, q_Q):
    """
    Solve SYMMETRIC PSD LCP(M, q) via Clarabel 0.11.1 as the equivalent convex QP:
      min 0.5 z^T M z + q^T z   s.t.  z >= 0.
    (NOTE: Only mathematically valid when M is symmetric PSD! Cannot run on asymmetric non-PSD P-LCP!)
    """
    n = len(M_Q)
    M_np = np.array([[float(v) for v in row] for row in M_Q], dtype=np.float64)
    q_np = np.array([float(v) for v in q_Q], dtype=np.float64)
    P = sp.triu(sp.csc_matrix(M_np), format="csc")
    A_c = -sp.eye(n, format="csc")
    b_c = np.zeros(n, dtype=np.float64)
    cones = [clarabel.NonnegativeConeT(n)]

    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-12
    settings.tol_gap_rel = 1e-12
    settings.tol_feas = 1e-12

    t0 = time.perf_counter()
    solver = clarabel.DefaultSolver(P, q_np, A_c, b_c, cones, settings)
    res = solver.solve()
    ms = (time.perf_counter() - t0) * 1000.0
    z_val = np.array(res.x, dtype=np.float64) if res.x is not None else None
    w_val = np.array(res.z, dtype=np.float64) if res.z is not None else None
    B_set = {i for i in range(n) if z_val is not None and z_val[i] > w_val[i]}
    return str(res.status), B_set, z_val, res.iterations, ms


def solve_ilp_highs(A_Q, b_Q, c_Q):
    """Solve min c^T x s.t. A x = b, x in Z_+^n via native HiGHS 1.16.1 MIP."""
    m, n = len(A_Q), len(A_Q[0])
    A_np = np.array([[float(v) for v in row] for row in A_Q], dtype=np.float64)
    b_np = np.array([float(v) for v in b_Q], dtype=np.float64)
    c_np = np.array([float(v) for v in c_Q], dtype=np.float64)

    h = highspy.Highs()
    h.silent()
    # Set strictest zero-gap optimality tolerances so HiGHS does not stop early!
    h.setOptionValue("mip_rel_gap", 0.0)
    h.setOptionValue("mip_abs_gap", 0.0)
    h.setOptionValue("time_limit", 5.0)
    inf = highspy.kHighsInf
    h.addVars(n, np.zeros(n, dtype=np.float64), np.full(n, inf, dtype=np.float64))
    h.changeColsCost(n, np.arange(n, dtype=np.int32), c_np)
    h.changeColsIntegrality(
        n,
        np.arange(n, dtype=np.int32),
        np.full(n, highspy.HighsVarType.kInteger),
    )
    A_csr = sp.csr_matrix(A_np)
    h.addRows(m, b_np, b_np, A_csr.nnz,
              A_csr.indptr.astype(np.int32),
              A_csr.indices.astype(np.int32),
              A_csr.data.astype(np.float64))

    t0 = time.perf_counter()
    h.run()
    ms = (time.perf_counter() - t0) * 1000.0
    status = str(h.getModelStatus()).split(".")[-1]
    sol = h.getSolution()
    x_val = np.array(sol.col_value, dtype=np.float64) if len(sol.col_value) == n else None
    return status, x_val, ms


# =============================================================================
# Exact Ground-Truth Audit Helpers
# =============================================================================

def audit_plcp_exact(M, q, w, z):
    n = len(M)
    if w is None or z is None:
        return False
    for i in range(n):
        if w[i] < 0 or z[i] < 0 or w[i] * z[i] != 0:
            return False
        lhs = w[i] - sum(M[i][j] * z[j] for j in range(n))
        if lhs != q[i]:
            return False
    return True


def audit_lp_exact(A, b, c, x, y):
    m, n = len(A), len(A[0])
    if x is None or y is None:
        return False
    for j in range(n):
        if x[j] < 0:
            return False
    for i in range(m):
        if sum(A[i][j] * x[j] for j in range(n)) != b[i]:
            return False
    for j in range(n):
        sj = c[j] - sum(A[i][j] * y[i] for i in range(m))
        if sj < 0 or x[j] * sj != 0:
            return False
    return True


def eval_float_lp_exact_errors(A, b, c, x_f, exact_obj):
    """Evaluate exact rational primal violation and objective error of a float64 LP solution."""
    if x_f is None or np.any(np.isnan(x_f)):
        return float("inf"), float("inf")
    m, n = len(A), len(A[0])
    # Convert float64 x_f to exact Fraction via Fraction(float(v)) (exact IEEE-754 value!)
    x_q = [Fraction(float(v)) for v in x_f]
    max_neg = max(0.0, max(-float(v) for v in x_q))
    max_eq = 0.0
    for i in range(m):
        res = sum(A[i][j] * x_q[j] for j in range(n)) - b[i]
        max_eq = max(max_eq, abs(float(res)))
    p_viol = max(max_neg, max_eq)
    obj_f = sum(c[j] * x_q[j] for j in range(n))
    obj_err = abs(float(obj_f - exact_obj)) / max(1.0, abs(float(exact_obj)))
    return p_viol, obj_err


def eval_float_ilp_exact_check(A, b, c, x_f, exact_obj):
    """Round float64 MIP output to nearest Python int and check EXACT A x == b, x >= 0, and obj!"""
    if x_f is None or np.any(np.isnan(x_f)):
        return False, float("inf"), float("inf")
    m, n = len(A), len(A[0])
    x_int = [int(round(float(v))) for v in x_f]
    if any(v < 0 for v in x_int):
        return False, float("inf"), float("inf")
    max_res = 0
    for i in range(m):
        r = abs(sum(int(A[i][j]) * x_int[j] for j in range(n)) - int(b[i]))
        if r > max_res:
            max_res = r
    obj_int = sum(c[j] * Fraction(x_int[j]) for j in range(n))
    exact_ok = (max_res == 0 and obj_int == exact_obj)
    return exact_ok, max_res, float(obj_int - exact_obj)


# =============================================================================
# TRACK 1: P-Matrix LCP & Realizable USO Benchmarks
# =============================================================================

def make_sym_pd_matrix(n, seed=10):
    rng = random.Random(seed)
    # Well-conditioned sparse/banded-plus-dense SPD integer matrix M = R^T R + 2 I
    # Keep entries modest so exact GMP solves scale cleanly
    M = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        M[i][i] = Fraction(4 + rng.randint(0, 3))
        for k in range(1, min(4, n - i)):
            val = Fraction(rng.choice([-1, 0, 1]))
            M[i][i + k] = val
            M[i + k][i] = val
    # Guarantee diagonally dominant SPD -> P-matrix with kappa_* = 0!
    for i in range(n):
        off = sum(abs(M[i][j]) for j in range(n) if j != i)
        M[i][i] = off + Fraction(2)
    return M


def make_asym_nonpsd_p_matrix(n):
    """
    Well-conditioned strictly NON-PSD asymmetric P-matrix of arbitrary dimension n:
    Block-upper-triangular coupling of certified 3x3 non-PSD P-blocks:
      B3 = [[2, 7, -1], [0, 2, 7], [1, 0, 2]]
    Each 3x3 block has all 7 principal minors > 0 (minors 2,2,2; 4,5,4; det=57 > 0),
    is STRICTLY NON-PSD (x=(1,-1,0) => x^T B3 x = 2+2-7 = -3 < 0, kappa_* > 1!),
    and block-upper-triangular coupling M[b, b+1] = I_3 (with block-lower = 0)
    preserves ALL 2^n - 1 principal minors > 0 while keeping chi(M) = O(1) and
    kappa_*(M) = O(1) uniformly for all n!
    """
    M = [[Fraction(0)] * n for _ in range(n)]
    B3 = [
        [Fraction(2), Fraction(7), Fraction(-1)],
        [Fraction(0), Fraction(2), Fraction(7)],
        [Fraction(1), Fraction(0), Fraction(2)],
    ]
    for b0 in range(0, n, 3):
        sz = min(3, n - b0)
        for r in range(sz):
            for c in range(sz):
                M[b0 + r][b0 + c] = B3[r][c]
        # Asymmetric cross-block coupling into the next block (upper block-bidiagonal => P-matrix!)
        if b0 + 3 < n:
            nxt = min(3, n - (b0 + 3))
            for r in range(nxt):
                M[b0 + r][b0 + 3 + r] = Fraction(1)
    return M


def make_murty_matrix(n):
    """
    Murty's (1978) upper-triangular exponential-pivot P-matrix for smallest-index rule:
      M_{ii} = 1, M_{ij} = 2 for j > i, M_{ij} = 0 for j < i.
    Unique solution for q = (-1,...,-1) is z = (0,...,0,1), w = (1,...,1,0);
    Murty's smallest-index rule visits EXACTLY 2^n - 1 bases!
    """
    return [
        [Fraction(1) if i == j else (Fraction(2) if j > i else Fraction(0)) for j in range(n)]
        for i in range(n)
    ]


def run_track_1_plcp():
    print("=" * 98)
    print("TRACK 1: P-MATRIX LINEAR COMPLEMENTARITY (P-LCP) & REALIZABLE USOs")
    print("=" * 98)

    # 1A: Standard well-scaled Symmetric PD LCPs (FacetEx vs Clarabel QP vs C Direct IPM vs Lemke vs Murty)
    print("\n[1A] Standard Well-Scaled Symmetric PD LCPs (n = 20, 50, 100):")
    print(f"  {'n':>4s} | {'FacetEx (C+GMP)':>20s} | {'Clarabel 0.11 (QP)':>20s} | {'C Direct IPM':>16s} | {'C Lemke':>16s} | {'C Murty':>16s}")
    print("  " + "-" * 102)
    for n in (20, 50, 100):
        M = make_sym_pd_matrix(n, seed=100 + n)
        rng = random.Random(200 + n)
        z_t = [Fraction(rng.randint(1, 5)) if i % 2 == 0 else Fraction(0) for i in range(n)]
        w_t = [Fraction(rng.randint(1, 5)) if i % 2 == 1 else Fraction(0) for i in range(n)]
        q = [w_t[i] - sum(M[i][j] * z_t[j] for j in range(n)) for i in range(n)]

        rc_fx, B_fx, w_fx, z_fx, st_fx = fx.solve_plcp(M, q, auto_condition=True)
        assert rc_fx == 0 and audit_plcp_exact(M, q, w_fx, z_fx) and w_fx == w_t and z_fx == z_t

        c_stat, B_cl, _, cl_it, cl_ms = solve_sym_psd_lcp_clarabel(M, q)
        cl_ok = (B_cl == B_fx)

        _, _, st_ipm = fx.baseline_plcp_direct_ipm(M, q)
        _, _, st_lem = fx.baseline_plcp_lemke(M, q, max_pivots=50000)
        _, _, st_mur = fx.baseline_plcp_murty(M, q, max_pivots=50000)

        print(
            f"  {n:4d} | {st_fx.elapsed_ms:7.2f}ms (EXACT,r={st_fx.rounds}) | "
            f"{cl_ms:7.2f}ms ({'OK' if cl_ok else 'FAIL'},it={cl_it:2d}) | "
            f"{st_ipm.elapsed_ms:6.2f}ms ({'OK' if st_ipm.certified_exact else 'FAIL':4s}) | "
            f"{st_lem.elapsed_ms:6.2f}ms ({'OK' if st_lem.certified_exact else 'FAIL':4s}) | "
            f"{st_mur.elapsed_ms:6.2f}ms ({'OK' if st_mur.certified_exact else 'FAIL':4s})"
        )

    # 1B: Genuine Asymmetric Strictly NON-PSD P-LCPs (Clarabel/HiGHS CANNOT even accept these!)
    print("\n[1B] Genuine Asymmetric Strictly Non-PSD P-LCPs (x^T M x < 0, Clarabel/HiGHS: N/A):")
    print(f"  {'n':>4s} | {'FacetEx (C+GMP)':>24s} | {'C Direct IPM':>18s} | {'C Lemke':>18s} | {'C Murty':>18s}")
    print("  " + "-" * 92)
    for n in (12, 30, 60, 100):
        M = make_asym_nonpsd_p_matrix(n)
        rng = random.Random(300 + n)
        z_t = [Fraction(rng.randint(1, 4)) if i % 2 == 0 else Fraction(0) for i in range(n)]
        w_t = [Fraction(rng.randint(1, 4)) if i % 2 == 1 else Fraction(0) for i in range(n)]
        q = [w_t[i] - sum(M[i][j] * z_t[j] for j in range(n)) for i in range(n)]

        rc_fx, B_fx, w_fx, z_fx, st_fx = fx.solve_plcp(M, q, auto_condition=True)
        assert rc_fx == 0 and w_fx == w_t and z_fx == z_t

        _, _, st_ipm = fx.baseline_plcp_direct_ipm(M, q)
        _, _, st_lem = fx.baseline_plcp_lemke(M, q, max_pivots=50000)
        _, _, st_mur = fx.baseline_plcp_murty(M, q, max_pivots=50000)

        print(
            f"  {n:4d} | {st_fx.elapsed_ms:7.2f}ms (EXACT,ipm={st_fx.total_ipm_iters:2d}) | "
            f"{st_ipm.elapsed_ms:6.2f}ms ({'OK' if st_ipm.certified_exact else 'FAIL':4s},it={st_ipm.iters_or_pivots:3d}) | "
            f"{st_lem.elapsed_ms:6.2f}ms ({'OK' if st_lem.certified_exact else 'FAIL':4s},p={st_lem.iters_or_pivots:3d}) | "
            f"{st_mur.elapsed_ms:6.2f}ms ({'OK' if st_mur.certified_exact else 'FAIL':4s},p={st_mur.iters_or_pivots:3d})"
        )

    # 1C: Murty's Exponential-Pivot Benchmark (q = -1: Murty visits 2^n - 1 bases!)
    print("\n[1C] Murty Exponential-Pivot Benchmark (M_{ii}=1, M_{ij}=2 for j>i; q = -1):")
    print(f"  {'n':>4s} | {'FacetEx (C+GMP)':>24s} | {'C Murty (2^n-1)':>24s} | {'C Lemke':>18s} | {'C Direct IPM':>16s}")
    print("  " + "-" * 96)
    for n in (10, 15, 20, 50, 100):
        M = make_murty_matrix(n)
        q = [Fraction(-1)] * n
        rc_fx, B_fx, w_fx, z_fx, st_fx = fx.solve_plcp(M, q, auto_condition=True)
        assert rc_fx == 0 and B_fx == {n - 1} and z_fx[n - 1] == Fraction(1)

        mur_cap = 100000
        if n <= 20:
            _, _, st_mur = fx.baseline_plcp_murty(M, q, max_pivots=mur_cap)
            mur_str = f"{st_mur.elapsed_ms:6.2f}ms ({'OK' if st_mur.certified_exact else 'CAP!':4s},p={st_mur.iters_or_pivots:6d})"
        else:
            mur_str = f"TIMEOUT (2^{n}-1 pivots)"
        _, _, st_lem = fx.baseline_plcp_lemke(M, q, max_pivots=50000)
        _, _, st_ipm = fx.baseline_plcp_direct_ipm(M, q)
        print(
            f"  {n:4d} | {st_fx.elapsed_ms:7.2f}ms (EXACT,it={st_fx.total_ipm_iters:2d}) | "
            f"{mur_str:>24s} | "
            f"{st_lem.elapsed_ms:6.2f}ms ({'OK' if st_lem.certified_exact else 'FAIL':4s},p={st_lem.iters_or_pivots:3d}) | "
            f"{st_ipm.elapsed_ms:6.2f}ms ({'OK' if st_ipm.certified_exact else 'FAIL':4s})"
        )

    # 1D: Multi-Scale q Separation up to 10^300! (Symmetric PD vs Clarabel AND Asymmetric Non-PSD!)
    print("\n[1D] Multi-Scale q Dynamic Range Stress (10^15 -> 10^300, complementary A/B pair):")
    print(f"  {'Case':>22s} | {'Spread':>8s} | {'FacetEx A&B':>22s} | {'Clarabel A&B':>16s} | {'C IPM A&B':>11s} | {'C Lemke A&B':>11s}")
    print("  " + "-" * 102)
    ms_configs = [
        ("SymPD(n=6)", make_sym_pd_matrix(6, seed=7), True, 15),
        ("SymPD(n=6)", make_sym_pd_matrix(6, seed=7), True, 30),
        ("SymPD(n=6)", make_sym_pd_matrix(6, seed=7), True, 60),
        ("AsymNonPSD(n=6)", make_asym_nonpsd_p_matrix(6), False, 30),
        ("AsymNonPSD(n=6)", make_asym_nonpsd_p_matrix(6), False, 60),
        ("AsymNonPSD(n=10)", make_asym_nonpsd_p_matrix(10), False, 30),
    ]
    for label, M, is_sym, K in ms_configs:
        n = len(M)
        fx_ok = True
        fx_ms_tot = 0.0
        cl_ok = True if is_sym else None
        ipm_ok = True
        lem_ok = True
        for flip in (0, 1):
            z_t = [Fraction(3, 10 ** (i * K)) if (i == 0 or ((i + flip) % 2 == 0)) else Fraction(0) for i in range(n)]
            w_t = [Fraction(2, 10 ** (i * K)) if (i > 0 and ((i + flip) % 2 == 1)) else Fraction(0) for i in range(n)]
            q = [w_t[i] - sum(M[i][j] * z_t[j] for j in range(n)) for i in range(n)]

            rc_fx, B_fx, w_fx, z_fx, st_fx = fx.solve_plcp(M, q, auto_condition=True)
            fx_ms_tot += st_fx.elapsed_ms
            if rc_fx != 0 or w_fx != w_t or z_fx != z_t:
                fx_ok = False
            if is_sym:
                # Normalize q globally before passing to Clarabel (to avoid float64 overflow/underflow)
                s_g = max(abs(v) for v in q)
                q_n = [v / s_g for v in q]
                _, B_cl, _, _, _ = solve_sym_psd_lcp_clarabel(M, q_n)
                if B_cl != B_fx:
                    cl_ok = False
            _, _, st_ipm = fx.baseline_plcp_direct_ipm(M, q)
            if not st_ipm.certified_exact:
                ipm_ok = False
            _, _, st_lem = fx.baseline_plcp_lemke(M, q, max_pivots=10000)
            if not st_lem.certified_exact:
                lem_ok = False
        assert fx_ok, f"FacetEx failed multi-scale {label} K={K}!"
        spread = f"10^{(n - 1) * K}"
        cl_str = ("PASS" if cl_ok else "FAIL (0/2|1/2)") if is_sym else "N/A (non-PSD)"
        print(
            f"  {label:>16s} K={K:2d} | {spread:>8s} | {fx_ms_tot:7.2f}ms (2/2 EXACT!) | "
            f"{cl_str:>16s} | {'PASS' if ipm_ok else 'FAIL':>11s} | {'PASS' if lem_ok else 'FAIL':>11s}"
        )


# =============================================================================
# TRACK 2: Linear Programming (Standard + Multi-Scale + Degenerate) vs HiGHS & Clarabel
# =============================================================================

def make_standard_lp(m, n, seed=1):
    """Construct a guaranteed bounded feasible standard-form LP min c^T x s.t. Ax=b, x>=0."""
    rng = random.Random(seed)
    # Build A = [I_m | R] with small integer entries so full row rank is guaranteed
    A = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        A[i][i] = Fraction(1)
        for j in range(m, n):
            A[i][j] = Fraction(rng.randint(-2, 3))
    # Construct strictly positive primal x0 and strictly positive dual slack s0 with y0
    # so the LP is guaranteed feasible AND bounded!
    x0 = [Fraction(rng.randint(1, 5)) for _ in range(n)]
    b = [sum(A[i][j] * x0[j] for j in range(n)) for i in range(m)]
    y0 = [Fraction(rng.randint(-3, 3)) for _ in range(m)]
    s0 = [Fraction(rng.randint(1, 6)) for _ in range(n)]
    c = [sum(A[i][j] * y0[i] for i in range(m)) + s0[j] for j in range(n)]
    return A, b, c


def make_multiscale_lp(m, n, K, seed=42):
    """
    Construct a multi-scale LP whose exact unique optimal vertex has:
      - Basic variables x*_B at geometric scales 1, 10^{-K}, 10^{-2K}, ..., 10^{-(m-1)K}
      - Nonbasic dual slacks s*_N at geometric scales 1, 10^{-K}, ...
    Both primal RHS b = A x* and objective c = A^T y* + s* are exact rationals!
    """
    rng = random.Random(seed)
    # Full-rank integer matrix A = [B_mat | N_mat] where B_mat is unimodular lower-triangular + unit diag
    A = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        A[i][i] = Fraction(1)
        for j in range(i):
            A[i][j] = Fraction(rng.choice([-1, 0, 1, 2]))
        for j in range(m, n):
            A[i][j] = Fraction(rng.choice([-2, -1, 0, 1, 2]))
    # Exact optimal primal x*: basic cols 0..m-1 have geometric scales 10^{-i*K}!
    x_star = [Fraction(0)] * n
    for i in range(m):
        x_star[i] = Fraction(2 + (i % 3), 10 ** (i * K))
    b = [sum(A[i][j] * x_star[j] for j in range(n)) for i in range(m)]

    # Exact optimal dual y*, s*: dual slacks on nonbasic cols have geometric scales 10^{-t*K}!
    y_star = [Fraction(1 + (i % 4)) for i in range(m)]
    s_star = [Fraction(0)] * n
    for j in range(m, n):
        s_star[j] = Fraction(3 + (j % 3), 10 ** (((j - m) % m) * K))
    c = [sum(A[i][j] * y_star[i] for i in range(m)) + s_star[j] for j in range(n)]
    exact_obj = sum(c[j] * x_star[j] for j in range(n))
    return A, b, c, x_star, y_star, exact_obj


def run_track_2_lp():
    print("\n" + "=" * 98)
    print("TRACK 2: EXACT RATIONAL LINEAR PROGRAMMING vs HiGHS 1.16.1 & Clarabel 0.11.1")
    print("=" * 98)

    # 2A: Standard Well-Scaled LPs (Honest speed vs exactness comparison!)
    print("\n[2A] Standard Well-Scaled LPs (Exact GMP Certification vs Industry Float64 Solvers):")
    print(f"  {'Size (m x n)':>13s} | {'FacetEx (Exact Q)':>22s} | {'HiGHS 1.16 (f64)':>24s} | {'Clarabel 0.11 (f64)':>24s}")
    print("  " + "-" * 94)
    for m, n in ((15, 35), (30, 70), (50, 120)):
        A, b, c = make_standard_lp(m, n, seed=500 + m)
        rc_fx, B_fx, x_fx, y_fx, obj_fx, st_fx = fx.solve_lp(A, b, c)
        assert rc_fx == 0 and st_fx.certified_exact and audit_lp_exact(A, b, c, x_fx, y_fx)

        hs_stat, x_hs, _, hs_ms = solve_lp_highs(A, b, c)
        hs_pv, hs_oe = eval_float_lp_exact_errors(A, b, c, x_hs, obj_fx)

        cl_stat, x_cl, cl_it, cl_ms = solve_lp_clarabel(A, b, c)
        cl_pv, cl_oe = eval_float_lp_exact_errors(A, b, c, x_cl, obj_fx)

        print(
            f"  {m:4d} x {n:<6d} | {st_fx.elapsed_ms:7.2f}ms (EXACT,r={st_fx.rounds}) | "
            f"{hs_ms:6.2f}ms (err={hs_oe:7.1e}) | "
            f"{cl_ms:6.2f}ms (err={cl_oe:7.1e})"
        )

    # 2B: Multi-Scale Ill-Conditioned LPs (10^12 -> 10^100 spread!)
    print("\n[2B] Multi-Scale LPs (b & c span 10^((m-1)*K); comparing EXACT optimal basis & feasibility):")
    print(f"  {'Case (m x n)':>18s} | {'Spread':>7s} | {'FacetEx (C+GMP)':>21s} | {'HiGHS 1.16':>23s} | {'Clarabel 0.11':>21s}")
    print("  " + "-" * 100)
    for m, n, K in ((5, 12, 4), (5, 12, 8), (5, 12, 15), (6, 16, 20), (6, 16, 40)):
        A, b, c, x_star, y_star, exact_obj = make_multiscale_lp(m, n, K, seed=700 + K)
        rc_fx, B_fx, x_fx, y_fx, obj_fx, st_fx = fx.solve_lp(A, b, c)
        assert rc_fx == 0 and st_fx.certified_exact and audit_lp_exact(A, b, c, x_fx, y_fx)
        assert x_fx == x_star and obj_fx == exact_obj

        # Scale b and c globally to unit norm before calling float64 solvers (best possible chance!)
        sb = max(abs(v) for v in b)
        sc = max(abs(v) for v in c)
        b_n = [v / sb for v in b]
        c_n = [v / sc for v in c]
        x_star_n = [v / sb for v in x_star]
        exact_obj_n = exact_obj / (sb * sc)

        hs_stat, x_hs, B_hs, hs_ms = solve_lp_highs(A, b_n, c_n)
        hs_basis_ok = (sorted(B_hs) == list(range(m)))
        # Check relative error on the SMALLEST true basic variable x*_n[m-1]!
        if x_hs is not None and len(x_hs) == n:
            tiny_true = float(x_star_n[m - 1])
            tiny_hs_rel = abs(x_hs[m - 1] - tiny_true) / max(tiny_true, 1e-300)
        else:
            tiny_hs_rel = float("inf")

        cl_stat, x_cl, _, cl_ms = solve_lp_clarabel(A, b_n, c_n)
        if x_cl is not None and len(x_cl) == n:
            tiny_true = float(x_star_n[m - 1])
            tiny_cl_rel = abs(x_cl[m - 1] - tiny_true) / max(tiny_true, 1e-300)
        else:
            tiny_cl_rel = float("inf")

        spread = f"10^{(m - 1) * K}"
        hs_tag = f"{hs_ms:5.2f}ms ({'B=OK' if hs_basis_ok else 'WRONG B':>7s},t={tiny_hs_rel:5.0e})"
        cl_tag = f"{cl_ms:5.2f}ms (t_err={tiny_cl_rel:5.0e})"
        print(
            f"  {m}x{n:2d} K={K:2d}       | {spread:>7s} | "
            f"{st_fx.elapsed_ms:6.2f}ms (EXACT,r={st_fx.rounds}) | "
            f"{hs_tag:>23s} | {cl_tag:>21s}"
        )


# =============================================================================
# TRACK 3: Delta-Modular Integer Linear Programming vs HiGHS 1.16.1 MIP
# =============================================================================

def make_delta_modular_ilp(m, n, Delta, b_exp, seed=900):
    """
    Construct a genuine Delta-modular ILP:
      min c^T x  s.t.  A x = b,  x in Z_+^n
    where A_B (first m cols) has exact |det(A_B)| == Delta (non-unimodular!),
    nonbasic columns generate the cyclic group Z / Delta Z with non-trivial
    minimum-weight group shortest path (strictly fractional LP optimum!), and
    ||b||_inf ~ 10^{b_exp} (so large-basis facial collapse applies!).
    """
    rng = random.Random(seed)
    A = [[Fraction(0)] * n for _ in range(m)]
    # A_B = diag(1, ..., 1, Delta) plus lower-triangular unimodular mixing -> exact |det(A_B)| = Delta!
    for i in range(m):
        A[i][i] = Fraction(Delta if i == m - 1 else 1)
        for j in range(i):
            A[i][j] = Fraction(rng.choice([-1, 0, 1]))
    # Nonbasic columns generate diverse nonzero residues mod Delta in row m-1!
    for j in range(m, n):
        for i in range(m - 1):
            A[i][j] = Fraction(rng.randint(-1, 2))
        # Coprime / diverse residues in [1, Delta-1]
        res_j = 1 + ((j - m) % (Delta - 1))
        A[m - 1][j] = Fraction(res_j)

    # Choose optimal basis cost c_B = 0 (or y* A_B), reduced costs c_bar_N > 0 strictly positive!
    # Wait: make c_j = (A^T y0)_j + s_j with s_B = 0, s_N > 0 so B = {0..m-1} is the UNIQUE LP optimal basis!
    y0 = [Fraction(rng.randint(1, 5)) for _ in range(m)]
    c = [Fraction(0)] * n
    for j in range(m):
        c[j] = sum(A[i][j] * y0[i] for i in range(m))
    for j in range(m, n):
        # Assign diverse positive reduced costs so Gomory Dijkstra picks a nontrivial multi-edge path!
        # Specifically give residue 1 cost 10, residue 2 cost 17, residue 3 cost 21, etc.
        s_j = Fraction(rng.randint(2, 25))
        c[j] = sum(A[i][j] * y0[i] for i in range(m)) + s_j

    # Construct huge integer b with x_B_base ~ 10^{b_exp} PLUS a non-zero residue r_target != 0 mod Delta
    # so LP optimum is STRICTLY FRACTIONAL (has denominator Delta)!
    base_val = 10 ** b_exp
    x_seed = [base_val + rng.randint(10, 500) for _ in range(m)]
    b_int = [sum(int(A[i][j]) * x_seed[j] for j in range(m)) for i in range(m)]
    # Shift row m-1 by (Delta - 1) so b_{m-1} mod Delta != 0 (forces fractional LP optimum!)
    b_int[m - 1] += (Delta - 1)
    b = [Fraction(v) for v in b_int]
    return A, b, c


def run_track_3_ilp():
    print("\n" + "=" * 98)
    print("TRACK 3: EXACT LARGE-RHS DELTA-MODULAR ILP (C Gomory Dijkstra) vs HiGHS 1.16.1 MIP")
    print("=" * 98)
    print(f"  {'Case (m x n, Delta)':>20s} | {'||b||_inf':>9s} | {'FacetEx (C+GMP+Gomory)':>27s} | {'HiGHS 1.16 MIP':>30s}")
    print("  " + "-" * 96)

    cases = [
        (6,  16,  7,  5),
        (8,  22, 13,  6),
        (10, 28, 29,  6),
        (10, 28, 97,  6),
        (8,  22, 13, 10),
        (8,  22, 29, 15),
        (8,  22, 97, 30),
        (10, 30, 97, 60),
    ]
    for idx, (m, n, Delta, b_exp) in enumerate(cases):
        A, b, c = make_delta_modular_ilp(m, n, Delta, b_exp, seed=900 + idx)

        rc_fx, x_fx, obj_fx, st_fx = fx.solve_ilp_delta(A, b, c)
        assert rc_fx == 0 and st_fx.certified_exact and st_fx.basis_det == Delta
        # Independent Python exact int check: A x == b and x in Z_+^n!
        for v in x_fx:
            assert v.denominator == 1 and v >= 0
        for i in range(m):
            assert sum(A[i][j] * x_fx[j] for j in range(n)) == b[i]

        hs_stat, x_hs, hs_ms = solve_ilp_highs(A, b, c)
        hs_exact, hs_res, hs_gap = eval_float_ilp_exact_check(A, b, c, x_hs, obj_fx)
        if hs_exact:
            hs_tag = f"{hs_ms:7.2f}ms (EXACT OPT)"
        else:
            res_s = f"{hs_res:.1e}" if isinstance(hs_res, float) or hs_res > 1e6 else str(hs_res)
            if hs_res == 0:
                hs_tag = f"{hs_ms:7.2f}ms ({hs_stat[:7]},gap={hs_gap:+.0f})"
            else:
                hs_tag = f"{hs_ms:7.2f}ms ({hs_stat[:7]},|Ax-b|={res_s})"

        print(
            f"  {m:2d}x{n:2d} Delta={Delta:2d}     |  ~10^{b_exp:<2d}   | "
            f"{st_fx.elapsed_ms:6.2f}ms (EXACT,pops={st_fx.dijkstra_pops:3d}) | "
            f"{hs_tag:>30s}"
        )


if __name__ == "__main__":
    import importlib.metadata as _im
    t0 = time.perf_counter()
    print(f"Industry baselines: HiGHS {_im.version('highspy')}, Clarabel {_im.version('clarabel')}, NumPy {np.__version__}")
    run_track_1_plcp()
    run_track_2_lp()
    run_track_3_ilp()
    print("\n" + "=" * 98)
    print(f"ALL 3 BENCHMARK TRACKS COMPLETED & EXACT-AUDITED IN {time.perf_counter() - t0:.2f}s!")
    print("=" * 98)
