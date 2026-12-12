"""
FacetEx v3.1 Verification & Multi-Scale Benchmark Suite:
Paper 5 Real-RAM SOCP Upgrades (`facetex/socp_exact.py`):
  - Part A: Theorem 3.1 Exact O(n^3) Single-Cone L_n Feasibility (zero sqrt) & Q(sqrt(D)) Optimization
  - Part B: Theorem 3.2 Native C11+GMP Accelerated L_n x R_+^p 4-Way Feasibility & Conic Farkas
  - Part C: Theorem 6.2 (Lorentz-IFR) Scale-Invariant Multi-Scale SOCP (10^10 .. 10^400)
            vs. Direct float64 NT-IPM and Rust Clarabel, with Zero-Trust SHA-256 Proof Verification!
"""

import json
import math
import os
import random
import sys
import time
from fractions import Fraction

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import facetex as fx
from facetex.socp_exact import (
    _f_dot,
    _f_mat_T,
    _f_mat_vec,
    _lorentz_J,
    _lorentz_J_dot,
    _solve_socp_nt_ipm,
)
from facetex.verify import verify_certificate_dict

try:
    import clarabel
    import numpy as np
    from scipy import sparse as sp
    HAS_CLARABEL = True
except Exception:
    HAS_CLARABEL = False


def _solve_clarabel_pure_socp(A_q, b_q, c_q, dims):
    """Run Rust Clarabel (float64) on min c^T x s.t. A x = b, x in prod L_{d_j}."""
    if not HAS_CLARABEL:
        return None
    t0 = time.perf_counter()
    try:
        m = len(A_q)
        N = sum(dims)
        A_f = np.array([[float(v) for v in row] for row in A_q], dtype=float)
        b_f = np.array([float(v) for v in b_q], dtype=float)
        c_f = np.array([float(v) for v in c_q], dtype=float)
        if not (np.all(np.isfinite(A_f)) and np.all(np.isfinite(b_f)) and np.all(np.isfinite(c_f))):
            return {"status": "OVERFLOW", "ms": (time.perf_counter() - t0) * 1000.0, "iters": 0}
        P = sp.csc_matrix((N, N), dtype=float)
        rows_c = []
        cols_c = []
        vals_c = []
        for i in range(m):
            for j in range(N):
                if A_f[i, j] != 0.0:
                    rows_c.append(i); cols_c.append(j); vals_c.append(A_f[i, j])
        for j in range(N):
            rows_c.append(m + j); cols_c.append(j); vals_c.append(-1.0)
        A_c = sp.csc_matrix((vals_c, (rows_c, cols_c)), shape=(m + N, N), dtype=float)
        b_c = np.concatenate([b_f, np.zeros(N, dtype=float)])
        cones = [clarabel.ZeroConeT(m)] + [clarabel.SecondOrderConeT(int(d)) for d in dims]
        settings = clarabel.DefaultSettings()
        settings.verbose = False
        settings.tol_gap_abs = 1e-10
        settings.tol_gap_rel = 1e-10
        settings.tol_feas = 1e-10
        solver = clarabel.DefaultSolver(P, c_f, A_c, b_c, cones, settings)
        sol = solver.solve()
        return {
            "status": str(sol.status),
            "ms": (time.perf_counter() - t0) * 1000.0,
            "iters": int(sol.iterations),
            "obj": float(sol.obj_val) if sol.obj_val is not None else float("nan"),
        }
    except Exception as exc:
        return {"status": f"ERROR({type(exc).__name__})", "ms": (time.perf_counter() - t0) * 1000.0, "iters": 0}


def _check_in_Ln(vec, strict=False):
    t = vec[0]
    u2 = _f_dot(vec[1:], vec[1:])
    if strict:
        return t > 0 and t * t > u2
    return t >= 0 and t * t >= u2


def _verify_farkas_Ln_Rp(A0, A1, b, z):
    """Independent exact rational verification of conic Farkas certificate:
    A0^T z in L_n, A1^T z >= 0, b^T z < 0."""
    A0_q = [[Fraction(v) for v in row] for row in A0]
    A1_q = [[Fraction(v) for v in row] for row in A1]
    b_q = [Fraction(v) for v in b]
    a0z = _f_mat_vec(_f_mat_T(A0_q), z)
    a1z = _f_mat_vec(_f_mat_T(A1_q), z)
    bz = _f_dot(b_q, z)
    assert _check_in_Ln(a0z), f"Farkas A0^T z not in L_n: {a0z}"
    assert all(v >= 0 for v in a1z), f"Farkas A1^T z not >= 0: {a1z}"
    assert bz < 0, f"Farkas b^T z not < 0: {bz}"


def _build_multiscale_ladder(spread_exp: int):
    """Paper 5 Suite 4A: 6-cone coupled L_3^6 multi-scale SOCP spanning 10^(+K) .. 10^(-K) (spread 10^(2K))."""
    K_exp = spread_exp // 2
    S = Fraction(10) ** K_exp
    dims = [3] * 6
    A_int = [
        [1,0,0, 1,1,0, 1,0,0, 0,1,0, 0,0,1, 1,0,0],
        [0,1,0, 0,1,1, 0,1,0, 1,0,0, 1,0,0, 0,1,0],
        [0,0,1, 1,0,1, 0,0,1, 0,0,1, 0,1,0, 0,0,1],
        [0,0,0, 2,0,1, 1,0,0, 1,1,0, 1,0,0, 0,1,1],
        [0,0,0, 0,2,0, 0,1,0, 0,1,1, 0,1,0, 1,0,0],
        [0,0,0, 1,0,2, 0,0,1, 1,0,1, 0,0,1, 0,1,0],
        [0,0,0, 1,1,0, 0,0,0, 2,0,1, 1,0,0, 1,0,1],
        [0,0,0, 0,1,1, 0,0,0, 0,2,0, 0,1,0, 0,1,1],
        [0,0,0, 1,0,1, 0,0,0, 1,0,2, 0,0,1, 1,1,0],
    ]
    A_q = [[Fraction(v) for v in row] for row in A_int]
    xt = [5*S, 1*S, 2*S, Fraction(0), Fraction(0), Fraction(0),
          Fraction(4), Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0),
          Fraction(3)/S, Fraction(1)/S, Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    yt = [2*S, -1*S, 1*S, Fraction(3), Fraction(1), Fraction(-2),
          Fraction(1)/S, Fraction(2)/S, Fraction(-1)/S]
    st = [Fraction(0), Fraction(0), Fraction(0), 4*S, 1*S, 1*S,
          Fraction(0), Fraction(0), Fraction(0), Fraction(5), Fraction(2), Fraction(1),
          Fraction(0), Fraction(0), Fraction(0), Fraction(3)/S, Fraction(0), Fraction(1)/S]
    b_q = _f_mat_vec(A_q, xt)
    ATy = _f_mat_vec(_f_mat_T(A_q), yt)
    c_q = [ATy[j] + st[j] for j in range(18)]
    return A_q, b_q, c_q, dims


def _build_1e400_hybrid(core_type: str):
    """Paper 5 Suite 4B/4C: 10^400 spread (10^+200 down to 10^-200) coupled to an irreducible core:
      - 'single_sqrt5': 1 surviving cone L_3 with exact Q(sqrt(5)) boundary optimum
      - 'S6'          : 2 surviving cones L_3^2 with Galois group S_6 (Paper 5 Theorem 4.1)
      - 'S12'         : 3 surviving cones L_3^3 with Galois group S_12 (1D Weber, Paper 5 Sec 4)
    """
    S2 = Fraction(10) ** 200
    y0_top = [2 * S2, -1 * S2, 1 * S2]
    if core_type == "single_sqrt5":
        A_int = [
            [1,0,0, 1,1,0, 0,1,0],
            [0,1,0, 0,1,1, 0,0,1],
            [0,0,1, 1,0,1, 0,0,0],
            [0,0,0, 2,0,0, 1,0,0],
        ]
        A_q = [[Fraction(v) for v in row] for row in A_int]
        b_q = [5*S2, 1*S2, 2*S2, Fraction(5)/S2]
        c_q = [sum(A_q[r][j] * y0_top[r] for r in range(3)) for j in range(9)]
        c_q[3] += 4*S2; c_q[4] += 1*S2; c_q[5] += 1*S2
        c_q[7] += Fraction(1)/S2; c_q[8] += Fraction(2)/S2
        return A_q, b_q, c_q, [3, 3, 3]
    if core_type == "S6":
        A_int = [
            [1,0,0, 1,1,0, 0,1,0, 0,0,0],
            [0,1,0, 0,1,1, 0,0,1, 0,1,0],
            [0,0,1, 1,0,1, 0,0,0, 0,0,1],
            [0,0,0, 2,0,0, 1,0,0, 1,0,0],
            [0,0,0, 0,2,0, 0,1,0, 0,-1,0],
            [0,0,0, 0,0,2, 0,0,1, 0,0,-2],
        ]
        A_q = [[Fraction(v) for v in row] for row in A_int]
        b_q = [5*S2, 1*S2, 2*S2, Fraction(5)/S2, Fraction(4)/S2, Fraction(4)/S2]
        c_q = [sum(A_q[r][j] * y0_top[r] for r in range(3)) for j in range(12)]
        c_q[3] += 4*S2; c_q[4] += 1*S2; c_q[5] += 1*S2
        c_q[9] += Fraction(1)/S2
        return A_q, b_q, c_q, [3, 3, 3, 3]
    if core_type == "S12":
        A_int = [
            [1,0,0, 1,1,0, 0,1,0, 0,0,0, 0,0,0],
            [0,1,0, 0,1,1, 0,0,1, 0,1,0, 0,0,0],
            [0,0,1, 1,0,1, 0,0,0, 0,0,1, 0,1,0],
            [0,0,0, 2,0,0, 0,0,1, 0,0,0, 0,0,0],
            [0,0,0, 0,2,0, 0,0,0, 0,0,1, 0,0,0],
            [0,0,0, 0,0,2, 0,0,0, 0,0,0, 0,0,1],
            [0,0,0, 1,1,0, 0,1,0, 0,-1,0, 0,0,0],
            [0,0,0, 0,1,1, 0,1,0, 0,0,0, 0,-1,0],
        ]
        A_q = [[Fraction(v) for v in row] for row in A_int]
        b_q = [5*S2, 1*S2, 2*S2, Fraction(1)/S2, Fraction(2)/S2, Fraction(1)/S2, Fraction(1)/S2, Fraction(3)/S2]
        c_q = [sum(A_q[r][j] * y0_top[r] for r in range(3)) for j in range(15)]
        c_q[3] += 4*S2; c_q[4] += 1*S2; c_q[5] += 1*S2
        for idx_t in (6, 9, 12):
            c_q[idx_t] += Fraction(1)/S2
        return A_q, b_q, c_q, [3, 3, 3, 3, 3]
    raise ValueError(core_type)


def test_part_a_theorem_3_1():
    print("\n--- PART A: Paper 5 Theorem 3.1 (Exact Single-Cone L_n Solver) ---")
    # 11 exact 4-way feasibility cases (zero sqrt)
    feas_cases = [
        ("A_hyperbolic_strict", [[0, 1, 0]], [2], "STRICTLY_FEASIBLE"),
        ("B_parabolic_strict", [[1, -1, 0]], [2], "STRICTLY_FEASIBLE"),
        ("B_parabolic_strong_inf", [[1, -1, 0]], [-1], "STRONGLY_INFEASIBLE"),
        ("C_weak_inf", [[1, -1, 0], [0, 0, 1]], [0, 1], "WEAKLY_INFEASIBLE"),
        ("C_null_ray_bdry", [[1, -1, 0], [0, 0, 1]], [0, 0], "BOUNDARY_FEASIBLE"),
        ("C_elliptic_strict", [[1, 0, 0]], [5], "STRICTLY_FEASIBLE"),
        ("C_elliptic_bdry", [[1, 0, 0], [0, 1, 0]], [3, 3], "BOUNDARY_FEASIBLE"),
        ("C_elliptic_zero", [[1, 0, 0]], [0], "BOUNDARY_FEASIBLE"),
        ("C_elliptic_inf", [[1, 0, 0]], [-2], "STRONGLY_INFEASIBLE"),
        ("Singleton_strict", [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [5, 3, 2], "STRICTLY_FEASIBLE"),
        ("Affine_inconsistent", [[1, 0, 0], [1, 0, 0]], [1, 2], "STRONGLY_INFEASIBLE"),
        ("L1_strict", [[1]], [3], "STRICTLY_FEASIBLE"),
        ("L1_out", [[1]], [-1], "STRONGLY_INFEASIBLE"),
    ]
    for name, A, b, expected in feas_cases:
        res = fx.solve_single_cone_socp(A, b)
        assert res.feas_status == expected, f"{name}: got {res.feas_status}, expected {expected}"
        if expected in ("STRICTLY_FEASIBLE", "BOUNDARY_FEASIBLE"):
            assert res.x_feas is not None
            A_q = [[Fraction(v) for v in row] for row in A]
            b_q = [Fraction(v) for v in b]
            assert all(_f_dot(A_q[i], res.x_feas) == b_q[i] for i in range(len(A)))
            assert _check_in_Ln(res.x_feas, strict=(expected == "STRICTLY_FEASIBLE"))
    print(f"[PASS] A1: {len(feas_cases)}/{len(feas_cases)} single-cone 4-way feasibility cases (ZERO sqrt)")

    # 9 exact optimization cases in Q(sqrt(D)) + exact rational inner certs
    opt_cases = [
        ("A_hyp_sqrt5", [[0, 1, 0], [0, 0, 1]], [1, 2], [1, 0, 0], "OPTIMAL", Fraction(5)),
        ("A_hyp_pythagorean", [[0, 1, 0], [0, 0, 1]], [3, 4], [1, 0, 0], "OPTIMAL", Fraction(25)),
        ("A_hyp_unbounded", [[0, 1, 0]], [1], [-1, 0, 0], "UNBOUNDED", None),
        ("A_hyp_unbounded_angle", [[0, 0, 1]], [1], [1, -2, 0], "UNBOUNDED", None),
        ("A_hyp_finite_unattained", [[0, 0, 1]], [1], [1, -1, 0], "FINITE_UNATTAINED", None),
        ("A_hyp_apex", [[0, 0, 1]], [0], [2, 1, 0], "OPTIMAL", Fraction(0)),
        ("B_parabolic_rational", [[1, -1, 0]], [2], [1, 1, 4], "OPTIMAL", Fraction(0)),
        ("C_elliptic_sqrt", [[1, 0, 0]], [5], [0, 1, 2], "OPTIMAL", Fraction(5)),
        ("C_elliptic_const", [[1, 0, 0]], [5], [3, 0, 0], "OPTIMAL", Fraction(0)),
    ]
    for name, A, b, c, exp_st, exp_rad in opt_cases:
        res = fx.solve_single_cone_socp(A, b, c)
        assert res.opt_status == exp_st, f"{name}: got {res.opt_status}, expected {exp_st}"
        A_q = [[Fraction(v) for v in row] for row in A]
        b_q = [Fraction(v) for v in b]
        c_q = [Fraction(v) for v in c]
        if exp_st == "OPTIMAL":
            # Verify exact algebraic KKT in Q(sqrt(D))
            assert res.x_base is not None and res.x_rad is not None
            assert all(_f_dot(A_q[i], res.x_base) == b_q[i] for i in range(len(A)))
            assert all(_f_dot(A_q[i], res.x_rad) == 0 for i in range(len(A)))
            if res.s_base is not None and res.y_base is not None:
                AT = _f_mat_T(A_q)
                ATyb = _f_mat_vec(AT, res.y_base)
                ATyr = _f_mat_vec(AT, res.y_rad)
                assert all(ATyb[j] + res.s_base[j] == c_q[j] for j in range(len(c)))
                assert all(ATyr[j] + res.s_rad[j] == 0 for j in range(len(c)))
                # Exact algebraic complementarity x* . s* == 0 in Q(sqrt(D))!
                xs_b = _f_dot(res.x_base, res.s_base) + res.rad_arg * _f_dot(res.x_rad, res.s_rad)
                xs_r = _f_dot(res.x_base, res.s_rad) + _f_dot(res.x_rad, res.s_base)
                assert xs_b == 0 and xs_r == 0, f"{name}: non-zero algebraic gap ({xs_b}, {xs_r})"
                # Verify exact rational inner certificate!
                xc, yc, sc = res.x_rational_cert, res.y_rational_cert, res.s_rational_cert
                assert all(_f_dot(A_q[i], xc) == b_q[i] for i in range(len(A)))
                ATyc = _f_mat_vec(AT, yc)
                assert all(ATyc[j] + sc[j] == c_q[j] for j in range(len(c)))
                assert _check_in_Ln(xc) and _check_in_Ln(sc)
                assert res.cert_gap <= 1e-24, f"{name}: cert_gap too large {res.cert_gap}"
        elif exp_st == "UNBOUNDED":
            r = res.unbounded_ray
            assert all(_f_dot(A_q[i], r) == 0 for i in range(len(A)))
            assert _check_in_Ln(r) and _f_dot(c_q, r) < 0
    # Extreme 10^400 single-cone Q(sqrt(5)) test!
    S400 = Fraction(10) ** 400
    r_big = fx.solve_single_cone_socp([[0, 1, 0], [0, 0, 1]], [S400, 2 * S400], [1, 0, 0])
    assert r_big.opt_status == "OPTIMAL" and _check_in_Ln(r_big.x_rational_cert) and _check_in_Ln(r_big.s_rational_cert)
    assert r_big.cert_gap <= 1e-24
    print(f"[PASS] A2: {len(opt_cases)}/{len(opt_cases)} exact Q(sqrt(D)) optimization + 10^400 extreme single-cone PASS (cert_gap={r_big.cert_gap:.2e})")


def test_part_b_theorem_3_2():
    print("\n--- PART B: Paper 5 Theorem 3.2 (Native C11+GMP L_n x R_+^p Feasibility & Farkas) ---")
    cases = [
        # 1. Strictly feasible (mu* < 1)
        ("strict_interior", [[1, 0, 0], [0, 1, 0]], [[1], [0]], [5, 1], "STRICTLY_FEASIBLE"),
        # 2. Boundary feasible at t=0 only (no tau > 0)
        ("bdry_t0_only", [[1, 0, 0], [0, 0, 0]], [[0], [1]], [0, 2], "BOUNDARY_FEASIBLE"),
        # 3. Strongly infeasible (no tau > 0 and t=0 infeasible)
        ("strong_inf_notau", [[1, 0, 0], [0, 1, 0]], [[0], [0]], [0, 1], "STRONGLY_INFEASIBLE"),
        # 4. Strongly infeasible (mu* > 1)
        ("strong_inf_mu_gt_1", [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[0], [0], [0]], [2, 3, 4], "STRONGLY_INFEASIBLE"),
        # 5. Boundary feasible (mu* == 1, tau0 > 0)
        ("bdry_mu_eq_1", [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[0], [0], [0]], [5, 3, 4], "BOUNDARY_FEASIBLE"),
        # 6. Weakly infeasible (Subcase 3b-i: t - u1 = 0, u2 - x1 = 1 -> wait: t - u1 = 0, u2 = 1 -> weak inf!)
        ("weak_inf_3bi", [[1, -1, 0], [0, 0, 1]], [[0], [0]], [0, 1], "WEAKLY_INFEASIBLE"),
        # 7. Strongly infeasible (Subcase 3b-ii: t - u1 = -1, x1 >= 0 -> separated!)
        ("strong_inf_3bii", [[1, -1, 0], [0, 0, 1]], [[1], [0]], [-1, 1], "STRONGLY_INFEASIBLE"),
    ]
    for name, A0, A1, b, exp_st in cases:
        res = fx.certify_single_cone_lp_feasibility(A0, A1, b, use_native_core=True)
        res_py = fx.certify_single_cone_lp_feasibility(A0, A1, b, use_native_core=False)
        assert res.status == exp_st, f"{name}: native got {res.status}, expected {exp_st}"
        assert res_py.status == exp_st, f"{name}: py got {res_py.status}, expected {exp_st}"
        A0_q = [[Fraction(v) for v in row] for row in A0]
        A1_q = [[Fraction(v) for v in row] for row in A1]
        b_q = [Fraction(v) for v in b]
        if exp_st in ("STRICTLY_FEASIBLE", "BOUNDARY_FEASIBLE"):
            x0 = [res.t] + res.u
            assert _check_in_Ln(x0, strict=(exp_st == "STRICTLY_FEASIBLE"))
            assert all(v >= 0 for v in res.x1)
            lhs = [_f_dot(A0_q[i], x0) + _f_dot(A1_q[i], res.x1) for i in range(len(b))]
            assert lhs == b_q, f"{name}: equality residual!"
        elif exp_st == "STRONGLY_INFEASIBLE":
            assert res.farkas_z is not None, f"{name}: missing exact Farkas certificate!"
            _verify_farkas_Ln_Rp(A0, A1, b, res.farkas_z)
        elif exp_st == "WEAKLY_INFEASIBLE":
            assert res.base_point is not None and res.asymptotic_ray is not None
            # Verify base + lam * ray satisfies equality for all lam and dist -> 0
            A_cat = [A0_q[i] + A1_q[i] for i in range(len(b))]
            assert [_f_dot(A_cat[i], res.base_point) for i in range(len(b))] == b_q
            assert [_f_dot(A_cat[i], res.asymptotic_ray) for i in range(len(b))] == [Fraction(0)] * len(b)
    print(f"[PASS] B1: {len(cases)}/{len(cases)} structured L_n x R_+^p 4-way cases + exact conic Farkas PASS")

    # 20 random L_4 x R_+^3 cross-checked (native C11+GMP vs pure Python)
    rng = random.Random(202605)
    for trial in range(20):
        m, n, p = 3, 4, 3
        A0 = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(m)]
        A1 = [[rng.randint(-3, 3) for _ in range(p)] for _ in range(m)]
        b = [rng.randint(-4, 4) for _ in range(m)]
        r_nat = fx.certify_single_cone_lp_feasibility(A0, A1, b, use_native_core=True)
        r_py = fx.certify_single_cone_lp_feasibility(A0, A1, b, use_native_core=False)
        assert r_nat.status == r_py.status, f"Random trial {trial}: native={r_nat.status} vs py={r_py.status}"
        if r_nat.status == "STRONGLY_INFEASIBLE" and r_nat.farkas_z is not None:
            _verify_farkas_Ln_Rp(A0, A1, b, r_nat.farkas_z)
    print("[PASS] B2: 20/20 random L_4 x R_+^3 exact native-vs-Python cross-check PASS")

    # Large-p native C11+GMP acceleration test: L_5 x R_+^30 (exponential 2^30 for naive active-set!)
    m_big, n_big, p_big = 6, 5, 30
    rng_big = random.Random(777)
    A0_big = [[rng_big.randint(-2, 2) for _ in range(n_big)] for _ in range(m_big)]
    A1_big = [[rng_big.randint(-2, 2) if rng_big.random() < 0.35 else 0 for _ in range(p_big)] for _ in range(m_big)]
    # Plant a strictly feasible solution so we also verify exact rational recovery
    x0_true = [Fraction(4), Fraction(1), Fraction(-1), Fraction(1), Fraction(0)]
    x1_true = [Fraction(rng_big.randint(0, 2)) for _ in range(p_big)]
    b_big = [
        sum(Fraction(A0_big[i][j]) * x0_true[j] for j in range(n_big))
        + sum(Fraction(A1_big[i][j]) * x1_true[j] for j in range(p_big))
        for i in range(m_big)
    ]
    r_large = fx.certify_single_cone_lp_feasibility(A0_big, A1_big, b_big, use_native_core=True)
    assert r_large.status == "STRICTLY_FEASIBLE" and r_large.used_native_core
    assert _check_in_Ln([r_large.t] + r_large.u, strict=True)
    assert all(v >= 0 for v in r_large.x1)
    print(f"[PASS] B3: Large-p native C11+GMP acceleration (L_5 x R_+^30): {r_large.status} in {r_large.elapsed_ms:.2f} ms (native_core={r_large.used_native_core})")
    return {"large_p30_ms": round(r_large.elapsed_ms, 3)}


def test_part_c_theorem_6_2():
    print("\n--- PART C: Paper 5 Theorem 6.2 (Lorentz-IFR Multi-Scale 10^10 .. 10^400) ---")
    bench_ladder = []
    ifr_iters_set = set()
    for exp in (10, 30, 60, 150, 300):
        A_q, b_q, c_q, dims = _build_multiscale_ladder(exp)
        res = fx.solve_socp_multiscale(A_q, b_q, c_q, dims)
        assert res.status == "CERTIFIED_EXACT_Q", f"1e{exp}: got {res.status}"
        assert res.certified_exact and res.exact_zero_residuals, f"1e{exp}: residuals not exact zero!"
        assert res.certificate is not None
        ok_cert, msg_cert = verify_certificate_dict(res.certificate)
        assert ok_cert, f"1e{exp}: zero-trust cert FAILED: {msg_cert}"
        ifr_iters_set.add(res.iters)

        # Direct float64 NT-IPM baseline
        try:
            A_f = [[float(v) for v in row] for row in A_q]
            b_f = [float(v) for v in b_q]
            c_f = [float(v) for v in c_q]
            if all(math.isfinite(v) for v in b_f) and all(math.isfinite(v) for v in c_f):
                t_dir = time.perf_counter()
                d_res = _solve_socp_nt_ipm(A_f, b_f, c_f, dims, tol=1e-10, max_iter=100)
                dir_st = f"{d_res['status']} ({d_res['iters']} it)"
                dir_ms = (time.perf_counter() - t_dir) * 1000.0
            else:
                dir_st = "OVERFLOW"
                dir_ms = 0.0
        except OverflowError:
            dir_st = "OVERFLOW"
            dir_ms = 0.0

        cl = _solve_clarabel_pure_socp(A_q, b_q, c_q, dims)
        cl_str = f"{cl['status']} ({cl['iters']} it, {cl['ms']:.2f}ms)" if cl else "N/A"
        print(f"[PASS] C1 Spread 1e{exp:>3d}: Lorentz-IFR {res.status} ({res.iters} it, {res.rounds} rds, "
              f"{res.elapsed_ms:.2f}ms, gap=0) | Direct NT-IPM: {dir_st} | Clarabel: {cl_str}")
        bench_ladder.append({
            "spread": f"1e{exp}",
            "ifr_status": res.status,
            "ifr_iters": res.iters,
            "ifr_rounds": res.rounds,
            "ifr_ms": round(res.elapsed_ms, 2),
            "zero_trust_ok": ok_cert,
            "direct_nt_ipm": dir_st,
            "clarabel": cl["status"] if cl else "N/A",
            "clarabel_iters": cl["iters"] if cl else None,
        })

    assert len(ifr_iters_set) == 1, f"Expected strictly spread-invariant Newton steps, got {ifr_iters_set}"
    print(f"[PASS] C1 Invariance Check: Strictly spread-invariant Newton steps = {next(iter(ifr_iters_set))} across 1e10..1e300!")

    # 1e400 extreme-scale hybrids (1-cone sqrt(5), S_6 core, S_12 core) with ZERO-TRUST SHA-256 certs!
    bench_hybrids = []
    for core_type, exp_blocks, exp_status in (
        ("single_sqrt5", 1, "CERTIFIED_EXACT_SINGLE_CONE"),
        ("S6", 2, "CERTIFIED_NATIVE_Q"),
        ("S12", 3, "CERTIFIED_NATIVE_Q"),
    ):
        A_q, b_q, c_q, dims = _build_1e400_hybrid(core_type)
        res = fx.solve_socp_multiscale(A_q, b_q, c_q, dims, certify_boundary_with_native=True, core_cert_gap_tol=1e-7)
        assert res.status == exp_status, f"1e400 {core_type}: got {res.status}, expected {exp_status}"
        assert res.certified_exact, f"1e400 {core_type}: certified_exact is False!"
        assert res.surviving_boundary_blocks == exp_blocks
        assert res.certificate is not None
        ok_cert, msg_cert = verify_certificate_dict(res.certificate)
        assert ok_cert, f"1e400 {core_type}: ZERO-TRUST SHA-256 VERIFIER FAILED: {msg_cert}"
        S2 = Fraction(10) ** 200
        if core_type == "single_sqrt5":
            assert res.single_cone_exact is not None and res.single_cone_exact.rad_arg == Fraction(5)
        elif core_type == "S6":
            z_rec = float(res.x[9] * S2)
            assert abs(z_rec - 1.4380927250671036) < 1e-5, f"S6 root drift: {z_rec}"
        elif core_type == "S12":
            x_rec = float(res.x[7] * S2)
            assert abs(x_rec - 1.207407539348989) < 1e-4, f"S12 root drift: {x_rec}"
        cl = _solve_clarabel_pure_socp(A_q, b_q, c_q, dims)
        print(f"[PASS] C2 1e400 Hybrid ({core_type:>12s}): {res.status} | {res.iters} it, {res.rounds} rds, "
              f"{res.elapsed_ms:.2f}ms | Zero-Trust: {msg_cert} | Clarabel: {cl['status'] if cl else 'N/A'}")
        bench_hybrids.append({
            "core": core_type,
            "spread": "1e400",
            "status": res.status,
            "surviving_cones": res.surviving_boundary_blocks,
            "iters": res.iters,
            "rounds": res.rounds,
            "ms": round(res.elapsed_ms, 2),
            "rel_gap": res.certified_gap,
            "zero_trust_ok": ok_cert,
            "clarabel": cl["status"] if cl else "N/A",
        })

    # Dovetailing zero-false-positive reject-and-retry test!
    A_q, b_q, c_q, dims = _build_multiscale_ladder(30)
    # Force wrong mis-lock on Attempt 1 (lock block 1 as INTERIOR and block 0 as ZERO!)
    res_dt = fx.solve_socp_multiscale(A_q, b_q, c_q, dims, dovetail=True, _force_first_attempt_mislock=([1], [0]))
    assert res_dt.status == "CERTIFIED_EXACT_Q" and res_dt.attempts == 2 and res_dt.certified_exact
    ok_dt, _ = verify_certificate_dict(res_dt.certificate)
    assert ok_dt
    print(f"[PASS] C3 Dovetailing Zero-False-Positive Reject-and-Retry: Attempt 1 rejected -> Attempt {res_dt.attempts} {res_dt.status}!")
    return {"ladder": bench_ladder, "hybrids_1e400": bench_hybrids, "dovetail_attempts": res_dt.attempts}


def run_all():
    print("=" * 80)
    print(f"FacetEx v{fx.__version__} — Paper 5 Real-RAM SOCP & Lorentz-IFR Verification Suite")
    print("=" * 80)
    t_all = time.perf_counter()
    test_part_a_theorem_3_1()
    b_stats = test_part_b_theorem_3_2()
    c_stats = test_part_c_theorem_6_2()
    total_ms = (time.perf_counter() - t_all) * 1000.0
    out = {
        "facetex_version": fx.__version__,
        "paper5_doi": "10.5281/zenodo.25121480",
        "total_suite_ms": round(total_ms, 2),
        "theorem_3_2": b_stats,
        "theorem_6_2": c_stats,
    }
    out_path = os.path.join(os.path.dirname(__file__), "results_socp_v31_realram.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print("=" * 80)
    print(f"ALL FACETEX v{fx.__version__} PAPER 5 REAL-RAM SOCP TESTS PASSED in {total_ms:.1f} ms!")
    print(f"Saved benchmark JSON -> {out_path}")
    print("=" * 80)


if __name__ == "__main__":
    run_all()
