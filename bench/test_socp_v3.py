"""
FacetEx v3.0 Step 3 Verification & Benchmark Suite:
Exact Facial-Reduction SOCP (`src/fx_socp.c`) + Zero-Trust `FacetEx-SOCP-Cert-v1`
vs. Rust Clarabel.
"""

import copy
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

import numpy as np

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import facetex as fx
from facetex.verify import build_socp_certificate_dict, verify_certificate_dict

try:
    import clarabel
    from scipy import sparse as sp
    HAS_CLARABEL = True
except Exception:
    HAS_CLARABEL = False


def solve_clarabel_std_socp(m, n, n_lin, cone_dims, a_rows, a_cols, a_vals, b, c):
    """Solve min c^T x s.t. A x = b, x in R_+^{n_lin} x prod Q_{k_q} with Rust Clarabel."""
    if not HAS_CLARABEL:
        return None
    t0 = time.perf_counter()
    P = sp.csc_matrix((n, n), dtype=float)
    q = np.array([float(v) for v in c], dtype=float)
    # Clarabel form: A_c x + s = b_c, s in cones
    # Equality: A x + s_eq = b, s_eq in ZeroCone(m)
    # Conic x: -I x + s_k = 0, s_k in R_+^{n_lin} x prod Q_{k_q}
    rows_c = [int(r) for r in a_rows] + [m + j for j in range(n)]
    cols_c = [int(col) for col in a_cols] + [j for j in range(n)]
    vals_c = [float(v) for v in a_vals] + [-1.0 for _ in range(n)]
    A_c = sp.csc_matrix((vals_c, (rows_c, cols_c)), shape=(m + n, n), dtype=float)
    b_c = np.array([float(v) for v in b] + [0.0] * n, dtype=float)

    cones = []
    if m > 0:
        cones.append(clarabel.ZeroConeT(m))
    if n_lin > 0:
        cones.append(clarabel.NonnegativeConeT(n_lin))
    for k in cone_dims:
        cones.append(clarabel.SecondOrderConeT(int(k)))

    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-11
    settings.tol_gap_rel = 1e-11
    settings.tol_feas = 1e-11
    solver = clarabel.DefaultSolver(P, q, A_c, b_c, cones, settings)
    sol = solver.solve()
    ms = (time.perf_counter() - t0) * 1000.0
    return {
        "status": str(sol.status),
        "obj": float(sol.obj_val) if sol.obj_val is not None else float("nan"),
        "ms": ms,
        "iters": int(sol.iterations),
    }


def check_and_verify(name, m, n, n_lin, cone_dims, a_rows, a_cols, a_vals, b, c,
                     expect_status="OPTIMAL", cert_gap_tol=1e-7):
    res = fx.solve_socp(m, n, n_lin, cone_dims, a_rows, a_cols, a_vals, b, c, cert_gap_tol=cert_gap_tol)
    assert res.certified_exact, f"[{name}] NOT certified exact! status={res.status_name} gap={res.certified_gap}"
    assert res.status_name == expect_status, f"[{name}] Expected {expect_status}, got {res.status_name}"
    cert = build_socp_certificate_dict(m, n, n_lin, cone_dims, a_rows, a_cols, a_vals, b, c, res, cert_gap_tol=cert_gap_tol)
    ok, msg = verify_certificate_dict(cert)
    assert ok, f"[{name}] Zero-trust verifier FAILED: {msg}"
    return res, cert, msg


def run_all():
    print("=" * 78)
    print("FacetEx v3.0 Step 3 — Exact Facial-Reduction SOCP Verification & Benchmark")
    print("=" * 78)
    passed = 0
    total = 0
    bench_rows = []

    # ------------------------------------------------------------------
    # TEST 1: Classic Lorentz Cone Q_3 (analytic opt = sqrt(3^2+4^2) = 5)
    #   min x0   s.t. x1 = 3, x2 = 4, (x0, x1, x2) in Q_3
    # ------------------------------------------------------------------
    total += 1
    res, _, msg = check_and_verify(
        "T1_classic_Q3",
        m=2, n=3, n_lin=0, cone_dims=[3],
        a_rows=[0, 1], a_cols=[1, 2], a_vals=[1, 1],
        b=[3, 4], c=[1, 0, 0],
    )
    assert abs(float(res.primal_objective) - 5.0) < 1e-7
    cl = solve_clarabel_std_socp(2, 3, 0, [3], [0, 1], [1, 2], [1, 1], [3, 4], [1, 0, 0])
    print(f"[PASS] T1 Classic Q3: obj={float(res.primal_objective):.8f} (exact 5), "
          f"fx={res.elapsed_ms:.2f}ms ({res.ipm_iters}it), clarabel={cl['ms']:.2f}ms | {msg}")
    passed += 1

    # ------------------------------------------------------------------
    # TEST 2: Multi-cone Mixed Linear + Lorentz SOCP (R_+^4 x Q_3 x Q_5)
    # ------------------------------------------------------------------
    total += 1
    # min 2*t1 + 3*t2 + l0 + 2*l1  s.t.
    #   l0 + l2 = 2, l1 + l3 = 3,
    #   u1_1 - l0 = 1, u1_2 + l1 = 2,
    #   u2_1 = 1, u2_2 = 2, u2_3 - l0 = 0, u2_4 - l1 = 1
    # vars: [l0,l1,l2,l3 | t1,u11,u12 | t2,u21,u22,u23,u24] (n=12, n_lin=4, cones=[3,5])
    a_r = [0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 6, 7, 7]
    a_c = [0, 2, 1, 3, 5, 0, 6, 1, 8, 9, 10, 0, 11, 1]
    a_v = [1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1]
    b2  = [2, 3, 1, 2, 1, 2, 0, 1]
    c2  = [1, 2, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0]
    res2, _, msg2 = check_and_verify("T2_multicone", 8, 12, 4, [3, 5], a_r, a_c, a_v, b2, c2)
    cl2 = solve_clarabel_std_socp(8, 12, 4, [3, 5], a_r, a_c, a_v, b2, c2)
    assert abs(float(res2.primal_objective) - cl2["obj"]) < 1e-6
    print(f"[PASS] T2 Multi-Cone (R_+^4 x Q_3 x Q_5): obj={float(res2.primal_objective):.7f} "
          f"(Clarabel {cl2['obj']:.7f}), fx={res2.elapsed_ms:.2f}ms, cl={cl2['ms']:.2f}ms")
    passed += 1

    # ------------------------------------------------------------------
    # TEST 3: Slater-Failing Degenerate SOCP — Zero-Face Exposure (Q_4 -> {0})
    #   Cone 0 (Q_4): forced to {0} via 2*x0 + x1 = 0 (since (2,1,0,0) in int(Q_4)!)
    #   Cone 1 (Q_3): active min t1 s.t. u1 - x2 = 3, u2 + x3 = 4
    # ------------------------------------------------------------------
    total += 1
    a_r3 = [0, 0, 1, 1, 2, 2]
    a_c3 = [0, 1, 5, 2, 6, 3]
    a_v3 = [2, 1, 1, -1, 1, 1]
    b3   = [0, 3, 4]
    c3   = [0, -10, 5, -7, 1, 0, 0]
    res3, _, msg3 = check_and_verify("T3_slater_zero_face", 3, 7, 0, [4, 3], a_r3, a_c3, a_v3, b3, c3)
    assert res3.fr_rounds >= 1 and res3.cones_zeroed == 1
    assert all(res3.x[j] == 0 for j in range(4))
    assert abs(float(res3.primal_objective) - 5.0) < 1e-7
    cl3 = solve_clarabel_std_socp(3, 7, 0, [4, 3], a_r3, a_c3, a_v3, b3, c3)
    print(f"[PASS] T3 Slater-Failing Zero-Face: fr_rounds={res3.fr_rounds}, cones_zeroed={res3.cones_zeroed}, "
          f"obj={float(res3.primal_objective):.7f}, fx={res3.elapsed_ms:.2f}ms | "
          f"Clarabel: status={cl3['status']} obj={cl3['obj']:.7f}")
    bench_rows.append({"name": "Slater_ZeroFace_Q4xQ3", "fx_ms": res3.elapsed_ms, "fx_gap": res3.certified_gap,
                       "fr_rounds": res3.fr_rounds, "cl_status": cl3["status"], "cl_ms": cl3["ms"]})
    passed += 1

    # ------------------------------------------------------------------
    # TEST 4: Classic Pataki Non-Attainment Slater-Failing SOCP (Q_3 -> R_+ ray!)
    #   min x2  s.t.  x0 - x1 = 0, x0 + x1 = 2, (x0, x1, x2) in Q_3
    #   (Dual optimum is UNATTAINED at mu=0; FR collapses Q_3 -> tau*(1,1,0)
    #    and lifts epsilon-optimal exact dual with ZERO gap degradation!)
    # ------------------------------------------------------------------
    total += 1
    a_r4 = [0, 0, 1, 1]
    a_c4 = [0, 1, 0, 1]
    a_v4 = [1, -1, 1, 1]
    b4   = [0, 2]
    c4   = [0, 0, 1]
    res4, _, msg4 = check_and_verify("T4_pataki_ray_collapse", 2, 3, 0, [3], a_r4, a_c4, a_v4, b4, c4)
    assert res4.fr_rounds >= 1 and res4.cones_collapsed == 1
    assert res4.x[0] == 1 and res4.x[1] == 1 and res4.x[2] == 0
    cl4 = solve_clarabel_std_socp(2, 3, 0, [3], a_r4, a_c4, a_v4, b4, c4)
    print(f"[PASS] T4 Pataki Non-Attainment Ray-Collapse (Q_3->R_+): x={[float(v) for v in res4.x]}, "
          f"fr_rounds={res4.fr_rounds}, cones_collapsed={res4.cones_collapsed}, "
          f"exact_gap={res4.certified_gap:.2e}, fx={res4.elapsed_ms:.2f}ms | "
          f"Clarabel: status={cl4['status']} obj={cl4['obj']:.3e} ({cl4['iters']}it)")
    bench_rows.append({"name": "Pataki_NonAttainment_Q3", "fx_ms": res4.elapsed_ms, "fx_gap": res4.certified_gap,
                       "fr_rounds": res4.fr_rounds, "cl_status": cl4["status"], "cl_ms": cl4["ms"]})
    passed += 1

    # ------------------------------------------------------------------
    # TEST 5: Multi-Round Cascading FR + Pair-Row Hidden Exposure!
    #   Row 0: x0 + x3 = 1   (x0..x2 in Q_3, x3..x5 in Q_3)
    #   Row 1: x0 - x1 + x3 = 1  -> pair diff (Row 0 - Row 1) gives x1 = 0? No:
    #   Let's make Row 0: x0 - x1 + x3 = 1, Row 1: x3 = 1  (with x3 in R_+, x0..x2 in Q_3, x4..x6 in Q_3)
    #   Better:
    #     vars: [l0 | a0,a1,a2 | b0,b1,b2] (n=7, n_lin=1, cones=[3,3])
    #     Row 0: 2*l0 + a0 - a1 = 2
    #     Row 1: l0 + a0 - a1 = 2  -> (Row 0 - Row 1) = l0 = 0! (Pair-row exposure zeros l0!)
    #     Wait: if Row 0 = l0 + a0 - a1 = 0 AND Row 1 = l0 = 0 -> round 1 zeros l0, round 2 collapses cone a!
    #     Even harder (NO zero RHS at all!):
    #     Row 0: l0 + a0 - a1 + b0 = 5
    #     Row 1: b0 = 5  -> Pair diff (Row 0 - Row 1) gives l0 + a0 - a1 = 0!
    #       Notice (l0=1, a=(1,-1,0), b=0) is IN K! So Round 1 zeros l0 AND collapses cone a -> tau*(1,1,0)!
    #     Row 2: a0 + a1 = 4   -> pins tau = 2 => a = (2,2,0)
    #     Row 3: b1 = 3, Row 4: b2 = 4 -> b = (5,3,4)
    # ------------------------------------------------------------------
    total += 1
    a_r5 = [0, 0, 0, 0,  1,  2, 2,  3,  4]
    a_c5 = [0, 1, 2, 4,  4,  1, 2,  5,  6]
    a_v5 = [1, 1, -1, 1, 1,  1, 1,  1,  1]
    b5   = [5, 5, 4, 3, 4]
    c5   = [7, 0, 0, 1, 1, 0, 0]
    res5, _, msg5 = check_and_verify("T5_hidden_pair_FR", 5, 7, 1, [3, 3], a_r5, a_c5, a_v5, b5, c5)
    assert res5.fr_rounds >= 1 and res5.cones_collapsed == 1
    assert res5.x[0] == 0 and res5.x[1] == 2 and res5.x[2] == 2 and res5.x[3] == 0
    cl5 = solve_clarabel_std_socp(5, 7, 1, [3, 3], a_r5, a_c5, a_v5, b5, c5)
    print(f"[PASS] T5 Hidden Pair-Row FR (zero-free RHS!): fr_rounds={res5.fr_rounds}, "
          f"collapsed={res5.cones_collapsed}, obj={float(res5.primal_objective):.6f}, "
          f"fx={res5.elapsed_ms:.2f}ms | Clarabel: status={cl5['status']} ({cl5['iters']}it)")
    bench_rows.append({"name": "Hidden_PairRow_FR", "fx_ms": res5.elapsed_ms, "fx_gap": res5.certified_gap,
                       "fr_rounds": res5.fr_rounds, "cl_status": cl5["status"], "cl_ms": cl5["ms"]})
    passed += 1

    # ------------------------------------------------------------------
    # TEST 6: Exact Conic Farkas Infeasibility (Direct + Multi-Cone Infeasible)
    #   x0 = 2, x1 = 3, x2 = 4, (x0, x1, x2) in Q_3 -> 2 < sqrt(9+16)=5 => INFEASIBLE!
    # ------------------------------------------------------------------
    total += 1
    res6, cert6, msg6 = check_and_verify(
        "T6_conic_farkas_infeas",
        m=3, n=3, n_lin=0, cone_dims=[3],
        a_rows=[0, 1, 2], a_cols=[0, 1, 2], a_vals=[1, 1, 1],
        b=[2, 3, 4], c=[1, 0, 0],
        expect_status="INFEASIBLE",
    )
    print(f"[PASS] T6 Conic Farkas Infeasibility: fx={res6.elapsed_ms:.2f}ms | {msg6}")
    passed += 1

    # ------------------------------------------------------------------
    # TEST 7: Zero-Trust Tamper Rejection (.fxsocpcert.json)
    # ------------------------------------------------------------------
    total += 1
    _, cert_good, _ = check_and_verify(
        "T7_tamper_base", 2, 3, 0, [3], [0, 1], [1, 2], [1, 1], [3, 4], [1, 0, 0]
    )
    # 7a: Problem payload modified -> SHA-256 mismatch
    c_bad1 = copy.deepcopy(cert_good)
    c_bad1["problem"]["b"][0] = "31/10"
    ok1, m1 = verify_certificate_dict(c_bad1)
    assert not ok1 and "SHA-256" in m1
    # 7b: Cone violated by tiny 1/10^15 -> exact squared cone check catches it!
    c_bad2 = copy.deepcopy(cert_good)
    c_bad2["witness"]["x"][0] = str(Fraction(5) - Fraction(1, 10**15))
    ok2, m2 = verify_certificate_dict(c_bad2)
    assert not ok2 and "Lorentz cone" in m2
    # 7c: Dual slack tampered -> stationarity fails
    c_bad3 = copy.deepcopy(cert_good)
    c_bad3["witness"]["s"][1] = str(Fraction(c_bad3["witness"]["s"][1]) + Fraction(1, 10**12))
    ok3, m3 = verify_certificate_dict(c_bad3)
    assert not ok3 and "stationarity" in m3
    print(f"[PASS] T7 Zero-Trust Tamper Rejection: SHA-256 / 1e-15 cone nudge / dual stationarity ALL rejected!")
    passed += 1

    # ------------------------------------------------------------------
    # TEST 8: Goldfarb-Iyengar Robust Ellipsoidal Portfolio SOCP (5A & 30A)
    # ------------------------------------------------------------------
    total += 1
    rng = np.random.default_rng(42)
    for d_assets in (5, 30):
        F_fac = rng.normal(0.0, 0.08, size=(d_assets, 4))
        Sigma = F_fac @ F_fac.T + np.diag(rng.uniform(0.01, 0.04, size=d_assets))
        mu = rng.uniform(0.02, 0.18, size=d_assets)
        w_prev = np.full(d_assets, 1.0 / d_assets)
        pres = fx.solve_robust_socp_portfolio(
            mu=mu, Sigma=Sigma, n_obs=60.0, kappa=1.5, risk_aversion=0.5,
            vol_cap=0.14, w_prev=w_prev, turn_pen=0.002,
            lb=0.0, ub=0.35, gross_cap=1.0, cert_gap_tol=1e-6, verify_zero_trust=True,
        )
        assert pres.certified_exact and pres.verified_ok, f"Robust SOCP {d_assets}A failed: {pres.verified_msg}"
        assert pres.portfolio_vol <= 0.14 + 1e-6
        assert sum(pres.weights) <= 1.0 + 1e-6
        print(f"[PASS] T8 Robust Ellipsoidal Portfolio ({d_assets}A): worst_ret={pres.worst_case_return:.4f}, "
              f"vol={pres.portfolio_vol:.4f}<=0.14, gap={pres.certified_gap:.2e}, "
              f"{pres.elapsed_ms:.2f}ms ({pres.ipm_iters}it) | {pres.verified_msg}")
        bench_rows.append({"name": f"RobustPortfolio_{d_assets}A", "fx_ms": pres.elapsed_ms,
                           "fx_gap": pres.certified_gap, "ipm_iters": pres.ipm_iters})
    passed += 1

    # ------------------------------------------------------------------
    # TEST 9: 20 Random Fuzz Mixed Linear+Lorentz SOCPs vs Rust Clarabel
    # ------------------------------------------------------------------
    total += 1
    py_rng = random.Random(2026)
    fuzz_fx_ms = []
    fuzz_cl_ms = []
    fuzz_max_obj_diff = 0.0
    for trial in range(20):
        n_lin_f = py_rng.randint(2, 10)
        n_cones_f = py_rng.randint(1, 5)
        cdims_f = [py_rng.randint(3, 8) for _ in range(n_cones_f)]
        n_f = n_lin_f + sum(cdims_f)
        m_f = py_rng.randint(2, min(14, n_f - 2))

        # Construct guaranteed strictly feasible primal x0 in int(K) & dual s0 in int(K)
        x0 = [Fraction(py_rng.randint(2, 6), 2) for _ in range(n_lin_f)]
        s0 = [Fraction(py_rng.randint(2, 6), 2) for _ in range(n_lin_f)]
        for k in cdims_f:
            ux = [Fraction(py_rng.randint(-2, 2), 4) for _ in range(k - 1)]
            us = [Fraction(py_rng.randint(-2, 2), 4) for _ in range(k - 1)]
            x0.extend([Fraction(3)] + ux)
            s0.extend([Fraction(3)] + us)

        # Build full-row-rank sparse A
        ar_f, ac_f, av_f = [], [], []
        A_dense = [[Fraction(0)] * n_f for _ in range(m_f)]
        for i in range(m_f):
            A_dense[i][i] = Fraction(py_rng.choice([1, -1, 2]))
            for _ in range(min(5, n_f)):
                j = py_rng.randrange(n_f)
                if A_dense[i][j] == 0:
                    A_dense[i][j] = Fraction(py_rng.randint(-3, 3), 2)
        for i in range(m_f):
            for j in range(n_f):
                if A_dense[i][j] != 0:
                    ar_f.append(i); ac_f.append(j); av_f.append(A_dense[i][j])
        b_f = [sum(A_dense[i][j] * x0[j] for j in range(n_f)) for i in range(m_f)]
        y0 = [Fraction(py_rng.randint(-2, 2), 2) for _ in range(m_f)]
        c_f = [s0[j] + sum(A_dense[i][j] * y0[i] for i in range(m_f)) for j in range(n_f)]

        r_f, _, _ = check_and_verify(
            f"Fuzz_{trial}", m_f, n_f, n_lin_f, cdims_f, ar_f, ac_f, av_f, b_f, c_f, cert_gap_tol=1e-7
        )
        fuzz_fx_ms.append(r_f.elapsed_ms)
        cl_f = solve_clarabel_std_socp(m_f, n_f, n_lin_f, cdims_f, ar_f, ac_f, av_f, b_f, c_f)
        if cl_f is not None:
            fuzz_cl_ms.append(cl_f["ms"])
            diff = abs(float(r_f.primal_objective) - cl_f["obj"]) / (1.0 + abs(cl_f["obj"]))
            fuzz_max_obj_diff = max(fuzz_max_obj_diff, diff)

    print(f"[PASS] T9 20/20 Random Mixed-Cone Fuzz SOCPs 100% Zero-Trust Certified! "
          f"FacetEx median={np.median(fuzz_fx_ms):.2f}ms (max={max(fuzz_fx_ms):.2f}ms) | "
          f"Clarabel median={np.median(fuzz_cl_ms):.2f}ms | max rel diff={fuzz_max_obj_diff:.2e}")
    passed += 1

    # ------------------------------------------------------------------
    # Large-Scale Benchmark vs Clarabel (100-asset & 200-asset Portfolio SOCP)
    # ------------------------------------------------------------------
    print("\n--- Scaling Benchmark: FacetEx-SOCP (Exact Q Certified) vs Clarabel (Float64) ---")
    for d_assets, n_fac in [(50, 8), (100, 10)]:
        F_fac = rng.normal(0.0, 0.06, size=(d_assets, n_fac))
        Sigma = F_fac @ F_fac.T + np.diag(rng.uniform(0.01, 0.03, size=d_assets))
        mu = rng.uniform(0.02, 0.15, size=d_assets)
        # Note: factor model + idio -> full rank d_assets; test low-rank factor SOCP too!
        # Let's test Factor-Model Robust SOCP (cone dim = n_fac + 1 + d_assets -> compact & realistic)
        t0 = time.perf_counter()
        pres = fx.solve_robust_socp_portfolio(
            mu=mu, Sigma=Sigma, n_obs=100.0, kappa=1.0, risk_aversion=0.5,
            vol_cap=0.12, lb=0.0, ub=0.25, gross_cap=1.0,
            cert_gap_tol=1e-6, verify_zero_trust=True,
        )
        assert pres.certified_exact and pres.verified_ok, f"Scale {d_assets}A failed: {pres.verified_msg}"
        # Compare vs Clarabel on the exact same SOCP from pres.certificate["problem"]
        pdict = pres.certificate["problem"]
        cl_s = solve_clarabel_std_socp(
            pdict["m"], pdict["n"], pdict["n_lin"], pdict["cone_dims"],
            pdict["a_rows"], pdict["a_cols"], [Fraction(v) for v in pdict["a_vals"]],
            [Fraction(v) for v in pdict["b"]], [Fraction(v) for v in pdict["c"]],
        )
        print(f"  {d_assets}A Robust SOCP (m={pdict['m']}, n={pdict['n']}, cones={pdict['cone_dims']}): "
              f"FacetEx exact={pres.elapsed_ms:.2f}ms (gap={pres.certified_gap:.2e}, {pres.ipm_iters}it) "
              f"vs Clarabel={cl_s['ms']:.2f}ms ({cl_s['iters']}it)")
        bench_rows.append({
            "name": f"Scale_RobustSOCP_{d_assets}A",
            "m": pdict["m"], "n": pdict["n"], "cone_dims": pdict["cone_dims"],
            "fx_ms": pres.elapsed_ms, "fx_gap": pres.certified_gap, "fx_iters": pres.ipm_iters,
            "cl_ms": cl_s["ms"], "cl_iters": cl_s["iters"], "cl_status": cl_s["status"],
        })

    out_path = os.path.join(ROOT, "bench", "results_socp_v3.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump({
            "passed": passed, "total": total,
            "fuzz_median_fx_ms": float(np.median(fuzz_fx_ms)),
            "fuzz_median_cl_ms": float(np.median(fuzz_cl_ms)) if fuzz_cl_ms else None,
            "fuzz_max_rel_diff": float(fuzz_max_obj_diff),
            "benchmarks": bench_rows,
        }, f, indent=2)

    print("=" * 78)
    print(f"ALL STEP 3 SOCP TESTS PASSED: {passed}/{total} (0 failed) -> {out_path}")
    print("=" * 78)


if __name__ == "__main__":
    run_all()
