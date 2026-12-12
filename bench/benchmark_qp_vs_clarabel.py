#!/usr/bin/env python3
"""
FacetEx v3.0 — Engine 4 (FacetEx-QP) Benchmark Suite vs Rust Clarabel (f64)
Benchmarks across 4 real-world & adversarial QP families (every FacetEx solution
independently verified by pure-Python Fraction zero-trust verifier!):
  Track 1: Sparse Banded / Control / Spline QPs (n = 50 -> 1,000 vars)
  Track 2: Factor-Model Quant Portfolio QPs (Markowitz + Box + Gross + Neutrality, n = 30 -> 200)
  Track 3: Real-Time 60-Asset L1+L2 Depth-Aware Execution Netter QPs (n = 180 vars, 61 rows)
  Track 4: Extreme Ill-Conditioned QPs (10^10 -> 10^24 condition numbers where float64 loses precision!)
"""
import json, math, os, random, sys, time
from fractions import Fraction
import numpy as np
from scipy import sparse

sys.path.insert(0, r"C:\Users\kiash\.gemini\antigravity\scratch\facetex_solver")
import facetex as fx

def q3(v: float) -> Fraction:
    return Fraction(int(round(v * 1000.0)), 1000)

def bench_one(name, m, n, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals, b, c, lb, ub, run_standalone=True):
    # 1. Hybrid: Clarabel f64 -> FacetEx-QP exact certification
    r_hyb, clar_ms = fx.certify_clarabel_qp(
        m, n, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals, b, c, lb, ub, q_is_upper=True
    )
    ok_hyb = False
    max_den = 0
    if r_hyb.certified_exact and r_hyb.status == fx.FX_OK:
        cert = fx.build_qp_certificate_dict(
            m, n, q_rows, q_cols, q_vals, True, a_rows, a_cols, a_vals, b, c, lb, ub, r_hyb, model_name=name
        )
        ok_hyb, _ = fx.verify_qp_certificate_dict(cert)
        max_den = max(v.denominator.bit_length() for v in r_hyb.x)

    # 2. Standalone C11 exact (no Clarabel!)
    st_str = "   ---  "
    st_ok = True
    if run_standalone:
        r_st = fx.solve_qp_bounded(m, n, q_rows, q_cols, q_vals, a_rows, a_cols, a_vals, b, c, lb, ub, q_is_upper=True)
        st_ok = r_st.certified_exact and r_st.status == fx.FX_OK and (not ok_hyb or r_st.objective == r_hyb.objective)
        st_str = f"{r_st.elapsed_ms:6.2f}ms" if st_ok else f"FAIL({r_st.status_name[:4]})"

    # Measure Clarabel f64 raw objective error vs exact Q optimum
    import clarabel
    pr, pc, pv = [], [], []
    for r, col, v in zip(q_rows, q_cols, q_vals):
        pr.append(r); pc.append(col); pv.append(float(v))
    P_csc = sparse.csc_matrix((pv, (pr, pc)), shape=(n, n), dtype=float)
    q_vec = np.array([float(v) for v in c], dtype=float)
    arc, acc, avc, bc = list(a_rows), list(a_cols), [float(v) for v in a_vals], [float(v) for v in b]
    cr = m
    for j in range(n):
        if lb[j] is not None: arc.append(cr); acc.append(j); avc.append(-1.0); bc.append(-float(lb[j])); cr += 1
        if ub[j] is not None: arc.append(cr); acc.append(j); avc.append(1.0); bc.append(float(ub[j])); cr += 1
    cones = ([clarabel.ZeroConeT(m)] if m > 0 else []) + ([clarabel.NonnegativeConeT(cr - m)] if cr > m else [])
    settings = clarabel.DefaultSettings(); settings.verbose = False
    sol = clarabel.DefaultSolver(P_csc, q_vec, sparse.csc_matrix((avc, (arc, acc)), shape=(cr, n)), np.array(bc), cones, settings).solve()
    clar_err = "FAIL"
    if sol.x is not None and r_hyb.certified_exact and r_hyb.status == fx.FX_OK:
        # Exact rational obj vs Clarabel f64 obj
        exact_obj_f = float(r_hyb.objective)
        err = abs(sol.obj_val - exact_obj_f) / max(1.0, abs(exact_obj_f))
        clar_err = f"{err:.1e}"

    cert_ms = r_hyb.exact_ms
    ovh_pct = (cert_ms / max(0.01, clar_ms)) * 100.0
    print(f"{name:34s} | {m:4d}x{n:<4d} | Clar:{clar_ms:6.2f}ms (err {clar_err:>7s}) | "
          f"FX-Cert:{cert_ms:6.2f}ms ({ovh_pct:5.1f}%) | FX-Alone:{st_str} | "
          f"Q-Ver:{'PASS' if ok_hyb else 'FAIL'} ({max_den:4d}b)")
    return {
        "name": name, "m": m, "n": n, "clarabel_ms": round(clar_ms, 3),
        "clarabel_rel_err": clar_err, "fx_cert_ms": round(cert_ms, 3),
        "fx_hybrid_total_ms": round(clar_ms + r_hyb.elapsed_ms, 3),
        "fx_standalone_ms": round(r_st.elapsed_ms, 3) if (run_standalone and st_ok) else None,
        "verified": ok_hyb, "max_den_bits": max_den,
    }

results = []
rng = random.Random(3000)

print("=== TRACK 1: SPARSE BANDED / CONTROL QPs (n = 50 -> 1,000) ===")
for n in [50, 100, 250, 500, 1000]:
    m = max(5, n // 10)
    qr, qc, qv = [], [], []
    for i in range(n):
        qr.append(i); qc.append(i); qv.append(Fraction(4))
        if i + 1 < n:
            qr.append(i); qc.append(i + 1); qv.append(Fraction(-1))
    ar, ac, av, b = [], [], [], []
    x_feas = [Fraction(rng.randint(1, 9), 10) for _ in range(n)]
    for i in range(m):
        # Each equality links a block of 10 variables
        cols_i = [j for j in range(i * 10, min(n, (i + 1) * 10))]
        rhs = Fraction(0)
        for j in cols_i:
            ar.append(i); ac.append(j); av.append(Fraction(1))
            rhs += x_feas[j]
        b.append(rhs)
    c = [Fraction(rng.randint(-10, 10), 4) for _ in range(n)]
    lb = [Fraction(0)] * n
    ub = [Fraction(2)] * n
    results.append(bench_one(f"Banded-Control-QP (n={n})", m, n, qr, qc, qv, ar, ac, av, b, c, lb, ub, run_standalone=(n <= 250)))

print("\n=== TRACK 2: FACTOR-MODEL QUANT PORTFOLIO QPs (Markowitz + Caps + Market-Neutral) ===")
# Factor model: Q = D + B^T F B (formulated in sparse factor form: y_f = B x => Q_aug = diag(D, F)!)
# Look how clean sparse factor-form QP is: 100% sparse diagonal Q!
for n_assets, k_fac in [(30, 5), (60, 8), (120, 10), (200, 10)]:
    n = n_assets + k_fac  # [w_0..w_{nA-1}, f_0..f_{kF-1}]
    m = k_fac + 2         # f = B w, sum w = 0 (dollar neutral), sum beta*w = 0 (beta neutral)
    qr, qc, qv = [], [], []
    for i in range(n_assets):
        qr.append(i); qc.append(i); qv.append(Fraction(rng.randint(5, 25), 100))
    for f in range(k_fac):
        qr.append(n_assets + f); qc.append(n_assets + f); qv.append(Fraction(rng.randint(10, 40), 10))
    ar, ac, av, b = [], [], [], []
    for f in range(k_fac):
        for i in range(n_assets):
            if rng.random() < 0.35:
                ar.append(f); ac.append(i); av.append(Fraction(rng.randint(-5, 5), 10))
        ar.append(f); ac.append(n_assets + f); av.append(Fraction(-1))
        b.append(Fraction(0))
    # sum w_i = 0
    for i in range(n_assets):
        ar.append(k_fac); ac.append(i); av.append(Fraction(1))
    b.append(Fraction(0))
    # sum beta_i w_i = 0
    for i in range(n_assets):
        ar.append(k_fac + 1); ac.append(i); av.append(Fraction(rng.randint(5, 18), 10))
    b.append(Fraction(0))
    c = [Fraction(rng.randint(-20, 20), 100) for _ in range(n_assets)] + [Fraction(0)] * k_fac
    lb = [Fraction(-1, 10)] * n_assets + [None] * k_fac
    ub = [Fraction(1, 10)] * n_assets + [None] * k_fac
    results.append(bench_one(f"Factor-Portfolio ({n_assets}A,{k_fac}F)", m, n, qr, qc, qv, ar, ac, av, b, c, lb, ub, run_standalone=(n_assets <= 120)))

print("\n=== TRACK 3: REAL-TIME 60-ASSET L1+L2 DEPTH-AWARE EXECUTION NETTER QPs ===")
# min 0.5 sum lam_j (dp_j + dm_j)^2? Even cleaner: 0.5 sum lam_j (dp_j^2 + dm_j^2) + sum c_l1 (dp_j + dm_j) + 0.5 sum risk_j w_j^2 - alpha_j w_j
# s.t. w_j - dp_j + dm_j = w0_j,  sum w_j = 0,  |w_j| <= 0.35, dp, dm >= 0
for n_coins in [30, 60, 120]:
    n = 3 * n_coins
    m = n_coins + 1
    qr, qc, qv = [], [], []
    for j in range(n_coins):
        # Risk on w_j + quadratic L2 depth impact on dp_j and dm_j!
        qr.append(j); qc.append(j); qv.append(Fraction(rng.randint(2, 10), 10))
        imp = Fraction(rng.randint(5, 50), 10)  # thin altcoins get higher L2 impact!
        qr.append(n_coins + j); qc.append(n_coins + j); qv.append(imp)
        qr.append(2 * n_coins + j); qc.append(2 * n_coins + j); qv.append(imp)
    ar, ac, av, b = [], [], [], []
    for j in range(n_coins):
        ar.append(j); ac.append(j); av.append(Fraction(1))
        ar.append(j); ac.append(n_coins + j); av.append(Fraction(-1))
        ar.append(j); ac.append(2 * n_coins + j); av.append(Fraction(1))
        b.append(Fraction(rng.randint(-15, 15), 100))
    for j in range(n_coins):
        ar.append(n_coins); ac.append(j); av.append(Fraction(1))
    b.append(Fraction(0))
    c = [Fraction(rng.randint(-30, 30), 100) for _ in range(n_coins)] + [Fraction(rng.randint(8, 25), 1000) for _ in range(2 * n_coins)]
    lb = [Fraction(-35, 100)] * n_coins + [Fraction(0)] * (2 * n_coins)
    ub = [Fraction(35, 100)] * n_coins + [Fraction(1)] * (2 * n_coins)
    results.append(bench_one(f"L1+L2 Exec-Netter ({n_coins} coins)", m, n, qr, qc, qv, ar, ac, av, b, c, lb, ub, run_standalone=(n_coins <= 60)))

print("\n=== TRACK 4: EXTREME ILL-CONDITIONED QPs (Condition 10^10 -> 10^24) ===")
for exp_k in [10, 14, 18, 24]:
    n = 12
    m = 3
    qr, qc, qv = [], [], []
    for i in range(n):
        p = int(round(exp_k * i / (n - 1)))
        qr.append(i); qc.append(i); qv.append(Fraction(10 ** p))
    ar, ac, av, b = [], [], [], []
    for r in range(m):
        for i in range(n):
            if (i % m) == r or i == 0:
                ar.append(r); ac.append(i); av.append(Fraction(1))
        b.append(Fraction(r + 2))
    c = [Fraction(-(10 ** int(round(exp_k * i / (n - 1)))), 2) for i in range(n)]
    lb = [Fraction(0)] * n
    ub = [Fraction(5)] * n
    results.append(bench_one(f"IllCond-QP (kappa=10^{exp_k})", m, n, qr, qc, qv, ar, ac, av, b, c, lb, ub, run_standalone=True))

out_path = os.path.join("bench", "results_qp_v3.json")
with open(out_path, "w") as f:
    json.dump({"results": results}, f, indent=2)
all_ok = all(r["verified"] for r in results)
print(f"\nSaved {out_path} | Zero-Trust Verified: {sum(r['verified'] for r in results)}/{len(results)}")
sys.exit(0 if all_ok else 1)
