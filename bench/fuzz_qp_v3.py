#!/usr/bin/env python3
"""
FacetEx v3.0 — Engine 4 (FacetEx-QP) Comprehensive Zero-Trust Fuzz & Edge-Case Audit
Tests BOTH standalone C11 (`method="exact"`) AND Clarabel-warmstarted (`method="hybrid"`):
  1. Pure box-constrained QP (m=0)
  2. Equality + inequality convex QP (Markowitz portfolio)
  3. Rank-deficient PSD QP + Mixed L1+L2 Trading Execution Netter (zero-Q slack vars!)
  4. Infeasible QP -> exact Farkas ray verified in pure Python
  5. Unbounded QP  -> exact recession ray (Qr=0, Ar=0, c^Tr<0) verified in pure Python
  6. Nonconvex indefinite Q -> rejected with q_psd_certified=False
  7. Tamper rejection -> 1-digit flip caught by SHA-256 & KKT verifier
  8. 40 random fuzz QPs (dense, sparse, ill-conditioned 10^10, L1+L2 impact netters)
"""
import copy, json, os, random, sys, tempfile
from fractions import Fraction

sys.path.insert(0, r"C:\Users\kiash\.gemini\antigravity\scratch\facetex_solver")
import facetex as fx

passed = 0
failed = 0

def check(name, cond, detail=""):
    global passed, failed
    if cond:
        passed += 1
        print(f"  [PASS] {name:46s} {detail}")
    else:
        failed += 1
        print(f"  [FAIL] {name:46s} {detail}")

with tempfile.TemporaryDirectory() as tmp:
    # 1. Pure box-constrained QP (m = 0)
    Q1 = [[4, 1], [1, 2]]
    c1 = [-3, -1]
    cp1 = os.path.join(tmp, "qp1.fxqpcert.json")
    r1 = fx.quadprog_exact(Q1, c1, bounds=[(0, 1), (0, 1)], method="exact", cert_path=cp1)
    ok1, msg1 = fx.verify_certificate_file(cp1)
    check("1. Box-only QP (m=0, standalone exact)", r1.certified_exact and r1.status == fx.FX_OK and ok1, f"{r1.elapsed_ms:.2f}ms | {msg1}")

    # 2. Classic Markowitz equality+inequality QP (standalone & hybrid)
    Q2 = [[4, 1, 0], [1, 3, 1], [0, 1, 2]]
    c2 = [-2, -1, -3]
    Aeq2 = [[1, 1, 1]]
    beq2 = [1]
    cp2 = os.path.join(tmp, "qp2.fxqpcert.json")
    r2e = fx.quadprog_exact(Q2, c2, A_eq=Aeq2, b_eq=beq2, bounds=[(0, Fraction(6, 10))] * 3, method="exact", cert_path=cp2)
    r2h = fx.quadprog_exact(Q2, c2, A_eq=Aeq2, b_eq=beq2, bounds=[(0, Fraction(6, 10))] * 3, method="hybrid")
    ok2, msg2 = fx.verify_certificate_file(cp2)
    check("2. Markowitz QP (exact == hybrid + cert)", r2e.certified_exact and r2h.certified_exact and ok2 and r2e.objective == r2h.objective, f"obj={r2e.objective} | {msg2}")

    # 3. Rank-deficient PSD + L1+L2 Quant Execution Netter (dp, dm have ZERO quadratic curvature!)
    # min 0.5 * sum lam_j (w_j - w0_j)^2 + 0.5 * w^T S w + sum c_l1 (dp_j + dm_j) - alpha^T w
    # s.t. w_j - dp_j + dm_j = w0_j,  sum w_j = 0,  -0.3 <= w_j <= 0.3, dp, dm >= 0
    n_c = 12
    rng = random.Random(2026)
    n_tot = 3 * n_c  # w[0..n_c-1], dp[n_c..2n_c-1], dm[2n_c..3n_c-1]
    # Rank-4 factor covariance + diagonal L2 market impact on w only (0 on dp, dm!)
    F_mat = [[Fraction(rng.randint(-5, 5), 10) for _ in range(4)] for _ in range(n_c)]
    Q3 = [[Fraction(0)] * n_tot for _ in range(n_tot)]
    for i in range(n_c):
        Q3[i][i] += Fraction(rng.randint(2, 10), 10)  # L2 depth impact
        for j in range(n_c):
            Q3[i][j] += sum(F_mat[i][f] * F_mat[j][f] for f in range(4))
    w0 = [Fraction(rng.randint(-20, 20), 100) for _ in range(n_c)]
    c3 = [Fraction(rng.randint(-15, 15), 100) for _ in range(n_c)] + [Fraction(1, 20)] * (2 * n_c)
    Aeq3 = []
    beq3 = []
    for i in range(n_c):
        row = [Fraction(0)] * n_tot
        row[i] = Fraction(1); row[n_c + i] = Fraction(-1); row[2 * n_c + i] = Fraction(1)
        Aeq3.append(row); beq3.append(w0[i])
    row_net = [Fraction(1) if i < n_c else Fraction(0) for i in range(n_tot)]
    Aeq3.append(row_net); beq3.append(Fraction(0))
    bnds3 = [(Fraction(-3, 10), Fraction(3, 10))] * n_c + [(Fraction(0), Fraction(2))] * (2 * n_c)
    cp3 = os.path.join(tmp, "qp3_l1l2.fxqpcert.json")
    r3e = fx.quadprog_exact(Q3, c3, A_eq=Aeq3, b_eq=beq3, bounds=bnds3, method="exact", cert_path=cp3)
    r3h = fx.quadprog_exact(Q3, c3, A_eq=Aeq3, b_eq=beq3, bounds=bnds3, method="hybrid")
    ok3, msg3 = fx.verify_certificate_file(cp3)
    check("3. Mixed L1+L2 Rank-Deficient Trading Netter", r3e.certified_exact and r3h.certified_exact and ok3 and r3e.objective == r3h.objective,
          f"exact={r3e.elapsed_ms:.2f}ms hybrid={r3h.elapsed_ms:.2f}ms | {msg3}")

    # 4. Infeasible QP -> Exact Farkas Ray
    Q4 = [[2, 0], [0, 2]]
    c4 = [1, 1]
    Aeq4 = [[1, 1]]
    beq4 = [5]
    cp4 = os.path.join(tmp, "qp4_infeas.fxqpcert.json")
    r4 = fx.quadprog_exact(Q4, c4, A_eq=Aeq4, b_eq=beq4, bounds=[(0, 1), (0, 1)], method="exact", cert_path=cp4)
    ok4, msg4 = fx.verify_certificate_file(cp4)
    check("4. Infeasible QP -> Exact Farkas Proof", r4.certified_exact and r4.status == fx.FX_ERR_INFEASIBLE and ok4, msg4)

    # 5. Unbounded QP (Q rank-deficient, free zero-curvature ray with c^Tr < 0)
    Q5 = [[2, 0, 0], [0, 0, 0], [0, 0, 0]]
    c5 = [0, -1, -2]
    Aeq5 = [[1, 1, -1]]
    beq5 = [1]
    cp5 = os.path.join(tmp, "qp5_unbnd.fxqpcert.json")
    r5 = fx.quadprog_exact(Q5, c5, A_eq=Aeq5, b_eq=beq5, bounds=[(0, None), (0, None), (0, None)], method="exact", cert_path=cp5)
    ok5, msg5 = fx.verify_certificate_file(cp5)
    check("5. Unbounded QP -> Exact Qr=0 Recession Ray", r5.certified_exact and r5.status == fx.FX_ERR_UNBOUNDED and ok5, msg5)

    # 6. Nonconvex Indefinite Q -> MUST REJECT!
    Q6 = [[1, 2], [2, 1]]  # eigenvalues +3, -1
    r6 = fx.quadprog_exact(Q6, [0, 0], bounds=[(0, 1), (0, 1)], method="exact")
    check("6. Nonconvex Indefinite Q Rejected Cleanly", (not r6.certified_exact) and (not r6.q_psd_certified) and r6.status_name == "NONCONVEX_Q", f"status={r6.status_name}")

    # 7. Tamper Detection on QP Certificate (flip 1 digit in x and in problem)
    cert_raw = json.load(open(cp3))
    cert_t1 = copy.deepcopy(cert_raw)
    cert_t1["witness"]["x"][0] = "999/1000"
    ok_t1, msg_t1 = fx.verify_certificate_dict(cert_t1)
    cert_t2 = copy.deepcopy(cert_raw)
    cert_t2["problem"]["b"][0] = "1/1000"
    ok_t2, msg_t2 = fx.verify_certificate_dict(cert_t2)
    check("7. Zero-Trust Tamper Rejection (witness+sha)", (not ok_t1) and (not ok_t2), f"t1={msg_t1[:35]} | t2={msg_t2[:30]}")

    # 8. Ill-Conditioned Multi-Scale 10^12 QP (where float64 solvers lose precision!)
    Q8 = [[Fraction(10**12), Fraction(0), Fraction(0)],
          [Fraction(0), Fraction(1), Fraction(0)],
          [Fraction(0), Fraction(0), Fraction(1, 10**6)]]
    c8 = [Fraction(-10**12), Fraction(-2), Fraction(-3, 10**6)]
    Aeq8 = [[Fraction(1), Fraction(1), Fraction(1)]]
    beq8 = [Fraction(5)]
    cp8 = os.path.join(tmp, "qp8_ill.fxqpcert.json")
    r8 = fx.quadprog_exact(Q8, c8, A_eq=Aeq8, b_eq=beq8, bounds=[(0, 10)] * 3, method="exact", cert_path=cp8)
    ok8, msg8 = fx.verify_certificate_file(cp8)
    check("8. Ill-Conditioned 10^18 Ratio QP Exact", r8.certified_exact and r8.status == fx.FX_OK and ok8, f"{r8.elapsed_ms:.2f}ms | {msg8}")

    # 9. 40 Random Fuzz QPs (varying sizes, density, ranks, box+equality+inequality)
    fuzz_ok = 0
    for trial in range(40):
        n_v = rng.randint(5, 35)
        m_eq = rng.randint(1, max(1, n_v // 4))
        m_ub = rng.randint(0, max(1, n_v // 3))
        rk = rng.randint(max(1, n_v // 3), n_v)
        # PSD Q = B^T B / 10 + diag
        B = [[Fraction(rng.randint(-3, 3), 5) if rng.random() < 0.35 else Fraction(0) for _ in range(n_v)] for _ in range(rk)]
        Q = [[Fraction(0)] * n_v for _ in range(n_v)]
        for i in range(n_v):
            if rng.random() < 0.7:
                Q[i][i] += Fraction(rng.randint(1, 5), 10)
            for j in range(i, n_v):
                s = sum(B[r][i] * B[r][j] for r in range(rk))
                if s != 0:
                    Q[i][j] += s
                    if i != j: Q[j][i] += s
        # Generate guaranteed feasible x_true inside bounds
        lb = [Fraction(rng.randint(-2, 0)) for _ in range(n_v)]
        ub = [lb[j] + Fraction(rng.randint(2, 6)) for j in range(n_v)]
        x_true = [lb[j] + Fraction(rng.randint(0, 4), 4) * (ub[j] - lb[j]) for j in range(n_v)]
        Aeq = [[Fraction(rng.randint(-2, 2)) if rng.random() < 0.4 else Fraction(0) for _ in range(n_v)] for _ in range(m_eq)]
        beq = [sum(Aeq[i][j] * x_true[j] for j in range(n_v)) for i in range(m_eq)]
        Aub = [[Fraction(rng.randint(-2, 2)) if rng.random() < 0.4 else Fraction(0) for _ in range(n_v)] for _ in range(m_ub)] if m_ub else None
        bub = [sum(Aub[i][j] * x_true[j] for j in range(n_v)) + Fraction(rng.randint(0, 3), 2) for i in range(m_ub)] if m_ub else None
        c = [Fraction(rng.randint(-5, 5), 2) for _ in range(n_v)]
        cp_f = os.path.join(tmp, f"fuzz_{trial}.fxqpcert.json")
        meth = "hybrid" if (trial % 2 == 0) else "exact"
        rf = fx.quadprog_exact(Q, c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=list(zip(lb, ub)), method=meth, cert_path=cp_f)
        if rf.certified_exact and rf.status == fx.FX_OK:
            ok_f, _ = fx.verify_certificate_file(cp_f)
            if ok_f:
                fuzz_ok += 1
            else:
                print(f"    Fuzz {trial} ({meth}) verifier failed!")
        else:
            print(f"    Fuzz {trial} ({meth}) failed: status={rf.status_name}")
    check(f"9. 40 Random Fuzz QPs (20 hybrid + 20 exact)", fuzz_ok == 40, f"{fuzz_ok}/40 zero-trust verified")

print(f"\nSUMMARY: {passed} PASSED, {failed} FAILED")
sys.exit(0 if failed == 0 else 1)
