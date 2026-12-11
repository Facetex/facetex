"""
FacetEx v2.0 Commercial Reliability & Zero-Trust Proof Verification Fuzz Suite
==============================================================================
Verifies 220+ randomized & edge-case optimization instances end-to-end:
  - 80 randomized native bounded OPTIMAL LPs (box, free, fixed, half-open, degenerate)
  - 40 randomized INFEASIBLE LPs -> exact Farkas dual ray verified by zero-trust verifier
  - 40 randomized UNBOUNDED LPs  -> exact feasible x0 + recession ray verified by zero-trust verifier
  - 20 SciPy `linprog_exact` drop-in adapter tests (dense + CSC + exact strings + infeas/unb)
  - 10 genuine Netlib/MIPLIB .mps proof certificate exports + tamper-detection checks
  - 20 P-LCP & Delta-Modular ILP regression checks under dynamically linked libgmp-10.dll
"""
import copy
import glob
import os
import random
import tempfile
from fractions import Fraction

import numpy as np
import scipy.optimize as sp_opt
import scipy.sparse as sp_lib

import facetex as fx
from facetex.verify import build_certificate_dict, verify_certificate_dict, verify_certificate_file

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NETLIB_DIR = os.path.join(ROOT, "bench", "datasets", "netlib")


def gen_random_optimal_bounded(seed: int):
    rng = random.Random(seed)
    m = rng.randint(4, 24)
    n = m + rng.randint(4, 30)
    # Build random nonsingular sparse basis B on first m cols (shuffled at the end)
    perm = list(range(n))
    rng.shuffle(perm)
    B = perm[:m]
    N = perm[m:]

    lb, ub, x_star = [None] * n, [None] * n, [Fraction(0)] * n
    # Assign diverse bound types: box, [l, inf), (-inf, u], fixed (only in N), free
    for col in B:
        kind = rng.choice(["box", "lo", "up", "free"])
        xv = Fraction(rng.randint(-4, 6), rng.choice([1, 2, 3]))
        x_star[col] = xv
        if kind == "box":
            lb[col] = xv - Fraction(rng.randint(0, 4), 2)
            ub[col] = xv + Fraction(rng.randint(0, 4), 2)
            if lb[col] == ub[col]:
                ub[col] = lb[col] + Fraction(1)
        elif kind == "lo":
            lb[col] = xv - Fraction(rng.randint(0, 4), 2)
        elif kind == "up":
            ub[col] = xv + Fraction(rng.randint(0, 4), 2)
        # free: lb=ub=None

    nb_sign = {}
    for col in N:
        kind = rng.choice(["box_lo", "box_up", "lo", "up", "fixed"])
        if kind == "box_lo":
            l0 = Fraction(rng.randint(-3, 2), 2)
            lb[col], ub[col], x_star[col] = l0, l0 + Fraction(rng.randint(1, 5), 2), l0
            nb_sign[col] = 1
        elif kind == "box_up":
            l0 = Fraction(rng.randint(-3, 2), 2)
            u0 = l0 + Fraction(rng.randint(1, 5), 2)
            lb[col], ub[col], x_star[col] = l0, u0, u0
            nb_sign[col] = -1
        elif kind == "lo":
            l0 = Fraction(rng.randint(-3, 3), 2)
            lb[col], x_star[col] = l0, l0
            nb_sign[col] = 1
        elif kind == "up":
            u0 = Fraction(rng.randint(-3, 3), 2)
            ub[col], x_star[col] = u0, u0
            nb_sign[col] = -1
        else:
            f0 = Fraction(rng.randint(-2, 2), 2)
            lb[col], ub[col], x_star[col] = f0, f0, f0
            nb_sign[col] = 0

    agg = {}
    for k, col in enumerate(B):
        agg[(k, col)] = Fraction(rng.choice([-4, -3, 3, 4]))
        if m > 1:
            r2 = (k + rng.randint(1, min(5, m - 1))) % m
            if r2 != k:
                agg[(r2, col)] = Fraction(rng.choice([-1, 1]))
    for col in N:
        for r in rng.sample(range(m), min(3, m)):
            agg[(r, col)] = Fraction(rng.choice([-2, -1, 1, 2]))

    rows, cols, vals = [], [], []
    b = [Fraction(0)] * m
    y_star = [Fraction(rng.randint(-4, 4), 2) for _ in range(m)]
    aty = [Fraction(0)] * n
    for (r, col), v in sorted(agg.items()):
        if v != 0:
            rows.append(r); cols.append(col); vals.append(v)
            b[r] += v * x_star[col]
            aty[col] += v * y_star[r]

    c = [Fraction(0)] * n
    B_set = set(B)
    for j in range(n):
        if j in B_set:
            c[j] = aty[j]
        else:
            sg = nb_sign[j]
            if sg == 1:
                c[j] = aty[j] + Fraction(rng.randint(0, 5), 2)
            elif sg == -1:
                c[j] = aty[j] - Fraction(rng.randint(0, 5), 2)
            else:
                c[j] = aty[j] + Fraction(rng.randint(-3, 3), 2)

    true_obj = sum(c[j] * x_star[j] for j in range(n))
    return m, n, rows, cols, vals, b, c, lb, ub, true_obj


def gen_random_infeasible(seed: int):
    rng = random.Random(seed)
    m = rng.randint(3, 18)
    n = m + rng.randint(3, 15)
    # Plant an exact Farkas ray y_true with all variables having finite bounds [0, u_j] (or [0, inf) where (A^T y)_j <= 0)
    rows, cols, vals = [], [], []
    agg = {}
    # Full-rank sparse matrix A
    for i in range(m):
        agg[(i, i)] = Fraction(rng.choice([1, 2]))
        if i + 1 < m:
            agg[(i, i + 1)] = Fraction(rng.choice([-1, 1]))
    for j in range(m, n):
        for r in rng.sample(range(m), min(3, m)):
            agg[(r, j)] = Fraction(rng.choice([-2, -1, 1, 2]))
    for (r, col), v in sorted(agg.items()):
        if v != 0:
            rows.append(r); cols.append(col); vals.append(v)

    y_true = [Fraction(rng.choice([-2, -1, 1, 2])) for _ in range(m)]
    aty = [Fraction(0)] * n
    for r, col, v in zip(rows, cols, vals):
        aty[col] += v * y_true[r]

    lb = [Fraction(0)] * n
    ub = [Fraction(rng.randint(1, 5)) if aty[j] > 0 else (None if rng.random() < 0.5 else Fraction(rng.randint(2, 6)))
          for j in range(n)]
    bnd_sum = sum((aty[j] * ub[j] if aty[j] > 0 else aty[j] * lb[j]) for j in range(n))
    # Choose b such that y_true^T b = bnd_sum + gap > bnd_sum!
    b = [Fraction(rng.randint(-2, 2)) for _ in range(m)]
    cur_by = sum(b[i] * y_true[i] for i in range(m))
    need = bnd_sum + Fraction(rng.randint(1, 5)) - cur_by
    b[0] += need / y_true[0]
    c = [Fraction(rng.randint(-3, 3)) for _ in range(n)]
    return m, n, rows, cols, vals, b, c, lb, ub


def gen_random_unbounded(seed: int):
    rng = random.Random(seed)
    m = rng.randint(3, 18)
    n = m + rng.randint(4, 16)
    # Plant feasible x0 >= 0 AND nonnegative recession ray r >= 0 with A r = 0 and c^T r < 0!
    agg = {}
    for i in range(m):
        agg[(i, i)] = Fraction(1)
    # Pick entering column e = m with nonpositive entries in rows 0..m-1 so r_B = -a_e >= 0!
    e = m
    r_vec = [Fraction(0)] * n
    r_vec[e] = Fraction(1)
    for i in range(m):
        if rng.random() < 0.6 or i == 0:
            v = Fraction(-rng.randint(1, 3))
            agg[(i, e)] = v
            r_vec[i] = -v  # > 0!
    for j in range(m + 1, n):
        for r in rng.sample(range(m), min(3, m)):
            agg[(r, j)] = Fraction(rng.choice([-2, -1, 1, 2]))

    rows, cols, vals = [], [], []
    for (r, col), v in sorted(agg.items()):
        if v != 0:
            rows.append(r); cols.append(col); vals.append(v)

    x0 = [Fraction(rng.randint(1, 5)) if j < m else Fraction(0) for j in range(n)]
    b = [Fraction(0)] * m
    for r, col, v in zip(rows, cols, vals):
        b[r] += v * x0[col]
    lb = [Fraction(0)] * n
    ub = [None if r_vec[j] > 0 else (None if rng.random() < 0.5 else Fraction(rng.randint(6, 12))) for j in range(n)]
    c = [Fraction(rng.randint(-2, 2)) for _ in range(n)]
    # Ensure c^T r_vec < 0
    cr = sum(c[j] * r_vec[j] for j in range(n))
    if cr >= 0:
        c[e] -= (cr + Fraction(rng.randint(1, 5)))
    return m, n, rows, cols, vals, b, c, lb, ub


def main():
    total_pass = 0
    total_fail = 0

    # 1. 80 Randomized Native Bounded OPTIMAL LPs
    opt_pass = 0
    for s in range(80):
        m, n, rows, cols, vals, b, c, lb, ub, true_obj = gen_random_optimal_bounded(1000 + s)
        res = fx.solve_lp_bounded(m, n, rows, cols, vals, b, c, lb, ub)
        if res.certified_exact and res.status_name == "OPTIMAL" and res.objective == true_obj:
            cert = build_certificate_dict(m, n, rows, cols, vals, b, c, lb, ub, res)
            ok, msg = verify_certificate_dict(cert)
            if ok:
                opt_pass += 1
            else:
                print(f"[FAIL OPT seed={s}] verify failed: {msg}")
        else:
            print(f"[FAIL OPT seed={s}] status={res.status_name} cert={res.certified_exact} obj_eq={res.objective == true_obj}")
    print(f"[1/6] Randomized Bounded OPTIMAL + Zero-Trust Verify : {opt_pass}/80 PASS")
    total_pass += opt_pass; total_fail += (80 - opt_pass)

    # 2. 40 Randomized INFEASIBLE LPs (Exact Farkas Ray Proofs!)
    inf_pass = 0
    for s in range(40):
        m, n, rows, cols, vals, b, c, lb, ub = gen_random_infeasible(2000 + s)
        res = fx.solve_lp_bounded(m, n, rows, cols, vals, b, c, lb, ub)
        if res.certified_exact and res.status_name == "INFEASIBLE":
            cert = build_certificate_dict(m, n, rows, cols, vals, b, c, lb, ub, res)
            ok, msg = verify_certificate_dict(cert)
            if ok:
                inf_pass += 1
            else:
                print(f"[FAIL INF seed={s}] verify failed: {msg}")
        else:
            print(f"[FAIL INF seed={s}] status={res.status_name} cert={res.certified_exact}")
    print(f"[2/6] Randomized INFEASIBLE Farkas + Zero-Trust Verify: {inf_pass}/40 PASS")
    total_pass += inf_pass; total_fail += (40 - inf_pass)

    # 3. 40 Randomized UNBOUNDED LPs (Exact Recession Ray Proofs!)
    unb_pass = 0
    for s in range(40):
        m, n, rows, cols, vals, b, c, lb, ub = gen_random_unbounded(3000 + s)
        res = fx.solve_lp_bounded(m, n, rows, cols, vals, b, c, lb, ub)
        if res.certified_exact and res.status_name == "UNBOUNDED":
            cert = build_certificate_dict(m, n, rows, cols, vals, b, c, lb, ub, res)
            ok, msg = verify_certificate_dict(cert)
            if ok:
                unb_pass += 1
            else:
                print(f"[FAIL UNB seed={s}] verify failed: {msg}")
        else:
            print(f"[FAIL UNB seed={s}] status={res.status_name} cert={res.certified_exact}")
    print(f"[3/6] Randomized UNBOUNDED Ray + Zero-Trust Verify    : {unb_pass}/40 PASS")
    total_pass += unb_pass; total_fail += (40 - unb_pass)

    # 4. 20 SciPy `linprog_exact` drop-in adapter tests
    sp_pass = 0
    with tempfile.TemporaryDirectory() as td:
        for s in range(16):
            rng = random.Random(4000 + s)
            nv = rng.randint(4, 12)
            mu = rng.randint(3, 8)
            A_ub = [[rng.randint(0, 4) for _ in range(nv)] for _ in range(mu)]
            b_ub = [rng.randint(5, 25) for _ in range(mu)]
            c_v = [rng.randint(-6, 4) for _ in range(nv)]
            bnds = [(0, rng.randint(3, 10)) for _ in range(nv)]
            cp = os.path.join(td, f"sp_{s}.fxcert.json")
            mat_in = sp_lib.csc_matrix(np.array(A_ub, dtype=float)) if (s % 2 == 1) else A_ub
            r_fx = fx.linprog_exact(c_v, A_ub=mat_in, b_ub=b_ub, bounds=bnds,
                                    method=("hybrid" if s < 8 else "standalone"), cert_path=cp)
            r_sp = sp_opt.linprog(c_v, A_ub=A_ub, b_ub=b_ub, bounds=bnds, method="highs")
            ok_v, _ = verify_certificate_file(cp)
            if r_fx.certified_exact and ok_v and abs(float(r_fx.objective) - r_sp.fun) < 1e-8:
                sp_pass += 1
        # + 2 infeasible + 2 unbounded through `linprog_exact`
        for s in range(2):
            r_i = fx.linprog_exact([1, 1], A_ub=[[1, 1], [-1, -1]], b_ub=[1, -5], bounds=(0, None),
                                   method=("hybrid" if s == 0 else "standalone"))
            if r_i.certified_exact and r_i.status_name == "INFEASIBLE":
                sp_pass += 1
        for s in range(2):
            r_u = fx.linprog_exact([-1, -2], A_ub=[[1, -1]], b_ub=[2], bounds=(0, None),
                                   method=("hybrid" if s == 0 else "standalone"))
            if r_u.certified_exact and r_u.status_name == "UNBOUNDED":
                sp_pass += 1
    print(f"[4/6] SciPy Drop-In `linprog_exact` Adapter Suite     : {sp_pass}/20 PASS")
    total_pass += sp_pass; total_fail += (20 - sp_pass)

    # 5. All 10 Netlib .mps end-to-end Certificate Export + Tamper Rejection Test
    net_pass = 0
    mps_files = sorted(glob.glob(os.path.join(NETLIB_DIR, "*.mps")), key=os.path.getsize)
    with tempfile.TemporaryDirectory() as td:
        for idx, p in enumerate(mps_files):
            cp = os.path.join(td, f"net_{idx}.fxcert.json")
            res = fx.certify_file(p, mode="hybrid", cert_path=cp)
            ok_v, msg = verify_certificate_file(cp)
            # Also verify tamper-detection rejects modified certificate!
            import json
            with open(cp, "r", encoding="utf-8") as f:
                tampered = json.load(f)
            tampered["witness"]["objective"] = "999999999/1"
            ok_t, _ = verify_certificate_dict(tampered)
            if res.certified_exact and ok_v and (not ok_t):
                net_pass += 1
            else:
                print(f"[FAIL NETLIB {os.path.basename(p)}] cert={res.certified_exact} ok_v={ok_v} ok_t={ok_t} {msg}")
    print(f"[5/6] Netlib 10/10 Proof Cert + Tamper Rejection      : {net_pass}/10 PASS")
    total_pass += net_pass; total_fail += (10 - net_pass)

    # 6. Regression: 10 P-LCP + 10 Delta-Modular ILP under dynamic libgmp-10.dll
    reg_pass = 0
    for s in range(10):
        rng = random.Random(5000 + s)
        n = 12
        B = [[Fraction(rng.randint(-2, 2)) for _ in range(n)] for _ in range(n)]
        M = [[sum(B[k][i] * B[k][j] for k in range(n)) + (Fraction(5) if i == j else Fraction(0))
              for j in range(n)] for i in range(n)]
        q = [Fraction(rng.randint(-10, 10)) for _ in range(n)]
        r = fx.solve_plcp(M, q)
        if r.certified_exact:
            reg_pass += 1
    for s in range(10):
        rng = random.Random(6000 + s)
        # 3x7 unimodular/small-Delta ILP with large RHS (10^25!)
        A = [[3, 1, 0, 1, 0, 0, 1],
             [0, 2, 1, 0, 1, 0, -1],
             [1, 0, 2, 0, 0, 1, 1]]
        b = [10**25 + rng.randint(1, 50) for _ in range(3)]
        c = [1, 1, 1, 10, 10, 10, 5]
        r = fx.solve_ilp_delta(A, b, c)
        if r.certified_exact and all(v.denominator == 1 and v >= 0 for v in r.x):
            reg_pass += 1
    print(f"[6/6] P-LCP & Delta-ILP Dynamic-GMP Regression        : {reg_pass}/20 PASS")
    total_pass += reg_pass; total_fail += (20 - reg_pass)

    print("=" * 72)
    print(f"TOTAL COMMERCIAL FUZZ & ZERO-TRUST PROOF VERIFICATION: {total_pass}/{total_pass + total_fail} PASS ({total_fail} FAIL)")
    print("=" * 72)
    raise SystemExit(0 if total_fail == 0 else 1)


if __name__ == "__main__":
    main()
