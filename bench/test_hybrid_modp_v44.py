"""
FacetEx v4.4 — Zero-Trust Test & Benchmark Suite for Engine 7:
Native C11 F_p Elimination + Coupled LP / SOS |><| Mod-p Hybrid Proof Engine
============================================================================
Tests:
  1. Native C11 `solve_modp_linear` across p in {2, 3, 5, 1000003} and bit-pack
     word boundaries n in {63, 64, 65, 130}: refutations, particular solutions,
     unit deductions, binary 2-var parity locks, elimination-order projections,
     duplicate COO summing, negative values, and error handling.
  2. Coupled LP |><| Mod-2 on 44-var Mobius-Kantor PHP_4^4 + Tseitin 3-XOR
     (ZERO user hints: pure LP feasible, pure Mod-2 feasible, coupled refutes in 1 round!).
  3. Bidirectional Mod-2 -> LP parity-lock collapse (pair locks + units -> exact LP Farkas ray!).
  4. Odd-prime LP |><| Mod-3 dual pinch AND p=5 binary residue contradiction.
  5. Coupled SOS_2 |><| Mod-2:
       (5a) Mobius-Kantor PHP_4^4 + Tseitin 3-XOR (ZERO hints),
       (5b) Genuine non-zero PSD Gram quadratic SOS constraint + Mod-2 parity!
  6. Hostile Anti-Forgery Tamper Suite (6 independent forgery attacks -> 6/6 REJECTED!).
"""

import copy
from fractions import Fraction
import os
import random
import tempfile

import facetex as fx


def _build_mobius_kantor_edges():
    """16-vertex, 24-edge 3-regular Mobius-Kantor generalized Petersen graph GP(8, 3)."""
    edges = []
    # Outer 8-cycle: 0..7
    for i in range(8):
        edges.append((i, (i + 1) % 8))
    # Spokes: i -- (8 + i)
    for i in range(8):
        edges.append((i, 8 + i))
    # Inner star: (8 + i) -- (8 + (i + 3) % 8)
    for i in range(8):
        u, v = 8 + i, 8 + ((i + 3) % 8)
        edges.append((min(u, v), max(u, v)))
    assert len(edges) == 24
    deg = [0] * 16
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    assert all(d == 3 for d in deg)
    return edges


def test_1_native_c11_modp_engine():
    print("[TEST 1] Native C11 fx_modp_rref_and_cert (p=2 bitpack & odd primes)")
    rng = random.Random(4401)

    # 1a. Bit-pack word boundary stress: n in {1, 63, 64, 65, 130} over GF(2)
    for n in (1, 63, 64, 65, 130):
        m = n + 3
        x_true = [rng.randint(0, 1) for _ in range(n)]
        rows, cols, vals = [], [], []
        b = [0] * m
        for i in range(m):
            # sparse random row
            k = min(n, rng.randint(1, min(n, 7)))
            cs = rng.sample(range(n), k)
            rhs = 0
            for c in cs:
                rows.append(i)
                cols.append(int(c))
                vals.append(1)
                rhs ^= int(x_true[int(c)])
            b[i] = rhs
        # Duplicate entry test (adds 1 + 1 == 0 mod 2!)
        rows.extend([0, 0])
        cols.extend([0, 0])
        vals.extend([1, -1])

        res = fx.solve_modp_linear(m, n, 2, rows, cols, vals, b)
        assert res.feasible and res.used_bitpack
        # Verify particular solution A x == b (mod 2)
        acc = [0] * m
        for r, c, v in zip(rows, cols, vals):
            acc[r] = (acc[r] + v * res.x_solution[c]) % 2
        assert acc == [v % 2 for v in b]

        # Now flip one redundant-combination RHS to make it provably infeasible!
        # Append a row equal to XOR of first 3 rows with flipped RHS:
        b_bad = list(b) + [(b[0] ^ b[1] ^ b[2] ^ 1) % 2]
        r_bad, c_bad, v_bad = list(rows), list(cols), list(vals)
        for r, c, v in zip(rows, cols, vals):
            if r in (0, 1, 2):
                r_bad.append(m)
                c_bad.append(c)
                v_bad.append(v)
        res_bad = fx.solve_modp_linear(m + 1, n, 2, r_bad, c_bad, v_bad, b_bad)
        assert not res_bad.feasible and res_bad.used_bitpack
        # Independently verify y^T A == 0, y^T b == 1 (mod 2)
        yA = [0] * n
        for r, c, v in zip(r_bad, c_bad, v_bad):
            yA[c] = (yA[c] + res_bad.cert_y[r] * v) % 2
        yb = sum(res_bad.cert_y[i] * b_bad[i] for i in range(m + 1)) % 2
        assert all(v == 0 for v in yA) and yb == 1

    # 1b. Odd primes p in {3, 5, 17, 1000003} with negative entries & refutation
    for p in (3, 5, 17, 1000003):
        n, m = 12, 15
        x_true = [rng.randint(0, p - 1) for _ in range(n)]
        rows, cols, vals, b = [], [], [], [0] * m
        for i in range(m):
            rhs = 0
            for j in rng.sample(range(n), 4):
                val = rng.randint(-2 * p, 2 * p - 1)
                rows.append(i)
                cols.append(int(j))
                vals.append(val)
                rhs = (rhs + val * x_true[int(j)]) % p
            b[i] = rhs - p  # negative RHS test
        res = fx.solve_modp_linear(m, n, p, rows, cols, vals, b)
        assert res.feasible and (not res.used_bitpack)
        acc = [0] * m
        for r, c, v in zip(rows, cols, vals):
            acc[r] = (acc[r] + v * res.x_solution[c]) % p
        assert acc == [v % p for v in b]

        # Force exact mod-p refutation: row m = 2*row0 - 3*row1 with RHS shifted by +1
        r_bad, c_bad, v_bad = list(rows), list(cols), list(vals)
        for r, c, v in zip(rows, cols, vals):
            if r == 0:
                r_bad.append(m); c_bad.append(c); v_bad.append(2 * v)
            elif r == 1:
                r_bad.append(m); c_bad.append(c); v_bad.append(-3 * v)
        b_bad = list(b) + [(2 * b[0] - 3 * b[1] + 1) % p]
        res_bad = fx.solve_modp_linear(m + 1, n, p, r_bad, c_bad, v_bad, b_bad)
        assert not res_bad.feasible
        yA = [0] * n
        for r, c, v in zip(r_bad, c_bad, v_bad):
            yA[c] = (yA[c] + res_bad.cert_y[r] * v) % p
        yb = sum(res_bad.cert_y[i] * b_bad[i] for i in range(m + 1)) % p
        assert all(v == 0 for v in yA) and yb == 1

    # 1c. Verify unit deductions, binary pair locks, and elimination-order projection!
    # System: x0 + x1 == 1, x1 + x2 == 0, x3 == 1 (mod 2) -> units: x3=1; pairs: x0+x2=1, x1+x2=0!
    res_d = fx.solve_modp_linear(
        3, 4, 2,
        [0, 0, 1, 1, 2],
        [0, 1, 1, 2, 3],
        [1, 1, 1, 1, 1],
        [1, 0, 1],
    )
    assert res_d.feasible
    assert any(col == 3 and val == 1 for col, val, _ in res_d.unit_deductions)
    assert len(res_d.pair_deductions) == 2

    # 1d. Non-prime rejection
    for bad_p in (0, 1, 4, 6, 9, 15):
        try:
            fx.solve_modp_linear(1, 1, bad_p, [0], [0], [1], [0])
            raise AssertionError(f"Should have rejected non-prime p={bad_p}")
        except ValueError:
            pass
    print("  [PASS] Native C11 F_p engine verified across p=2..1000003 & all word boundaries!")


def test_2_mobius_kantor_lp_mod2():
    print("[TEST 2] Coupled LP |><| Mod-2 on Mobius-Kantor PHP_4^4 + Tseitin 3-XOR (ZERO hints)")
    edges = _build_mobius_kantor_edges()
    # Variables:
    #   0..15  : PHP_4^4 binary variables x_{p,h} (p=0..3, h=0..3)
    #   16..39 : 24 Tseitin binary edge variables e_0..e_23 on Mobius-Kantor graph
    #   40..43 : 4 nonnegative slack variables s_0..s_3 for hole capacities sum_p x_{p,h} + s_h = 1
    n = 44
    lp_rows, lp_cols, lp_vals, lp_b = [], [], [], []
    # 4 pigeon equalities: sum_h x_{p,h} = 1 (rows 0..3)
    for pg in range(4):
        for h in range(4):
            lp_rows.append(pg); lp_cols.append(4 * pg + h); lp_vals.append(1)
        lp_b.append(1)
    # 4 hole capacity constraints: sum_p x_{p,h} + s_h = 1 (rows 4..7)
    for h in range(4):
        for pg in range(4):
            lp_rows.append(4 + h); lp_cols.append(4 * pg + h); lp_vals.append(1)
        lp_rows.append(4 + h); lp_cols.append(40 + h); lp_vals.append(1)
        lp_b.append(1)

    lb = [0] * 40 + [0] * 4
    ub = [1] * 40 + [1] * 4

    # 16 Tseitin 3-XOR congruences: for vertex v in 0..15,
    #   x_v + sum_{e incident to v} e == charge[v] (mod 2)
    # with total charge = 1 (odd!), whereas PHP forces sum_v x_v = 4 (even!)
    mp_rows, mp_cols, mp_vals, mp_b = [], [], [], []
    for v in range(16):
        mp_rows.append(v); mp_cols.append(v); mp_vals.append(1)
        for ei, (u, w) in enumerate(edges):
            if u == v or w == v:
                mp_rows.append(v); mp_cols.append(16 + ei); mp_vals.append(1)
        mp_b.append(1 if v == 0 else 0)

    # Confirm BOTH pure LP and pure Mod-2 are individually FEASIBLE!
    pure_lp = fx.solve_lp_bounded(8, n, lp_rows, lp_cols, lp_vals, lp_b, [0] * n, lb, ub)
    assert pure_lp.certified_exact and pure_lp.status_name == "OPTIMAL", "Pure LP should be feasible!"
    pure_mp = fx.solve_modp_linear(16, n, 2, mp_rows, mp_cols, mp_vals, mp_b)
    assert pure_mp.feasible, "Pure Mod-2 should be feasible!"

    # Now run FacetEx Coupled LP |><| Mod-2 with ZERO user hints!
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "mobius_kantor_lp_mod2.fxcert.json")
        res = fx.certify_hybrid_lp_modp_infeasibility(
            n=n,
            lp_rows=lp_rows, lp_cols=lp_cols, lp_vals=lp_vals, lp_b=lp_b,
            lb=lb, ub=ub,
            modp_rows=mp_rows, modp_cols=mp_cols, modp_vals=mp_vals, modp_b=mp_b,
            p=2,
            binary_vars=list(range(44)),
            model_name="mobius_kantor_php4_tseitin",
            cert_path=cpath,
        )
        assert res.certified_exact and res.termination == "modp_refutation"
        ok, msg = fx.verify_certificate_file(cpath)
        assert ok, f"Independent verifier failed: {msg}"
        print(f"  [PASS] {msg} ({res.elapsed_ms:.2f} ms)")


def test_3_bidirectional_parity_lock_to_lp_farkas():
    print("[TEST 3] Bidirectional Mod-2 -> LP Binary Parity-Lock Collapse -> Exact Farkas Ray")
    # 5 binary variables x0..x4:
    #   LP: x0 + x1 + x2 + x3 <= 2  (via x0+x1+x2+x3 + s = 2, 0 <= s <= 2) -> LP feasible (x=0)!
    #   Mod-2:
    #     x0 + x1 == 1 (mod 2) -> binary lock x0 + x1 = 1!
    #     x2 + x3 == 1 (mod 2) -> binary lock x2 + x3 = 1!
    #     x4 == 1      (mod 2) -> binary unit x4 = 1!
    #     Plus LP row: x0 + x1 + x2 + x3 + x4 + s = 2 (0 <= s <= 2) => 1 + 1 + 1 + s = 2 => s = -1 < 0 -> INFEASIBLE!
    # Notice pure LP is feasible (x0=x1=x2=x3=x4=0, s=2), pure Mod-2 is feasible!
    n = 6  # x0..x4 binary, x5 = s in [0, 2]
    lp_rows = [0, 0, 0, 0, 0, 0]
    lp_cols = [0, 1, 2, 3, 4, 5]
    lp_vals = [1, 1, 1, 1, 1, 1]
    lp_b = [2]
    lb = [0, 0, 0, 0, 0, 0]
    ub = [1, 1, 1, 1, 1, 2]

    # Hide the locks behind linear combinations so C11 RREF has to extract them!
    # Row 0: x0 + x1 + x4 == 0 (mod 2)
    # Row 1: x2 + x3 + x4 == 0 (mod 2)
    # Row 2: x4 == 1 (mod 2)
    mp_rows = [0, 0, 0, 1, 1, 1, 2]
    mp_cols = [0, 1, 4, 2, 3, 4, 4]
    mp_vals = [1, 1, 1, 1, 1, 1, 1]
    mp_b = [0, 0, 1]

    res = fx.certify_hybrid_lp_modp_infeasibility(
        n=n,
        lp_rows=lp_rows, lp_cols=lp_cols, lp_vals=lp_vals, lp_b=lp_b,
        lb=lb, ub=ub,
        modp_rows=mp_rows, modp_cols=mp_cols, modp_vals=mp_vals, modp_b=mp_b,
        p=2,
        binary_vars=[0, 1, 2, 3, 4],
        model_name="parity_lock_lp_farkas",
    )
    assert res.certified_exact and res.termination == "lp_farkas"
    ok, msg = fx.verify_certificate_dict(res.certificate)
    assert ok, msg
    print(f"  [PASS] {msg} ({res.elapsed_ms:.2f} ms)")


def test_4_odd_prime_and_binary_residue():
    print("[TEST 4] Odd-Prime LP |><| Mod-3 Pinch & Mod-5 Binary Residue Contradiction")
    # 4a. Mod-3: LP pins x0 + x1 + x2 + x3 = 4 (via 2 inequalities: >= 7/2 and <= 9/2, Chvatal-Gomory pinch!),
    #     while Mod-3 requires x0 + x1 + x2 + x3 == 0 (mod 3)!
    #     4 binary vars x0..x3 + 2 slacks s1, s2 >= 0:
    #       x0+x1+x2+x3 - s1 = 7/2
    #       x0+x1+x2+x3 + s2 = 9/2
    lp_rows = [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
    lp_cols = [0, 1, 2, 3, 4, 0, 1, 2, 3, 5]
    lp_vals = [1, 1, 1, 1, -1, 1, 1, 1, 1, 1]
    lp_b = [Fraction(7, 2), Fraction(9, 2)]
    lb = [0, 0, 0, 0, 0, 0]
    ub = [1, 1, 1, 1, 10, 10]
    mp_rows = [0, 0, 0, 0]
    mp_cols = [0, 1, 2, 3]
    mp_vals = [1, 1, 1, 1]
    mp_b = [0]
    res3 = fx.certify_hybrid_lp_modp_infeasibility(
        n=6,
        lp_rows=lp_rows, lp_cols=lp_cols, lp_vals=lp_vals, lp_b=lp_b,
        lb=lb, ub=ub,
        modp_rows=mp_rows, modp_cols=mp_cols, modp_vals=mp_vals, modp_b=mp_b,
        p=3,
        binary_vars=[0, 1, 2, 3],
        model_name="chvatal_pinch_mod3",
    )
    assert res3.certified_exact and res3.termination == "modp_refutation"
    ok3, msg3 = fx.verify_certificate_dict(res3.certificate)
    assert ok3, msg3
    print(f"  [PASS] (4a) {msg3}")

    # 4b. Mod-5 binary residue contradiction: 2*x0 == 1 (mod 5) => x0 == 3 (mod 5), impossible for x0 in {0, 1}!
    res5 = fx.certify_hybrid_lp_modp_infeasibility(
        n=2,
        lp_rows=[], lp_cols=[], lp_vals=[], lp_b=[],
        lb=[0, 0], ub=[1, 1],
        modp_rows=[0, 0, 1], modp_cols=[0, 1, 1], modp_vals=[2, 1, 1], modp_b=[1, 0],
        p=5,
        binary_vars=[0, 1],
        model_name="mod5_binary_residue",
    )
    assert res5.certified_exact and res5.termination == "binary_residue_contradiction"
    ok5, msg5 = fx.verify_certificate_dict(res5.certificate)
    assert ok5, msg5
    print(f"  [PASS] (4b) {msg5}")


def test_5_coupled_sos_mod2():
    print("[TEST 5] Coupled SOS_2 |><| Mod-2 (Mobius-Kantor PHP_4^4 + Genuine Quadratic SOS Gram)")
    # 5a. Mobius-Kantor PHP_4^4 + Tseitin 3-XOR in SOS_2 |><| Mod-2 (40 binary vars, ZERO hints!)
    edges = _build_mobius_kantor_edges()
    n = 40
    var_names = [f"x_{p}_{h}" for p in range(4) for h in range(4)] + [f"e_{i}" for i in range(24)]
    z = (0,) * n
    def e_mon(j):
        return tuple(1 if t == j else 0 for t in range(n))

    poly_eqs = []
    for pg in range(4):
        h = {z: Fraction(-1)}
        for hole in range(4):
            h[e_mon(4 * pg + hole)] = Fraction(1)
        poly_eqs.append(h)

    poly_ineqs = []
    for hole in range(4):
        g = {z: Fraction(1)}
        for pg in range(4):
            g[e_mon(4 * pg + hole)] = Fraction(-1)
        poly_ineqs.append(g)

    mp_rows, mp_cols, mp_vals, mp_b = [], [], [], []
    for v in range(16):
        mp_rows.append(v); mp_cols.append(v); mp_vals.append(1)
        for ei, (u, w) in enumerate(edges):
            if u == v or w == v:
                mp_rows.append(v); mp_cols.append(16 + ei); mp_vals.append(1)
        mp_b.append(1 if v == 0 else 0)

    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "mobius_kantor_sos_mod2.fxcert.json")
        res_mk = fx.certify_hybrid_sos_modp_infeasibility(
            var_names=var_names,
            poly_eqs=poly_eqs,
            poly_ineqs=poly_ineqs,
            modp_rows=mp_rows, modp_cols=mp_cols, modp_vals=mp_vals, modp_b=mp_b,
            p=2,
            binary_vars=list(range(n)),
            degree=2,
            model_name="mobius_kantor_sos2_mod2",
            cert_path=cpath,
        )
        assert res_mk.certified_exact and res_mk.mode == "SOS_MODP"
        ok_mk, msg_mk = fx.verify_certificate_file(cpath)
        assert ok_mk, msg_mk
        print(f"  [PASS] (5a) {msg_mk} ({res_mk.elapsed_ms:.2f} ms)")

    # 5b. Genuine quadratic SOS constraint (NO linear equality pins x0+x1=2; ONLY quadratic SOS does!):
    #     Variables x0, x1 in {0, 1}, quadratic inequality: -(x0 + x1 - 2)^2 >= 0  (i.e. -x0^2 - 2 x0 x1 - x1^2 + 4 x0 + 4 x1 - 4 >= 0)
    #     Wait: on R^2, -(x0 + x1 - 2)^2 >= 0 forces x0 + x1 = 2, and its SOS proof uses a NONZERO 3x3 PSD Gram matrix Q!
    #     Check: (x0 + x1 - 2) - (-1/4) = (1/4)(2(x0+x1-2) + 1)^2 - (x0+x1-2)^2  => strictly > 1 (so x0+x1 >= 2 in Z!)
    #            2 + 1/4 - (x0 + x1) = (1/4)(2(x0+x1-2) - 1)^2 - (x0+x1-2)^2   => strictly < 3 (so x0+x1 <= 2 in Z!)
    #     Even simpler exact quadratic equality on binary x0, x1:
    #       g(x) = x0 * x1 - 1 >= 0  (Wait: on {0,1}^2, x0*x1 >= 1 forces x0=x1=1 => x0+x1=2!)
    #     Check SOS degree-2 proof of x0 + x1 - 2 >= 0 from g(x) = x0*x1 - 1 >= 0 and x_i^2 = x_i:
    #       (x0 + x1 - 2) = (x0 - x1)^2 + 2*(x0*x1 - 1) - (x0^2 - x0) - (x1^2 - x1)!!
    #       AND upper bound 2 - (x0 + x1) = (1 - x0)^2 + (1 - x1)^2 + (x0^2 - x0) + (x1^2 - x1)!!
    #     BOTH bounds genuinely require NONZERO PSD Gram matrices Q (pure linear LP CANNOT prove x0+x1=2 from x0*x1 >= 1)!
    #     And Mod-2 requires x0 + x1 == 1 (mod 2) -> contradiction!
    vn2 = ["x0", "x1"]
    g_quad = {(1, 1): Fraction(1), (0, 0): Fraction(-1)}  # x0 * x1 - 1 >= 0
    res_q = fx.certify_hybrid_sos_modp_infeasibility(
        var_names=vn2,
        poly_eqs=[],
        poly_ineqs=[g_quad],
        modp_rows=[0, 0], modp_cols=[0, 1], modp_vals=[1, 1], modp_b=[1],
        p=2,
        binary_vars=[0, 1],
        degree=2,
        model_name="quadratic_sos_gram_mod2",
    )
    assert res_q.certified_exact and res_q.mode == "SOS_MODP"
    # Verify the lower SOS Gram matrix is genuinely nontrivial (size 3x3, nonzero!)
    lo_blk = res_q.certificate["witness"]["steps"][0]["lower_sos"]
    assert len(lo_blk["basis_monomials"]) == 3
    assert any(v != "0" for v in lo_blk["Q_upper"]), "Expected genuinely nonzero quadratic SOS Gram Q!"
    ok_q, msg_q = fx.verify_certificate_dict(res_q.certificate)
    assert ok_q, msg_q
    print(f"  [PASS] (5b) {msg_q} (verified nonzero 3x3 exact rational PSD Gram Q!)")
    return res_q.certificate


def test_6_hostile_tamper_audit(sos_cert: dict):
    print("[TEST 6] Hostile Anti-Forgery Tamper Audit (6 independent forgery attacks)")
    # Attack 1: Tamper problem SHA-256
    c1 = copy.deepcopy(sos_cert)
    c1["problem"]["modp"]["b"][0] = (c1["problem"]["modp"]["b"][0] + 1) % 2
    ok, _ = fx.verify_certificate_dict(c1)
    assert not ok, "Tampered problem payload should fail SHA-256!"

    # Attack 2: Tamper y_refute
    c2 = copy.deepcopy(sos_cert)
    c2["witness"]["final"]["y_refute"][0] ^= 1
    ok, _ = fx.verify_certificate_dict(c2)
    assert not ok, "Tampered y_refute should fail!"

    # Attack 3: Tamper SOS Gram matrix Q_upper
    c3 = copy.deepcopy(sos_cert)
    c3["witness"]["steps"][0]["lower_sos"]["Q_upper"][0] = "999/1"
    ok, _ = fx.verify_certificate_dict(c3)
    assert not ok, "Tampered Gram matrix Q should fail!"

    # Attack 4: Negative inequality multiplier tau
    c4 = copy.deepcopy(sos_cert)
    c4["witness"]["steps"][0]["lower_sos"]["ineq_multipliers"][0] = "-1"
    ok, _ = fx.verify_certificate_dict(c4)
    assert not ok, "Negative tau multiplier should fail!"

    # Attack 5: Composite modulus p = 6 (recomputed SHA-256)
    c5 = copy.deepcopy(sos_cert)
    c5["problem"]["modulus"] = 6
    c5["problem_sha256"] = fx.compute_hybrid_modp_problem_sha256(c5["problem"])
    ok, _ = fx.verify_certificate_dict(c5)
    assert not ok, "Composite modulus p=6 should be rejected!"

    # Attack 6: Tamper gamma bound to weaken pinch so it no longer pins an integer
    c6 = copy.deepcopy(sos_cert)
    c6["witness"]["steps"][0]["lower_sos"]["gamma"] = "0"
    ok, _ = fx.verify_certificate_dict(c6)
    assert not ok, "Weakened SOS gamma should fail!"

    print("  [PASS] 6/6 hostile forgery attacks REJECTED by pure-Python verifier!")


if __name__ == "__main__":
    print("=" * 78)
    print(f"FACETEX v{fx.__version__} — ENGINE 7 HYBRID LP/SOS |><| MOD-P ZERO-TRUST SUITE")
    print("=" * 78)
    test_1_native_c11_modp_engine()
    test_2_mobius_kantor_lp_mod2()
    test_3_bidirectional_parity_lock_to_lp_farkas()
    test_4_odd_prime_and_binary_residue()
    sos_cert = test_5_coupled_sos_mod2()
    test_6_hostile_tamper_audit(sos_cert)
    print("=" * 78)
    print("ALL 6 ENGINE-7 ZERO-TRUST SUITES PASSED 100%!")
    print("=" * 78)
