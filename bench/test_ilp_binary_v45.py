"""
FacetEx v4.5 Verification Suite — General Exact 0-1 Binary ILP Branch-and-Cut
==============================================================================
Tests `solve_ilp_binary` + `FacetEx-ILP-Cert-v1` zero-trust certification:
  1. 0-1 Knapsack (vs exhaustive brute-force + CG cuts + exact cert)
  2. Odd-Cycle Max Independent Set (fractional root LP -> CG cuts + B&C)
  3. Parity-Constrained 0-1 Knapsack (F_2 C11 mod-p pruning + brute-force match)
  4. Mod-3 Constrained Binary Optimization (p=3 + binary residue pruning)
  5. Infeasible LP + Parity Instance (LP feasible at x=1/2 -> certified INFEASIBLE)
  6. Mixed-Binary ILP (binary + continuous variables with exact rational objective)
  7. Hostile Anti-Forgery Audit (7 distinct certificate tampering attacks -> 7/7 REJECTED)

Zero external Python dependencies (pure stdlib + libfacetex).
"""
import copy
from fractions import Fraction
import json
import os
import sys
import tempfile

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))

import facetex as fx


def _brute_force_binary(c, A_ub=None, b_ub=None, A_eq=None, b_eq=None, mp_eqs=None, p=2):
    n = len(c)
    best = None
    best_x = None
    for mask in range(1 << n):
        x = [(mask >> j) & 1 for j in range(n)]
        ok = True
        if A_ub is not None:
            for row, rhs in zip(A_ub, b_ub):
                if sum(Fraction(a) * x[j] for j, a in enumerate(row)) > Fraction(rhs):
                    ok = False
                    break
        if ok and A_eq is not None:
            for row, rhs in zip(A_eq, b_eq):
                if sum(Fraction(a) * x[j] for j, a in enumerate(row)) != Fraction(rhs):
                    ok = False
                    break
        if ok and mp_eqs is not None:
            for row, rhs in mp_eqs:
                if sum(a * x[j] for j, a in enumerate(row)) % p != (rhs % p):
                    ok = False
                    break
        if ok:
            val = sum(Fraction(c[j]) * x[j] for j in range(n))
            if best is None or val < best:
                best = val
                best_x = x
    return best, best_x


def test_1_knapsack(tmpdir):
    # Maximize 10x0 + 13x1 + 18x2 + 31x3 + 7x4 + 15x5 + 9x6 + 12x7
    # s.t.     11x0 + 15x1 + 20x2 + 35x3 + 10x4 + 33x5 + 14x6 + 19x7 <= 55
    c = [-10, -13, -18, -31, -7, -15, -9, -12]
    A_ub = [[11, 15, 20, 35, 10, 33, 14, 19]]
    b_ub = [55]
    bf_obj, _ = _brute_force_binary(c, A_ub=A_ub, b_ub=b_ub)

    cert_path = os.path.join(tmpdir, "t1_knapsack.fxcert.json")
    res = fx.solve_ilp_binary(c, A_ub=A_ub, b_ub=b_ub, model_name="knapsack_8", cert_path=cert_path)
    assert res.certified_exact and res.status == "OPTIMAL", res
    assert res.objective == bf_obj, f"Expected {bf_obj}, got {res.objective}"
    assert res.cuts_added >= 1, "Expected exact CG cuts >= 1 on Knapsack-8"
    ok, msg = fx.verify_certificate_file(cert_path)
    assert ok, msg
    print(f"[PASS] Test 1 Knapsack-8: obj={res.objective} (bf={bf_obj}), cuts={res.cuts_added}, nodes={res.nodes_explored} | {msg}")
    return res.certificate


def test_2_odd_cycle_mis(tmpdir):
    # Max independent set on 5-cycle + chordal gadgets (7 nodes, fractional root LP x=1/2!)
    # Edges of C5 (0-1-2-3-4-0) + triangle (4-5-6-4)
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (4, 5), (5, 6), (6, 4)]
    n = 7
    c = [-1] * n
    A_ub = [[1 if j in (u, v) else 0 for j in range(n)] for (u, v) in edges]
    b_ub = [1] * len(edges)
    bf_obj, _ = _brute_force_binary(c, A_ub=A_ub, b_ub=b_ub)

    cert_path = os.path.join(tmpdir, "t2_odd_cycle_mis.fxcert.json")
    res = fx.solve_ilp_binary(c, A_ub=A_ub, b_ub=b_ub, model_name="odd_cycle_mis_7", cert_path=cert_path)
    assert res.certified_exact and res.status == "OPTIMAL", res
    assert res.objective == bf_obj, f"Expected {bf_obj}, got {res.objective}"
    assert res.cuts_added >= 1, "Expected exact CG cuts >= 1 on Odd-Cycle MIS-7"
    ok, msg = fx.verify_certificate_file(cert_path)
    assert ok, msg
    print(f"[PASS] Test 2 Odd-Cycle MIS-7: obj={res.objective} (bf={bf_obj}), cuts={res.cuts_added}, nodes={res.nodes_explored} | {msg}")
    return res.certificate


def test_3_parity_knapsack_f2(tmpdir):
    # 10-variable knapsack + 4 F_2 parity constraints!
    c = [-9, -11, -7, -15, -6, -13, -8, -10, -14, -5]
    A_ub = [
        [5, 7, 4, 9, 3, 8, 5, 6, 8, 3],
        [1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    ]
    b_ub = [26, 3]
    mp_eqs = [
        ([1, 1, 1, 0, 0, 0, 0, 0, 0, 0], 1),
        ([0, 0, 1, 1, 1, 0, 0, 0, 0, 0], 0),
        ([0, 0, 0, 0, 1, 1, 1, 0, 0, 0], 1),
        ([1, 0, 0, 0, 0, 0, 1, 1, 1, 1], 0),
    ]
    bf_obj, _ = _brute_force_binary(c, A_ub=A_ub, b_ub=b_ub, mp_eqs=mp_eqs, p=2)
    mp_r, mp_c, mp_v, mp_b = [], [], [], []
    for i, (row, rhs) in enumerate(mp_eqs):
        for j, v in enumerate(row):
            if v:
                mp_r.append(i); mp_c.append(j); mp_v.append(v)
        mp_b.append(rhs)

    cert_path = os.path.join(tmpdir, "t3_parity_knapsack.fxcert.json")
    res = fx.solve_ilp_binary(
        c, A_ub=A_ub, b_ub=b_ub,
        modp_rows=mp_r, modp_cols=mp_c, modp_vals=mp_v, modp_b=mp_b, modulus=2,
        model_name="parity_knapsack_10", cert_path=cert_path,
    )
    assert res.certified_exact and res.status == "OPTIMAL", res
    assert res.objective == bf_obj, f"Expected {bf_obj}, got {res.objective}"
    assert res.modp_prunes > 0, "Expected C11 mod-2 parity prunes > 0!"
    ok, msg = fx.verify_certificate_file(cert_path)
    assert ok, msg
    print(f"[PASS] Test 3 Parity Knapsack-10 (F_2): obj={res.objective} (bf={bf_obj}), modp_prunes={res.modp_prunes}, nodes={res.nodes_explored} | {msg}")
    return res.certificate


def test_4_mod3_binary_opt(tmpdir):
    # 6 binary vars with mod-3 congruences + linear weights; exercises p=3 and residue pruning!
    c = [-5, -8, -4, -9, -6, -7]
    A_ub = [[1, 1, 1, 1, 1, 1]]
    b_ub = [4]
    mp_eqs = [
        ([1, 1, 1, 0, 0, 0], 2),   # x0 + x1 + x2 == 2 (mod 3)
        ([1, 2, 0, 1, 0, 0], 1),   # x0 + 2x1 + x3 == 1 (mod 3)
        ([0, 0, 1, 1, 1, 1], 0),   # x2 + x3 + x4 + x5 == 0 (mod 3)
    ]
    bf_obj, _ = _brute_force_binary(c, A_ub=A_ub, b_ub=b_ub, mp_eqs=mp_eqs, p=3)
    mp_r, mp_c, mp_v, mp_b = [], [], [], []
    for i, (row, rhs) in enumerate(mp_eqs):
        for j, v in enumerate(row):
            if v:
                mp_r.append(i); mp_c.append(j); mp_v.append(v)
        mp_b.append(rhs)

    cert_path = os.path.join(tmpdir, "t4_mod3_opt.fxcert.json")
    res = fx.solve_ilp_binary(
        c, A_ub=A_ub, b_ub=b_ub,
        modp_rows=mp_r, modp_cols=mp_c, modp_vals=mp_v, modp_b=mp_b, modulus=3,
        model_name="mod3_binary_6", cert_path=cert_path,
    )
    assert res.certified_exact and res.status == "OPTIMAL", res
    assert res.objective == bf_obj, f"Expected {bf_obj}, got {res.objective}"
    ok, msg = fx.verify_certificate_file(cert_path)
    assert ok, msg
    print(f"[PASS] Test 4 Mod-3 Binary Opt-6: obj={res.objective} (bf={bf_obj}), modp_prunes={res.modp_prunes}, nodes={res.nodes_explored} | {msg}")
    return res.certificate


def test_5_infeasible_lp_parity(tmpdir):
    # 5 binary variables with sum(x) == 2 (so LP is feasible at x=(2/5,...,2/5) and integer x=(1,1,0,0,0)),
    # PLUS F_2 constraints forcing x0+x1+x2 == 1, x2+x3+x4 == 0, x0+x1+x3+x4 == 0 -> contradiction!
    # Wait: even nicer, x0+x1 == 1, x1+x2 == 1, x2+x0 == 1 (mod 2) -> direct F_2 refutation,
    # AND let's make it genuinely coupled (LP + F_2 BOTH needed!):
    #   LP: x0 + x1 + x2 + x3 == 2  (automatically lifts into mod 2 as x0+x1+x2+x3 == 0!)
    #   Mod 2: x0 + x1 == 1, x2 + x3 == 0  -> combined with lifted LP row gives 0 == 1 (mod 2) INFEASIBLE!
    c = [1, 2, 3, 4]
    A_eq = [[1, 1, 1, 1]]
    b_eq = [2]
    mp_r = [0, 0, 1, 1]
    mp_c = [0, 1, 2, 3]
    mp_v = [1, 1, 1, 1]
    mp_b = [1, 0]

    cert_path = os.path.join(tmpdir, "t5_infeas.fxcert.json")
    res = fx.solve_ilp_binary(
        c, A_eq=A_eq, b_eq=b_eq,
        modp_rows=mp_r, modp_cols=mp_c, modp_vals=mp_v, modp_b=mp_b, modulus=2,
        model_name="coupled_infeas_4", cert_path=cert_path,
    )
    assert res.certified_exact and res.status == "INFEASIBLE", res
    assert res.modp_prunes >= 1
    ok, msg = fx.verify_certificate_file(cert_path)
    assert ok, msg
    print(f"[PASS] Test 5 Coupled LP+Parity INFEASIBLE: nodes={res.nodes_explored}, modp_prunes={res.modp_prunes} | {msg}")
    return res.certificate


def test_6_mixed_binary_continuous(tmpdir):
    # Mixed-binary: x0, x1, x2 in {0, 1}, y in [0, 10] continuous!
    # min  3x0 + 5x1 + 4x2 - (3/2) y
    # s.t. y <= 2x0 + 3x1 + 2x2
    #      x0 + x1 + x2 <= 2
    # Optimal: choose x0=1, x1=1, x2=0 -> y=5 -> obj = 3 + 5 - 15/2 = 1/2
    # Check x0=1, x2=1, x1=0 -> y=4 -> obj = 3 + 4 - 6 = 1
    # Check x1=1, x2=1, x0=0 -> y=5 -> obj = 5 + 4 - 15/2 = 3/2
    # Check all 0 -> y=0 -> obj = 0! AHA! Global min is x=(0,0,0), y=0, obj=0!
    # Let's enforce y >= 3 so x=(0,0,0) is infeasible -> optimum is x=(1,1,0), y=5, obj = 1/2!
    c = [3, 5, 4, Fraction(-3, 2)]
    A_ub = [
        [-2, -3, -2, 1],   # y - 2x0 - 3x1 - 2x2 <= 0
        [1, 1, 1, 0],      # x0 + x1 + x2 <= 2
    ]
    b_ub = [0, 2]
    bounds = [(0, 1), (0, 1), (0, 1), (3, 10)]
    cert_path = os.path.join(tmpdir, "t6_mixed_bin.fxcert.json")
    res = fx.solve_ilp_binary(
        c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, binary_vars=[0, 1, 2],
        model_name="mixed_binary_4", cert_path=cert_path,
    )
    assert res.certified_exact and res.status == "OPTIMAL", res
    assert res.objective == Fraction(1, 2), f"Expected 1/2, got {res.objective}"
    ok, msg = fx.verify_certificate_file(cert_path)
    assert ok, msg
    print(f"[PASS] Test 6 Mixed-Binary (with continuous y): obj={res.objective}, x={res.x} | {msg}")
    return res.certificate


def _mutate_first_leaf(node, target_kind, mutator):
    if node["kind"] == target_kind:
        mutator(node)
        return True
    if node["kind"] == "branch":
        return _mutate_first_leaf(node["left_0"], target_kind, mutator) or _mutate_first_leaf(node["right_1"], target_kind, mutator)
    return False


def test_7_hostile_tamper_audit(cert_knap, cert_parity, cert_infeas):
    # Attack 1: Mutate SHA-256
    bad1 = copy.deepcopy(cert_knap)
    bad1["problem_sha256"] = "0" * 64
    ok, m = fx.verify_certificate_dict(bad1)
    assert not ok, "Attack 1 should fail"

    # Attack 2: Fake better objective
    bad2 = copy.deepcopy(cert_knap)
    bad2["witness"]["objective"] = "-999"
    ok, m = fx.verify_certificate_dict(bad2)
    assert not ok, "Attack 2 should fail"

    # Attack 3: Corrupt leaf_bound y_dual
    bad3 = copy.deepcopy(cert_knap)
    assert _mutate_first_leaf(bad3["witness"]["tree"], "leaf_bound", lambda nd: nd["y_dual"].__setitem__(0, "99999"))
    ok, m = fx.verify_certificate_dict(bad3)
    assert not ok, "Attack 3 should fail"

    # Attack 4: Corrupt CG cut u_dual (if knapsack has cuts; otherwise inject fake tightened cut)
    bad4 = copy.deepcopy(cert_knap)
    if bad4["witness"]["cuts"]:
        bad4["witness"]["cuts"][0]["beta_cut"] -= 1
    else:
        bad4["witness"]["cuts"].append({"a_cut": [1] + [0] * (bad4["problem"]["n_tot"] - 1), "beta_cut": -1, "u_dual": ["0"] * bad4["problem"]["m_init"]})
    ok, m = fx.verify_certificate_dict(bad4)
    assert not ok, "Attack 4 should fail"

    # Attack 5: Corrupt leaf_modp y_refute
    bad5 = copy.deepcopy(cert_parity)
    assert _mutate_first_leaf(bad5["witness"]["tree"], "leaf_modp", lambda nd: nd.__setitem__("y_refute", [0] * len(nd["y_refute"])))
    ok, m = fx.verify_certificate_dict(bad5)
    assert not ok, "Attack 5 should fail"

    # Attack 6: Drop right_1 branch child
    bad6 = copy.deepcopy(cert_parity)
    assert bad6["witness"]["tree"]["kind"] == "branch"
    del bad6["witness"]["tree"]["right_1"]
    ok, m = fx.verify_certificate_dict(bad6)
    assert not ok, "Attack 6 should fail"

    # Attack 7: Inject leaf_bound inside INFEASIBLE cert
    bad7 = copy.deepcopy(cert_infeas)
    bad7["witness"]["tree"] = {"kind": "leaf_bound", "y_dual": ["0"] * bad7["problem"]["m_init"]}
    ok, m = fx.verify_certificate_dict(bad7)
    assert not ok, "Attack 7 should fail"

    print("[PASS] Test 7 Hostile Anti-Forgery Audit: 7/7 tampering attacks cleanly REJECTED!")


def main():
    with tempfile.TemporaryDirectory() as tmpdir:
        c1 = test_1_knapsack(tmpdir)
        c2 = test_2_odd_cycle_mis(tmpdir)
        c3 = test_3_parity_knapsack_f2(tmpdir)
        c4 = test_4_mod3_binary_opt(tmpdir)
        c5 = test_5_infeasible_lp_parity(tmpdir)
        c6 = test_6_mixed_binary_continuous(tmpdir)
        test_7_hostile_tamper_audit(c1, c3, c5)
    print("\nALL 7/7 FACETEX v4.5 BINARY ILP BRANCH-AND-CUT TESTS PASSED!")


if __name__ == "__main__":
    main()
