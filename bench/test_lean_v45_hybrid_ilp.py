"""
FacetEx v4.5 Lean 4 Kernel Verification Suite — Formats 8 & 9
=============================================================
End-to-end pure-kernel Lean 4 compilation, `#print axioms` audit, and
`leanchecker` replay for BOTH new v4.4/v4.5 certificate formats:
  - Format 8: `FacetEx-Hybrid-ModP-Cert-v1`
      8a. LP_MODP (coupled LP -> Mod-2 refutation)
      8b. LP_MODP (Mod-2 unit/pair -> LP Farkas contradiction)
      8c. LP_MODP (Mod-3 binary residue contradiction)
      8d. SOS_MODP (degree-2 SOS Positivstellensatz pinch + Mod-2 refutation)
  - Format 9: `FacetEx-ILP-Cert-v1`
      9a. OPTIMAL with exact Chvatal-Gomory cuts (Odd-Cycle MIS-7)
      9b. OPTIMAL with Branch-and-Bound + C11 F_2 parity pruning (Parity Knapsack)
      9c. OPTIMAL Mixed-Binary with continuous variable y over ANY ordered field K
      9d. INFEASIBLE with integer LP-row-to-Mod-2 lift + leaf_modp

Zero Mathlib, zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`.
Zero external Python dependencies (pure stdlib + libfacetex).
"""
from fractions import Fraction
import os
import sys

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))

import facetex as fx


def _verify_in_lean(label: str, cert: dict, thm_name: str):
    res = fx.verify_fxcert_dict_in_lean(
        cert,
        src_name=f"{thm_name}.fxcert.json",
        module_ns=f"TestV45_{thm_name}",
        thm_name=thm_name,
        run_leanchecker=True,
    )
    assert res.ok, f"[{label}] Lean verification FAILED:\n{res.message}"
    print(f"[PASS] {label}: {res.message}")


def main():
    # --- 8a: Hybrid LP_MODP (LP dual pinch + Mod-2 refutation) ---
    # 2x0 + 2x1 + 2x2 <= 3 and 2x0 + 2x1 + 2x2 >= 1? Better:
    # LP: x0 + x1 + x2 + s = 3/2 (s in [0, 1/4]) => 5/4 <= x0+x1+x2 <= 3/2 => NO, use pinch around 1:
    # x0 + x1 + x2 + s = 5/4, s in [0, 1/2] => 3/4 <= x0+x1+x2 <= 5/4 => integer pinch x0+x1+x2 = 1!
    # Mod-2: x0+x1 = 0, x2 = 0 => x0+x1+x2 = 0 != 1 (mod 2) -> F_2 refutation!
    r8a = fx.certify_hybrid_lp_modp_infeasibility(
        n=4,
        lp_rows=[0, 0, 0, 0], lp_cols=[0, 1, 2, 3], lp_vals=[1, 1, 1, 1],
        lp_b=[Fraction(5, 4)],
        lb=[0, 0, 0, 0], ub=[1, 1, 1, Fraction(1, 2)],
        modp_rows=[0, 0, 1], modp_cols=[0, 1, 2], modp_vals=[1, 1, 1], modp_b=[0, 0],
        p=2, binary_vars=[0, 1, 2],
        candidate_int_forms=[[1, 1, 1, 0]],
        model_name="lean_hybrid_8a_pinch_mod2",
    )
    assert r8a.certified_exact, r8a
    _verify_in_lean("8a Hybrid LP|><|Mod-2 (dual pinch -> F_2 refute)", r8a.certificate, "hybrid_8a")

    # --- 8b: Hybrid LP_MODP (Mod-2 unit + pair locks -> LP Farkas) ---
    # LP: x0 + x1 + x2 + x3 + x4 + s = 2 (0 <= s <= 2)
    # Mod-2: x0+x1==1, x2+x3==1, x4==1 -> exercises BOTH mod2_pair_to_lp AND modp_unit_to_lp -> LP Farkas!
    r8b = fx.certify_hybrid_lp_modp_infeasibility(
        n=6,
        lp_rows=[0, 0, 0, 0, 0, 0], lp_cols=[0, 1, 2, 3, 4, 5], lp_vals=[1, 1, 1, 1, 1, 1],
        lp_b=[2],
        lb=[0, 0, 0, 0, 0, 0], ub=[1, 1, 1, 1, 1, 2],
        modp_rows=[0, 0, 1, 1, 2], modp_cols=[0, 1, 2, 3, 4], modp_vals=[1, 1, 1, 1, 1], modp_b=[1, 1, 1],
        p=2, binary_vars=[0, 1, 2, 3, 4],
        model_name="lean_hybrid_8b_mod2_to_farkas",
    )
    assert r8b.certified_exact, r8b
    _verify_in_lean("8b Hybrid LP|><|Mod-2 (Mod-2 unit+pair -> LP Farkas)", r8b.certificate, "hybrid_8b")

    # --- 8c: Hybrid LP_MODP (Mod-3 binary residue contradiction) ---
    r8c = fx.certify_hybrid_lp_modp_infeasibility(
        n=3,
        lp_rows=[0, 0, 0], lp_cols=[0, 1, 2], lp_vals=[1, 1, 1],
        lp_b=[2],
        lb=[0, 0, 0], ub=[1, 1, 1],
        modp_rows=[0, 0], modp_cols=[1, 2], modp_vals=[1, 1], modp_b=[0],
        p=3, binary_vars=[0, 1, 2],
        model_name="lean_hybrid_8c_mod3_residue",
    )
    assert r8c.certified_exact, r8c
    _verify_in_lean("8c Hybrid LP|><|Mod-3 (binary residue contradiction)", r8c.certificate, "hybrid_8c")

    # --- 8d: Hybrid SOS_MODP (genuine nonzero PSD Gram Q + Mod-2 refutation) ---
    # g(x) = x0 * x1 - 1 >= 0 on {0, 1}^2 forces x0 + x1 = 2 via nonzero PSD Gram Q,
    # contradicting x0 + x1 == 1 (mod 2)!
    g_quad = {(1, 1): Fraction(1), (0, 0): Fraction(-1)}
    r8d = fx.certify_hybrid_sos_modp_infeasibility(
        var_names=["x0", "x1"],
        poly_eqs=[],
        poly_ineqs=[g_quad],
        modp_rows=[0, 0], modp_cols=[0, 1], modp_vals=[1, 1], modp_b=[1],
        p=2, degree=2, binary_vars=[0, 1],
        candidate_int_forms=[[1, 1]],
        model_name="lean_hybrid_8d_sos2_mod2",
    )
    assert r8d.certified_exact, r8d
    _verify_in_lean("8d Hybrid SOS_2|><|Mod-2 (quadratic SOS pinch -> F_2 refute)", r8d.certificate, "hybrid_8d")

    # --- 9a: Binary ILP OPTIMAL with exact CG cuts (Odd-Cycle MIS-7) ---
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (4, 5), (5, 6), (6, 4)]
    r9a = fx.solve_ilp_binary(
        c=[-1] * 7,
        A_ub=[[1 if j in (u, v) else 0 for j in range(7)] for (u, v) in edges],
        b_ub=[1] * len(edges),
        model_name="lean_ilp_9a_odd_cycle_cg",
    )
    assert r9a.certified_exact and r9a.status == "OPTIMAL" and r9a.cuts_added >= 1
    _verify_in_lean("9a Binary ILP OPTIMAL (root CG cuts, 0 branches)", r9a.certificate, "ilp_9a_cg")

    # --- 9b: Binary ILP OPTIMAL with B&B + Farkas + C11 Mod-3 parity/residue prunes ---
    # Exercises branch + leaf_bound + leaf_farkas + leaf_modp/leaf_modp_residue in ONE tree!
    r9b = fx.solve_ilp_binary(
        c=[-5, -8, -4, -9, -6, -7],
        A_ub=[[1, 1, 1, 1, 1, 1]],
        b_ub=[4],
        modp_rows=[0, 0, 0, 1, 1, 1, 2, 2, 2, 2],
        modp_cols=[0, 1, 2, 0, 1, 3, 2, 3, 4, 5],
        modp_vals=[1, 1, 1, 1, 2, 1, 1, 1, 1, 1],
        modp_b=[2, 1, 0],
        modulus=3,
        model_name="lean_ilp_9b_mod3_bb",
    )
    assert r9b.certified_exact and r9b.status == "OPTIMAL" and r9b.modp_prunes >= 1
    _verify_in_lean("9b Binary ILP OPTIMAL (B&B + Farkas + C11 F_3 parity prunes)", r9b.certificate, "ilp_9b_parity")

    # --- 9c: Mixed-Binary ILP OPTIMAL (binary + continuous y in K) ---
    r9c = fx.solve_ilp_binary(
        c=[3, 5, 4, Fraction(-3, 2)],
        A_ub=[[-2, -3, -2, 1], [1, 1, 1, 0]],
        b_ub=[0, 2],
        bounds=[(0, 1), (0, 1), (0, 1), (3, 10)],
        binary_vars=[0, 1, 2],
        model_name="lean_ilp_9c_mixed_binary",
    )
    assert r9c.certified_exact and r9c.status == "OPTIMAL" and r9c.objective == Fraction(1, 2)
    _verify_in_lean("9c Mixed-Binary ILP OPTIMAL (binary + continuous y over K)", r9c.certificate, "ilp_9c_mixed")

    # --- 9d: Binary ILP INFEASIBLE (LP-row integer lift + F_2 refutation) ---
    r9d = fx.solve_ilp_binary(
        c=[1, 2, 3, 4],
        A_eq=[[1, 1, 1, 1]],
        b_eq=[2],
        modp_rows=[0, 0, 1, 1],
        modp_cols=[0, 1, 2, 3],
        modp_vals=[1, 1, 1, 1],
        modp_b=[1, 0],
        modulus=2,
        model_name="lean_ilp_9d_infeasible",
    )
    assert r9d.certified_exact and r9d.status == "INFEASIBLE"
    _verify_in_lean("9d Binary ILP INFEASIBLE (LP-to-Mod-2 lift + F_2 refute)", r9d.certificate, "ilp_9d_infeas")

    print("\nALL 8/8 LEAN 4 KERNEL + LEANCHEKER TESTS FOR FORMATS 8 & 9 PASSED!")


if __name__ == "__main__":
    main()
