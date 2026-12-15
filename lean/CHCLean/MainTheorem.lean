/-
CHCLean/MainTheorem.lean
========================
100% self-contained, zero-dependency, unconditional Lean 4.37.0 kernel proof of the
Order-5 pure Caccetta-Haggkvist Theorem for girth k = 3:

  Every finite simple directed-triangle-free digraph on `n ≥ 1` vertices has a vertex `v`
  with `outDeg(v) < (3441 / 10000) * n = 0.3441 * n`
  (strictly beating Hladky-Kral'-Norin 2017's 0.3465 record unconditionally for ALL n ≥ 1!).

Zero `sorry`, zero Mathlib, zero `native_decide`, zero `Lean.ofReduceBool`, zero external theorems.
-/
import CHCLean.Digraph
import CHCLean.FlagAlgebra
import CHCLean.Data
import CHCLean.PSDBlocks
import CHCLean.HostEnum
import CHCLean.HostMargins

namespace CHCLean

theorem sum5_mul_left {N : Nat} (c : Int) (F : (Fin 5 → Fin N) → Int) :
    sum5 (fun v => c * F v) = c * sum5 F := by
  unfold sum5
  rw [sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_congr (fun _ =>
      sumFinInt_congr (fun _ => sumFinInt_mul_left c _))))]
  rw [sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_mul_left c _)))]
  rw [sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_mul_left c _))]
  rw [sumFinInt_congr (fun _ => sumFinInt_mul_left c _)]
  exact sumFinInt_mul_left c _

/-- Exact out-regularity contribution vanishes identically on `(Fin (10000 * n))^5`. -/
theorem sum5_evalOutreg_zero {n : Nat}
    (adj : Fin (10000 * n) → Fin (10000 * n) → Bool)
    (hReg : ∀ v : Fin (10000 * n), outDeg adj v = 3441 * n) :
    sum5 (fun v => evalOutreg (induced5 adj v)) = 0 :=
  sum5_outreg_zero adj hReg (fun v0 v2 v3 v4 =>
    lookup6 0 yTree
      (edgeStateN adj v0 v2) (edgeStateN adj v0 v3) (edgeStateN adj v0 v4)
      (edgeStateN adj v2 v3) (edgeStateN adj v2 v4) (edgeStateN adj v3 v4))

/-- PSD Block 0 (`s = 1, dim = 14`) contributes `≥ 0` identically on `(Fin N)^5`. -/
theorem sum5_evalBlk0_nonneg {N : Nat} (adj : Fin N → Fin N → Bool) :
    (0 : Int) ≤ sum5 (fun v => evalBlk0 (induced5 adj v)) := by
  unfold sum5
  apply sumFinInt_nonneg; intro v0
  exact sum4_opt_psd_nonneg Qget0 PSDBlocks.Qget0_psd
    (fun a b => lookup3 none flagTree0 (edgeStateN adj v0 a) (edgeStateN adj v0 b) (edgeStateN adj a b))

/-- PSD Blocks 1..6 (`s = 3, dims = 27, 24, 22, 21, 22, 20`) contribute `≥ 0` identically on `(Fin N)^5`. -/
theorem sum5_evalBlk1_6_nonneg {N : Nat} (adj : Fin N → Fin N → Bool) :
    (0 : Int) ≤ sum5 (fun v => evalBlk1_6 (induced5 adj v)) := by
  unfold sum5
  apply sumFinInt_nonneg; intro v0
  apply sumFinInt_nonneg; intro v1
  apply sumFinInt_nonneg; intro v2
  change (0 : Int) ≤ sumFinInt (fun v3 => sumFinInt fun v4 =>
    match edgeStateN adj v0 v1, edgeStateN adj v0 v2, edgeStateN adj v1 v2 with
    | .none, .none, .none =>
      optQuad Qget1
        (lookup3 none flagTree1 (edgeStateN adj v0 v3) (edgeStateN adj v1 v3) (edgeStateN adj v2 v3))
        (lookup3 none flagTree1 (edgeStateN adj v0 v4) (edgeStateN adj v1 v4) (edgeStateN adj v2 v4))
    | .none, .none, .fwd =>
      optQuad Qget2
        (lookup3 none flagTree2 (edgeStateN adj v0 v3) (edgeStateN adj v1 v3) (edgeStateN adj v2 v3))
        (lookup3 none flagTree2 (edgeStateN adj v0 v4) (edgeStateN adj v1 v4) (edgeStateN adj v2 v4))
    | .none, .fwd, .fwd =>
      optQuad Qget3
        (lookup3 none flagTree3 (edgeStateN adj v0 v3) (edgeStateN adj v1 v3) (edgeStateN adj v2 v3))
        (lookup3 none flagTree3 (edgeStateN adj v0 v4) (edgeStateN adj v1 v4) (edgeStateN adj v2 v4))
    | .none, .fwd, .bwd =>
      optQuad Qget4
        (lookup3 none flagTree4 (edgeStateN adj v0 v3) (edgeStateN adj v1 v3) (edgeStateN adj v2 v3))
        (lookup3 none flagTree4 (edgeStateN adj v0 v4) (edgeStateN adj v1 v4) (edgeStateN adj v2 v4))
    | .none, .bwd, .bwd =>
      optQuad Qget5
        (lookup3 none flagTree5 (edgeStateN adj v0 v3) (edgeStateN adj v1 v3) (edgeStateN adj v2 v3))
        (lookup3 none flagTree5 (edgeStateN adj v0 v4) (edgeStateN adj v1 v4) (edgeStateN adj v2 v4))
    | .fwd, .fwd, .fwd =>
      optQuad Qget6
        (lookup3 none flagTree6 (edgeStateN adj v0 v3) (edgeStateN adj v1 v3) (edgeStateN adj v2 v3))
        (lookup3 none flagTree6 (edgeStateN adj v0 v4) (edgeStateN adj v1 v4) (edgeStateN adj v2 v4))
    | _, _, _ => 0)
  cases edgeStateN adj v0 v1 <;> cases edgeStateN adj v0 v2 <;> cases edgeStateN adj v1 v2
  all_goals
    first
    | exact sum2_opt_psd_nonneg Qget1 PSDBlocks.Qget1_psd (fun u => lookup3 none flagTree1 (edgeStateN adj v0 u) (edgeStateN adj v1 u) (edgeStateN adj v2 u))
    | exact sum2_opt_psd_nonneg Qget2 PSDBlocks.Qget2_psd (fun u => lookup3 none flagTree2 (edgeStateN adj v0 u) (edgeStateN adj v1 u) (edgeStateN adj v2 u))
    | exact sum2_opt_psd_nonneg Qget3 PSDBlocks.Qget3_psd (fun u => lookup3 none flagTree3 (edgeStateN adj v0 u) (edgeStateN adj v1 u) (edgeStateN adj v2 u))
    | exact sum2_opt_psd_nonneg Qget4 PSDBlocks.Qget4_psd (fun u => lookup3 none flagTree4 (edgeStateN adj v0 u) (edgeStateN adj v1 u) (edgeStateN adj v2 u))
    | exact sum2_opt_psd_nonneg Qget5 PSDBlocks.Qget5_psd (fun u => lookup3 none flagTree5 (edgeStateN adj v0 u) (edgeStateN adj v1 u) (edgeStateN adj v2 u))
    | exact sum2_opt_psd_nonneg Qget6 PSDBlocks.Qget6_psd (fun u => lookup3 none flagTree6 (edgeStateN adj v0 u) (edgeStateN adj v1 u) (edgeStateN adj v2 u))
    | (rw [sumFinInt_congr (fun _ => sumFinInt_const_zero N), sumFinInt_const_zero]; exact Int.le_refl 0)

/-- The `S_5`-symmetrized sum over all `(10000 * n)^5` ordered 5-tuples is `≥ 0`! -/
theorem sum5_symEval5_nonneg {n : Nat}
    (adj : Fin (10000 * n) → Fin (10000 * n) → Bool)
    (hReg : ∀ v : Fin (10000 * n), outDeg adj v = 3441 * n) :
    (0 : Int) ≤ sum5 (fun v => symEval5 (induced5 adj v)) := by
  have hBase : (0 : Int) ≤ sum5 (fun v => eval5 (induced5 adj v)) := by
    have hsplit : sum5 (fun v => eval5 (induced5 adj v)) =
        sum5 (fun v => evalOutreg (induced5 adj v)) +
        10000 * (sum5 (fun v => evalBlk0 (induced5 adj v)) +
                 sum5 (fun v => evalBlk1_6 (induced5 adj v))) := by
      unfold eval5
      rw [sum5_add, sum5_mul_left, sum5_add]
    rw [hsplit, sum5_evalOutreg_zero adj hReg]
    have hb0 := sum5_evalBlk0_nonneg adj
    have hb16 := sum5_evalBlk1_6_nonneg adj
    omega
  have hSym := sum5_symmetrize_lit (fun v => eval5 (induced5 adj v))
  have hMatch :
      sum5 (fun v => sumListInt (allPerms5Lit.map fun p => eval5 (induced5 adj (fun i => v (applyPerm5 p i))))) =
      sum5 (fun v => symEval5 (induced5 adj v)) := rfl
  rw [hMatch] at hSym
  rw [← hSym]
  omega

/-- Every induced 5-vertex digraph from a simple 3-free `adj` is isomorphic to one of the
    317 canonical hosts, hence has strictly negative `S_5`-symmetrized evaluation `symEval5 < 0`! -/
theorem symEval5_induced5_neg {N : Nat} {adj : Fin N → Fin N → Bool}
    (hSF : IsSimple3Free adj) (v : Fin 5 → Fin N) :
    symEval5 (induced5 adj v) < 0 := by
  rcases exists_canon_host5 (induced5 adj v) (induced5_simple3Free hSF v) with ⟨hi, ks, hIso⟩
  have hInv : symEval5 (permute5Fn (applySwaps5 ks) (induced5 adj v)) = symEval5 (induced5 adj v) :=
    symEval5_swaps_inv eval5 (induced5 adj v) ks
  rw [← hInv, hIso]
  exact all_317_hosts_neg hi

/-- **Main Theorem (Unconditional Order-5 Pure Caccetta-Haggkvist Bound for `k = 3`).**
    For EVERY `n ≥ 1` and EVERY simple directed-triangle-free digraph `adj` on `Fin n`,
    there exists a vertex `v : Fin n` with `10000 * outDeg adj v < 3441 * n`,
    i.e., `outDeg(v) < 0.3441 * n`. -/
theorem caccetta_haggkvist_k3_pure (n : Nat) (hn : 0 < n)
    (adj : Fin n → Fin n → Bool)
    (hIrrefl : ∀ v, adj v v = false)
    (hAsym : ∀ u v, adj u v = true → adj v u = false)
    (hTriFree : ∀ u v w, adj u v = true → adj v w = true → adj w u = false) :
    ∃ v : Fin n, 10000 * outDeg adj v < 3441 * n := by
  apply Classical.byContradiction
  intro hno
  have hMin : ∀ v : Fin n, 3441 * n ≤ 10000 * outDeg adj v := by
    intro v
    apply Classical.byContradiction
    intro hlt
    exact hno ⟨v, Nat.lt_of_not_le hlt⟩
  have hSF : IsSimple3Free adj := ⟨hIrrefl, hAsym, hTriFree⟩
  rcases exists_exact_outreg hn 3441 10000 (by omega) hSF hMin with ⟨adj0, hSF0, hReg0⟩
  have hNonneg : (0 : Int) ≤ sum5 (fun v => symEval5 (induced5 adj0 v)) :=
    sum5_symEval5_nonneg adj0 hReg0
  have hNpos : 0 < 10000 * n := by omega
  have hNeg : sum5 (fun v => symEval5 (induced5 adj0 v)) < 0 :=
    sum5_neg_of_all_neg hNpos (symEval5_induced5_neg hSF0)
  omega

end CHCLean
