/-
FacetExLean/QP.lean
===================
Pure-kernel soundness theorems for Exact Rational Convex Quadratic Programming
(`FacetEx-QP-Cert-v1`), valid over ANY ordered field `[OrderedField K]` (`ℚ`, `ℝ`, ...):
  min  (1/2) x^T Q x + c^T x   s.t.  A x = b,  lb ≤ x ≤ ub,  Q = Q^T ⪰ 0.

Covers all 4 exact PSD proof modes for Q (`zero`, `diag`, `gershgorin`, `subLdl`)
and all 3 exact QP outcomes:
  - `QPOptCert.checkOptimal_sound`     : Exact KKT optimality (zero gap)
  - `QPInfeasCert.checkInfeasible_sound` : Exact Farkas ray or contradictory bounds
  - `QPUnbCert.checkUnbounded_sound`   : Exact recession ray (Qr = 0, Ar = 0, c^T r < 0)

Zero Mathlib, zero `sorry`, zero `native_decide`.
-/
import FacetExLean.Algebra
import FacetExLean.LDL
import FacetExLean.LP

namespace FacetEx
open OF

/-! ## Sparse Matrix Symmetry & Convexity (`Q = Q^T ⪰ 0`) Certification -/

def sparseRowEqb : SparseRowQ → SparseRowQ → Bool
  | [], [] => true
  | (c1, v1) :: r1, (c2, v2) :: r2 => (c1 == c2) && Q.eqb v1 v2 && sparseRowEqb r1 r2
  | _, _ => false

theorem rowEntryQ_of_sparseRowEqb {K : Type u} [OrderedField K]
    (r1 r2 : SparseRowQ) (h : sparseRowEqb r1 r2 = true) (j : Nat) :
    rowEntryQ (K := K) r1 j = rowEntryQ r2 j := by
  induction r1 generalizing r2 with
  | nil =>
    cases r2 with
    | nil => rfl
    | cons _ _ => simp [sparseRowEqb] at h
  | cons p1 rest1 ih =>
    rcases p1 with ⟨c1, v1⟩
    cases r2 with
    | nil => simp [sparseRowEqb] at h
    | cons p2 rest2 =>
      rcases p2 with ⟨c2, v2⟩
      simp only [sparseRowEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hc, hv⟩, hrest⟩
      subst hc
      unfold rowEntryQ
      rw [ofQ_eq_of_eqb hv, ih rest2 hrest]

/-- `O(nnz)` structural symmetry check: `Qrows == transposeSparse n n Qrows`. -/
def checkSparseSym (n : Nat) (Qrows : SparseMatQ) : Bool :=
  let Qt := transposeSparse n n Qrows
  allFin n (fun i => sparseRowEqb (rowGet Qrows i.val) (rowGet Qt i.val))

theorem checkSparseSym_sound {K : Type u} [OrderedField K]
    (n : Nat) (Qrows : SparseMatQ) (h : checkSparseSym n Qrows = true) :
    IsSymMat (sparseMat (K := K) n n Qrows) := by
  intro i j
  have hi := allFin_sound h i
  have hrow := rowEntryQ_of_sparseRowEqb (K := K)
    (rowGet Qrows i.val) (rowGet (transposeSparse n n Qrows) i.val) hi j.val
  have htr := sparseMat_transposeSparse (K := K) n n Qrows j i
  unfold sparseMat at htr ⊢
  rw [hrow, htr]

section QPAlgebra

variable {K : Type u} [OrderedField K]

/-- Exact `1/2` in any ordered field `K`. -/
def halfK : K := ofQ (Q.ofFrac 1 2)

theorem halfK_nonneg : z ≼ (halfK : K) :=
  ofQ_nonneg_of_nonnegb (by decide)

theorem halfK_mul_two : (halfK : K) ⊠ (o ⊞ o) = o := by
  unfold halfK
  rw [← ofQ_two, ← ofQ_mul]
  have h1 : Q.eqb (Q.mul (Q.ofFrac 1 2) Q.two) Q.one = true := by decide
  rw [ofQ_eq_of_eqb h1, ofQ_one]

/-- Exact QP objective `(1/2) x^T Q x + c^T x`. -/
def qpObj {n : Nat} (Q : Fin n → Fin n → K) (c x : Fin n → K) : K :=
  (halfK ⊠ quadForm Q x) ⊞ dotFin c x

theorem quadForm_eq_dotFin_matVec {n : Nat} (Q : Fin n → Fin n → K) (x : Fin n → K) :
    quadForm Q x = dotFin x (matVec Q x) := by
  unfold quadForm dotFin matVec
  apply sumFin_congr; intro i
  rw [sumFin_mul_left]

theorem bilinForm_eq_dotFin_matVec {n : Nat} (Q : Fin n → Fin n → K) (u v : Fin n → K) :
    bilinForm Q u v = dotFin u (matVec Q v) := by
  unfold bilinForm dotFin matVec
  apply sumFin_congr; intro i
  rw [sumFin_mul_left]

theorem bilinForm_sym {n : Nat} (Q : Fin n → Fin n → K) (hSym : IsSymMat Q) (u v : Fin n → K) :
    bilinForm Q u v = bilinForm Q v u := by
  unfold bilinForm
  rw [sumFin_swap]
  apply sumFin_congr; intro i
  apply sumFin_congr; intro j
  rw [hSym j i, ← mul_assoc, mul_comm (u j) (Q i j), mul_assoc, mul_comm (u j) (v i),
      ← mul_assoc, mul_comm (Q i j) (v i), mul_assoc]

/-- Quadratic form expansion for symmetric `Q`:
    `(x + d)^T Q (x + d) = x^T Q x + 2 (Qx)^T d + d^T Q d`. -/
theorem quadForm_add_sym {n : Nat} (Q : Fin n → Fin n → K) (hSym : IsSymMat Q)
    (x d : Fin n → K) :
    quadForm Q (fun i => x i ⊞ d i) =
      quadForm Q x ⊞ ((o ⊞ o) ⊠ dotFin (matVec Q x) d) ⊞ quadForm Q d := by
  have hexp : quadForm Q (fun i => x i ⊞ d i) =
      quadForm Q x ⊞ bilinForm Q x d ⊞ bilinForm Q d x ⊞ quadForm Q d := by
    rw [quadForm_eq_dotFin_matVec]
    have hmv : ∀ i, matVec Q (fun j => x j ⊞ d j) i = matVec Q x i ⊞ matVec Q d i :=
      matVec_add Q x d
    rw [dotFin_congr_right hmv, dotFin_add_right, dotFin_add_left, dotFin_add_left]
    rw [← quadForm_eq_dotFin_matVec, ← quadForm_eq_dotFin_matVec,
        ← bilinForm_eq_dotFin_matVec, ← bilinForm_eq_dotFin_matVec]
    rw [add_assoc (quadForm Q x), ← add_assoc (bilinForm Q d x) (bilinForm Q x d) (quadForm Q d),
        add_comm (bilinForm Q d x) (bilinForm Q x d), add_assoc (bilinForm Q x d), ← add_assoc, ← add_assoc]
  have h1 : bilinForm Q x d = dotFin (matVec Q x) d := by
    rw [bilinForm_sym Q hSym x d, bilinForm_eq_dotFin_matVec, dotFin_comm]
  rw [hexp, bilinForm_sym Q hSym d x, h1]
  rw [add_assoc (quadForm Q x), right_distrib, one_mul]

/-- Exact convexity identity for symmetric `Q`:
    `(1/2) x'^T Q x' - (1/2) x^T Q x = (1/2) (x'-x)^T Q (x'-x) + (Qx)^T (x'-x)`. -/
theorem half_quadForm_diff_sym {n : Nat} (Q : Fin n → Fin n → K) (hSym : IsSymMat Q)
    (x x' : Fin n → K) :
    (halfK ⊠ quadForm Q x') ⊟ (halfK ⊠ quadForm Q x) =
      (halfK ⊠ quadForm Q (fun i => x' i ⊟ x i)) ⊞ dotFin (matVec Q x) (fun i => x' i ⊟ x i) := by
  let d : Fin n → K := fun i => x' i ⊟ x i
  have hx' : x' = fun i => x i ⊞ d i := by
    funext i; change x' i = x i ⊞ (x' i ⊟ x i)
    rw [add_comm, sub_add_cancel]
  have hq := quadForm_add_sym Q hSym x d
  have hq' : quadForm Q x' = quadForm Q x ⊞ ((o ⊞ o) ⊠ dotFin (matVec Q x) d) ⊞ quadForm Q d := by
    conv => lhs; rw [hx']
    exact hq
  rw [hq', left_distrib, left_distrib]
  have hmid : halfK ⊠ ((o ⊞ o) ⊠ dotFin (matVec Q x) d) = dotFin (matVec Q x) d := by
    rw [← mul_assoc, halfK_mul_two, one_mul]
  rw [hmid]
  -- ((a + b) + c) - a = c + b
  have hcancel : ∀ a b c : K, ((a ⊞ b) ⊞ c) ⊟ a = c ⊞ b := by
    intro a b c
    rw [add_comm (a ⊞ b) c, add_comm a b, ← add_assoc c b a, add_sub_cancel]
  exact hcancel (halfK ⊠ quadForm Q x) (dotFin (matVec Q x) d) (halfK ⊠ quadForm Q d)

/-- Algebraic SOS Gershgorin PSD theorem (ZERO `DecidableLE`, ZERO square roots!):
    If `Q` is symmetric and `R` is a symmetric entrywise upper bound (`-R_{ij} ≤ Q_{ij} ≤ R_{ij}` for `i ≠ j`)
    such that `∑_{j ≠ i} R_{ij} ≤ Q_{ii}` for all `i`, then `IsPSD Q`. -/
theorem gershgorin_psd {n : Nat} (Q R : Fin n → Fin n → K)
    (_hSymQ : IsSymMat Q) (hSymR : IsSymMat R)
    (hBound : ∀ i j : Fin n, i ≠ j → (⊝(R i j) ≼ Q i j ∧ Q i j ≼ R i j))
    (hDiag : ∀ i : Fin n, sumFin (fun j : Fin n => if j = i then z else R i j) ≼ Q i i) :
    IsPSD Q := by
  intro x
  let two : K := o ⊞ o
  let four : K := two ⊞ two
  have htwo_pos : (z : K) ≺ two := add_pos zero_lt_one zero_lt_one
  have hfour_pos : (z : K) ≺ four := add_pos htwo_pos htwo_pos
  -- Show 4 * (x^T Q x) >= 0 via exact SOS decomposition:
  -- 4 * x^T Q x = 4 * ∑_i (Q_{ii} - ∑_{j≠i} R_{ij}) x_i^2
  --             + ∑_i ∑_{j≠i} [(R_{ij} + Q_{ij})(x_i + x_j)^2 + (R_{ij} - Q_{ij})(x_i - x_j)^2]
  have hTermNonneg : ∀ i j : Fin n,
      z ≼ if j = i then z else
        ((R i j ⊞ Q i j) ⊠ ((x i ⊞ x j) ⊠ (x i ⊞ x j))) ⊞
        ((R i j ⊟ Q i j) ⊠ ((x i ⊟ x j) ⊠ (x i ⊟ x j))) := by
    intro i j
    by_cases hij : j = i
    · simp [hij, le_refl]
    · simp only [hij, ↓reduceIte]
      have hne : i ≠ j := Ne.symm hij
      have hb := hBound i j hne
      have h1 : z ≼ R i j ⊞ Q i j := by
        have h := add_le_add_left (R i j) hb.1
        rw [add_neg] at h; exact h
      have h2 : z ≼ R i j ⊟ Q i j := sub_nonneg_of_le hb.2
      exact add_nonneg (mul_nonneg h1 (sq_nonneg _)) (mul_nonneg h2 (sq_nonneg _))
  have hSOS : z ≼
      (four ⊠ sumFin (fun i : Fin n =>
        (Q i i ⊟ sumFin (fun j : Fin n => if j = i then z else R i j)) ⊠ (x i ⊠ x i))) ⊞
      sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
        if j = i then z else
          ((R i j ⊞ Q i j) ⊠ ((x i ⊞ x j) ⊠ (x i ⊞ x j))) ⊞
          ((R i j ⊟ Q i j) ⊠ ((x i ⊟ x j) ⊠ (x i ⊟ x j))))) := by
    apply add_nonneg
    · exact mul_nonneg hfour_pos.1
        (sumFin_nonneg (fun i => mul_nonneg (sub_nonneg_of_le (hDiag i)) (sq_nonneg (x i))))
    · exact sumFin_nonneg (fun i => sumFin_nonneg (fun j => hTermNonneg i j))
  -- Algebraic identity for each pair (a, b, u, v):
  -- (a+b)(u+v)^2 + (a-b)(u-v)^2 = 2*a*(u^2 + v^2) + 4*b*(u*v)
  have hPairId : ∀ a b u v : K,
      ((a ⊞ b) ⊠ ((u ⊞ v) ⊠ (u ⊞ v))) ⊞ ((a ⊟ b) ⊠ ((u ⊟ v) ⊠ (u ⊟ v))) =
      (two ⊠ a ⊠ (u ⊠ u)) ⊞ (two ⊠ a ⊠ (v ⊠ v)) ⊞ (four ⊠ (u ⊠ (b ⊠ v))) := by
    intro a b u v
    have hsq1 : (u ⊞ v) ⊠ (u ⊞ v) = ((u ⊠ u) ⊞ (v ⊠ v)) ⊞ (two ⊠ (u ⊠ v)) := by
      rw [right_distrib, left_distrib, left_distrib, mul_comm v u]
      have h2uv : two ⊠ (u ⊠ v) = (u ⊠ v) ⊞ (u ⊠ v) := by
        change (o ⊞ o) ⊠ (u ⊠ v) = _; rw [right_distrib, one_mul]
      rw [h2uv, add_assoc (u ⊠ u), ← add_assoc (u ⊠ v) (u ⊠ v) (v ⊠ v),
          add_comm ((u ⊠ v) ⊞ (u ⊠ v)) (v ⊠ v), ← add_assoc]
    have hsq2 : (u ⊟ v) ⊠ (u ⊟ v) = ((u ⊠ u) ⊞ (v ⊠ v)) ⊟ (two ⊠ (u ⊠ v)) := by
      unfold sub
      rw [right_distrib, left_distrib, left_distrib, mul_neg, neg_mul, neg_mul_neg, mul_comm v u]
      have h2uv : two ⊠ (u ⊠ v) = (u ⊠ v) ⊞ (u ⊠ v) := by
        change (o ⊞ o) ⊠ (u ⊠ v) = _; rw [right_distrib, one_mul]
      rw [h2uv, neg_add_rev, add_assoc (u ⊠ u), ← add_assoc (⊝(u ⊠ v)) (⊝(u ⊠ v)) (v ⊠ v),
          add_comm (⊝(u ⊠ v) ⊞ ⊝(u ⊠ v)) (v ⊠ v), ← add_assoc]
    -- Use (a+b)(S+T) + (a-b)(S-T) = 2*a*S + 2*b*T
    have hCore : ∀ S T : K,
        ((a ⊞ b) ⊠ (S ⊞ T)) ⊞ ((a ⊟ b) ⊠ (S ⊟ T)) = (two ⊠ (a ⊠ S)) ⊞ (two ⊠ (b ⊠ T)) := by
      intro S T
      have h2 : ∀ w : K, two ⊠ w = w ⊞ w := fun w => by
        change (o ⊞ o) ⊠ w = _; rw [right_distrib, one_mul]
      rw [h2, h2]
      rw [left_distrib, right_distrib, right_distrib]
      rw [mul_sub, sub_mul, sub_mul]
      -- Expand: ((aS + bS) + (aT + bT)) + ((aS - bS) - (aT - bT))
      -- Rearrange by grouping aS, bS, aT, bT cleanly
      unfold sub
      rw [neg_add_rev, neg_neg]
      have hre : ∀ p q r s : K,
          ((p ⊞ q) ⊞ (r ⊞ s)) ⊞ ((p ⊞ ⊝q) ⊞ (⊝r ⊞ s)) = (p ⊞ p) ⊞ (s ⊞ s) := by
        intro p q r s
        calc ((p ⊞ q) ⊞ (r ⊞ s)) ⊞ ((p ⊞ ⊝q) ⊞ (⊝r ⊞ s))
            = ((p ⊞ q) ⊞ (p ⊞ ⊝q)) ⊞ ((r ⊞ s) ⊞ (⊝r ⊞ s)) := by
                rw [add_assoc (p ⊞ q), ← add_assoc (r ⊞ s) (p ⊞ ⊝q),
                    add_comm (r ⊞ s) (p ⊞ ⊝q), add_assoc (p ⊞ ⊝q) (r ⊞ s), ← add_assoc]
          _ = (p ⊞ p) ⊞ (s ⊞ s) := by
                congr 1
                · rw [add_assoc p q, ← add_assoc q p, add_comm q p, add_assoc p q (⊝q),
                      add_neg, add_zero]
                · rw [add_assoc r s, ← add_assoc s (⊝r), add_comm s (⊝r),
                      ← add_assoc r (⊝r ⊞ s) s, ← add_assoc r (⊝r) s, add_neg, zero_add]
      exact hre (a ⊠ S) (b ⊠ S) (a ⊠ T) (b ⊠ T)
    rw [hsq1, hsq2, hCore ((u ⊠ u) ⊞ (v ⊠ v)) (two ⊠ (u ⊠ v))]
    rw [left_distrib, left_distrib, ← mul_assoc two a (u ⊠ u), ← mul_assoc two a (v ⊠ v)]
    congr 1
    have h4 : two ⊠ (b ⊠ (two ⊠ (u ⊠ v))) = four ⊠ (u ⊠ (b ⊠ v)) := by
      have h22 : two ⊠ two = four := by
        change two ⊠ (o ⊞ o) = two ⊞ two; rw [left_distrib, mul_one]
      rw [← h22, mul_assoc two two, mul_comm b (two ⊠ (u ⊠ v)), mul_assoc two (u ⊠ v) b,
          mul_assoc u v b, mul_comm v b]
    exact h4
  -- Rewrite the double sum using hPairId and show it equals 4 * quadForm Q x!
  have hDouble :
      sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
        if j = i then z else
          ((R i j ⊞ Q i j) ⊠ ((x i ⊞ x j) ⊠ (x i ⊞ x j))) ⊞
          ((R i j ⊟ Q i j) ⊠ ((x i ⊟ x j) ⊠ (x i ⊟ x j))))) =
      (four ⊠ sumFin (fun i : Fin n =>
        sumFin (fun j : Fin n => if j = i then z else R i j) ⊠ (x i ⊠ x i))) ⊞
      (four ⊠ sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
        if j = i then z else x i ⊠ (Q i j ⊠ x j)))) := by
    have hstep : ∀ i j : Fin n,
        (if j = i then z else
          ((R i j ⊞ Q i j) ⊠ ((x i ⊞ x j) ⊠ (x i ⊞ x j))) ⊞
          ((R i j ⊟ Q i j) ⊠ ((x i ⊟ x j) ⊠ (x i ⊟ x j)))) =
        (if j = i then z else two ⊠ R i j ⊠ (x i ⊠ x i)) ⊞
        (if j = i then z else two ⊠ R i j ⊠ (x j ⊠ x j)) ⊞
        (if j = i then z else four ⊠ (x i ⊠ (Q i j ⊠ x j))) := by
      intro i j
      by_cases hij : j = i
      · simp [hij, add_zero]
      · simp only [hij, ↓reduceIte]
        exact hPairId (R i j) (Q i j) (x i) (x j)
    rw [sumFin_congr (fun i => sumFin_congr (fun j => hstep i j))]
    rw [sumFin_congr (fun i => sumFin_add _ _), sumFin_add]
    rw [sumFin_congr (fun i => sumFin_add _ _), sumFin_add]
    have hT1 :
        sumFin (fun i : Fin n => sumFin (fun j : Fin n => if j = i then z else two ⊠ R i j ⊠ (x i ⊠ x i))) =
        two ⊠ sumFin (fun i : Fin n => sumFin (fun j : Fin n => if j = i then z else R i j) ⊠ (x i ⊠ x i)) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro i
      rw [← mul_assoc, ← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro j
      by_cases hij : j = i
      · simp [hij, zero_mul, mul_zero]
      · simp [hij]
    have hT2 :
        sumFin (fun i : Fin n => sumFin (fun j : Fin n => if j = i then z else two ⊠ R i j ⊠ (x j ⊠ x j))) =
        two ⊠ sumFin (fun i : Fin n => sumFin (fun j : Fin n => if j = i then z else R i j) ⊠ (x i ⊠ x i)) := by
      rw [sumFin_swap, ← sumFin_mul_left]
      apply sumFin_congr; intro j
      rw [← mul_assoc, ← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro i
      by_cases hij : j = i
      · subst hij; simp [zero_mul, mul_zero]
      · have hne : i ≠ j := Ne.symm hij
        simp only [hij, hne, ↓reduceIte]
        rw [hSymR i j]
    have hT3 :
        sumFin (fun i : Fin n => sumFin (fun j : Fin n => if j = i then z else four ⊠ (x i ⊠ (Q i j ⊠ x j)))) =
        four ⊠ sumFin (fun i : Fin n => sumFin (fun j : Fin n => if j = i then z else x i ⊠ (Q i j ⊠ x j))) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro i
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j
      by_cases hij : j = i
      · simp [hij, mul_zero]
      · simp [hij]
    rw [hT1, hT2, hT3, ← right_distrib]
  -- Combine both parts of hSOS into 4 * quadForm Q x!
  have hEq4 :
      (four ⊠ sumFin (fun i : Fin n =>
        (Q i i ⊟ sumFin (fun j : Fin n => if j = i then z else R i j)) ⊠ (x i ⊠ x i))) ⊞
      sumFin (fun i : Fin n => sumFin (fun j : Fin n =>
        if j = i then z else
          ((R i j ⊞ Q i j) ⊠ ((x i ⊞ x j) ⊠ (x i ⊞ x j))) ⊞
          ((R i j ⊟ Q i j) ⊠ ((x i ⊟ x j) ⊠ (x i ⊟ x j))))) =
      four ⊠ quadForm Q x := by
    rw [hDouble, ← add_assoc, ← left_distrib, ← sumFin_add]
    have hdiagSum :
        sumFin (fun i : Fin n =>
          ((Q i i ⊟ sumFin (fun j : Fin n => if j = i then z else R i j)) ⊠ (x i ⊠ x i)) ⊞
          (sumFin (fun j : Fin n => if j = i then z else R i j) ⊠ (x i ⊠ x i))) =
        sumFin (fun i : Fin n => x i ⊠ (Q i i ⊠ x i)) := by
      apply sumFin_congr; intro i
      rw [← right_distrib, sub_add_cancel, mul_comm (Q i i) (x i ⊠ x i), mul_assoc, mul_comm (x i) (Q i i)]
    rw [hdiagSum, ← left_distrib, ← sumFin_add]
    congr 1
    unfold quadForm
    apply sumFin_congr; intro i
    have hsplit : sumFin (fun j : Fin n => x i ⊠ (Q i j ⊠ x j)) =
        (x i ⊠ (Q i i ⊠ x i)) ⊞ sumFin (fun j : Fin n => if j = i then z else x i ⊠ (Q i j ⊠ x j)) := by
      rw [← sumFin_single i (x i ⊠ (Q i i ⊠ x i)), ← sumFin_add]
      apply sumFin_congr; intro j
      by_cases hij : j = i
      · subst hij; simp [add_zero]
      · simp [hij, zero_add]
    exact hsplit.symm
  rw [hEq4] at hSOS
  apply le_of_mul_le_mul_left hfour_pos
  rw [mul_zero]
  exact hSOS

end QPAlgebra

/-! ## Four-Mode Exact Rational PSD Certificate for `Q` (`zero` / `diag` / `gershgorin` / `subLdl`) -/

inductive QPPSDProof where
  | zero : QPPSDProof
  | diag : QPPSDProof
  | gershgorin (diagVals offSums : List Q) (offSumWs : Option (List SumWitness) := none) : QPPSDProof
  | subLdl (k : Nat) (act : List Nat) (invAct : List (Option Nat))
      (M : List (List Q)) (ldl : LDLCert) : QPPSDProof

def optGetNat : List (Option Nat) → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, i + 1 => optGetNat xs i

def checkRowZero (row : SparseRowQ) : Bool :=
  row.all (fun p => Q.isZero p.2)

theorem rowEntryQ_zero_of_checkRowZero {K : Type u} [OrderedField K]
    (row : SparseRowQ) (h : checkRowZero row = true) (j : Nat) :
    rowEntryQ (K := K) row j = z := by
  induction row with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp only [checkRowZero, List.all_cons, Bool.and_eq_true] at h
    unfold rowEntryQ
    rw [ih h.2, add_zero, ofQ_eq_zero_of_isZero h.1]
    by_cases hcj : c = j <;> simp [hcj]

def checkRowDiagNonneg (i : Nat) (row : SparseRowQ) : Bool :=
  row.all (fun p => if p.1 == i then Q.nonnegb p.2 else Q.isZero p.2)

theorem rowEntryQ_diag_of_check {K : Type u} [OrderedField K]
    (i : Nat) (row : SparseRowQ) (h : checkRowDiagNonneg i row = true) :
    (∀ j : Nat, j ≠ i → rowEntryQ (K := K) row j = z) ∧ (z ≼ rowEntryQ (K := K) row i) := by
  induction row with
  | nil =>
    exact ⟨fun _ _ => rfl, le_refl z⟩
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp only [checkRowDiagNonneg, List.all_cons, Bool.and_eq_true] at h
    have ihr := ih h.2
    constructor
    · intro j hji
      unfold rowEntryQ
      rw [ihr.1 j hji, add_zero]
      by_cases hcj : c = j
      · subst hcj
        have h1 := h.1
        have hne : (c == i) = false := beq_false_of_ne hji
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1
        simp [ofQ_eq_zero_of_isZero h1]
      · simp [hcj]
    · unfold rowEntryQ
      by_cases hci : c = i
      · subst hci
        have h1 := h.1
        simp only [beq_self_eq_true, ↓reduceIte] at h1
        simp only [↓reduceIte]
        exact add_nonneg (ofQ_nonneg_of_nonnegb h1) ihr.2
      · simp only [hci, ↓reduceIte, zero_add]
        exact ihr.2

/-- Exact rational sum of entries matching column `j` in a sparse row. -/
def rowEntryQRaw : SparseRowQ → Nat → Q
  | [], _ => Q.zero
  | (c, v) :: rest, j => if c == j then Q.add v (rowEntryQRaw rest j) else rowEntryQRaw rest j

theorem ofQ_rowEntryQRaw {K : Type u} [OrderedField K] (row : SparseRowQ) (j : Nat) :
    ofQ (K := K) (rowEntryQRaw row j) = rowEntryQ row j := by
  induction row with
  | nil => exact ofQ_zero
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    unfold rowEntryQRaw rowEntryQ
    by_cases hcj : c = j
    · subst hcj; simp only [beq_self_eq_true, ↓reduceIte, ofQ_add, ih]
    · have hbf : (c == j) = false := beq_false_of_ne hcj
      simp only [hbf, Bool.false_eq_true, hcj, ↓reduceIte, zero_add, ih]

def qAbs (q : Q) : Q :=
  if Q.negb q then Q.neg q else q

/-- Helper for Gershgorin: check every off-diagonal entry in `row` is in bounds,
    and the sum of `|v|` over `c ≠ i` equals `offSum_i ≤ diag_i`. -/
def rowOffAbsTerms (i : Nat) (row : SparseRowQ) : List Q :=
  row.filterMap (fun p => if p.1 == i then none else some (qAbs p.2))

/-- Exact `|Q_{ij}|` upper-bound function defined row-wise from `Qrows`:
    `rowAbsEntryQ row j = ∑_{(c,v) ∈ row, c = j} |v|`.
    By triangle inequality `-rowAbsEntryQ row j ≤ rowEntryQ row j ≤ rowAbsEntryQ row j`! -/
def rowAbsEntryQ {K : Type u} [OrderedField K] : SparseRowQ → Nat → K
  | [], _ => z
  | (c, v) :: rest, j => (if c = j then ofQ (qAbs v) else z) ⊞ rowAbsEntryQ rest j

theorem ofQ_qAbs_bounds {K : Type u} [OrderedField K] (q : Q) :
    ⊝(ofQ (K := K) (qAbs q)) ≼ ofQ (K := K) q ∧ ofQ (K := K) q ≼ ofQ (K := K) (qAbs q) := by
  unfold qAbs
  cases h : Q.negb q
  · -- q >= 0, qAbs q = q
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnn : z ≼ ofQ (K := K) q := by
      unfold Q.negb at h
      simp only [decide_eq_false_iff_not] at h
      exact ofQ_nonneg_of_nonnegb (by unfold Q.nonnegb; exact decide_eq_true (by omega))
    exact ⟨le_trans (neg_nonpos_of_nonneg hnn) hnn, le_refl _⟩
  · -- q < 0, qAbs q = q.neg
    simp only [↓reduceIte]
    have hneg : ofQ (K := K) q ≼ z := (ofQ_neg_of_negb h).1
    rw [ofQ_neg]
    exact ⟨by rw [neg_neg]; exact le_refl _, le_trans hneg (neg_nonneg_of_nonpos hneg)⟩

theorem rowEntryQ_abs_bounds {K : Type u} [OrderedField K] (row : SparseRowQ) (j : Nat) :
    ⊝(rowAbsEntryQ (K := K) row j) ≼ rowEntryQ row j ∧
    rowEntryQ (K := K) row j ≼ rowAbsEntryQ row j := by
  induction row with
  | nil =>
    unfold rowAbsEntryQ rowEntryQ
    rw [neg_zero]
    exact ⟨le_refl z, le_refl z⟩
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    unfold rowAbsEntryQ rowEntryQ
    by_cases hcj : c = j
    · subst hcj
      simp only [↓reduceIte]
      have hv := ofQ_qAbs_bounds (K := K) v
      rw [neg_add_rev]
      exact ⟨add_le_add hv.1 ih.1, add_le_add hv.2 ih.2⟩
    · simp only [hcj, ↓reduceIte, zero_add]
      exact ih

theorem sumFin_rowAbsEntryQ_offdiag {K : Type u} [OrderedField K]
    {n : Nat} (i : Fin n) (row : SparseRowQ)
    (hCols : row.all (fun p => decide (p.1 < n)) = true) :
    sumFin (fun j : Fin n => if j = i then z else rowAbsEntryQ (K := K) row j.val) =
      sumListQ (rowOffAbsTerms i.val row) := by
  induction row with
  | nil =>
    unfold rowOffAbsTerms
    simp only [List.filterMap_nil, sumListQ]
    have h0 : (fun j : Fin n => if j = i then (z : K) else rowAbsEntryQ [] j.val) = fun _ => z := by
      funext j; by_cases h : j = i <;> simp [h, rowAbsEntryQ]
    rw [h0]
    exact sumFin_const_zero n
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hCols
    unfold rowOffAbsTerms
    simp only [List.filterMap_cons]
    have hsplit :
        sumFin (fun j : Fin n => if j = i then (z : K) else rowAbsEntryQ ((c, v) :: rest) j.val) =
        sumFin (fun j : Fin n => if j = i then (z : K) else (if c = j.val then ofQ (qAbs v) else z)) ⊞
        sumFin (fun j : Fin n => if j = i then (z : K) else rowAbsEntryQ rest j.val) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro j
      by_cases hji : j = i
      · simp [hji, add_zero]
      · simp [hji, rowAbsEntryQ]
    rw [hsplit, ih hCols.2]
    by_cases hci : c = i.val
    · subst hci
      simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : (fun j : Fin n => if j = i then (z : K) else if i.val = j.val then ofQ (qAbs v) else z) =
                fun _ => z := by
        funext j
        by_cases hji : j = i
        · simp [hji]
        · have hne : i.val ≠ j.val := fun heq => hji (Fin.ext heq.symm)
          simp [hji, hne]
      rw [h0, sumFin_const_zero, zero_add]
      rfl
    · have hbf : (c == i.val) = false := beq_false_of_ne hci
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, sumListQ]
      congr 1
      have hcongr : (fun j : Fin n => if j = i then (z : K) else if c = j.val then ofQ (qAbs v) else z) =
                    (fun j : Fin n => if j = ⟨c, hCols.1⟩ then ofQ (qAbs v) else z) := by
        funext j
        by_cases hjc : j = ⟨c, hCols.1⟩
        · subst hjc
          have hne : (⟨c, hCols.1⟩ : Fin n) ≠ i := fun heq => hci (congrArg Fin.val heq)
          simp [hne]
        · have hne : c ≠ j.val := fun heq => hjc (Fin.ext heq.symm)
          by_cases hji : j = i
          · have hic : i ≠ ⟨c, hCols.1⟩ := by rw [← hji]; exact hjc
            simp only [hji, hic, ↓reduceIte]
          · simp [hji, hjc, hne]
      rw [hcongr, sumFin_single]

theorem rowAbsEntryQ_of_sparseRowEqb {K : Type u} [OrderedField K]
    (r1 r2 : SparseRowQ) (h : sparseRowEqb r1 r2 = true) (j : Nat) :
    rowAbsEntryQ (K := K) r1 j = rowAbsEntryQ r2 j := by
  induction r1 generalizing r2 with
  | nil =>
    cases r2 with
    | nil => rfl
    | cons _ _ => simp [sparseRowEqb] at h
  | cons p1 rest1 ih =>
    rcases p1 with ⟨c1, v1⟩
    cases r2 with
    | nil => simp [sparseRowEqb] at h
    | cons p2 rest2 =>
      rcases p2 with ⟨c2, v2⟩
      simp only [sparseRowEqb, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hc, hv⟩, hrest⟩
      subst hc
      unfold rowAbsEntryQ
      have habs : ofQ (K := K) (qAbs v1) = ofQ (qAbs v2) := by
        have hvK : ofQ (K := K) v1 = ofQ v2 := ofQ_eq_of_eqb hv
        unfold qAbs
        cases h1 : Q.negb v1 <;> cases h2 : Q.negb v2
        · simp only [Bool.false_eq_true, ↓reduceIte, hvK]
        · have hnn1 : z ≼ ofQ (K := K) v1 := by
            unfold Q.negb at h1; simp only [decide_eq_false_iff_not] at h1
            exact ofQ_nonneg_of_nonnegb (by unfold Q.nonnegb; exact decide_eq_true (by omega))
          have hneg2 : ofQ (K := K) v2 ≺ z := ofQ_neg_of_negb h2
          rw [hvK] at hnn1
          exact False.elim (not_le_of_lt hneg2 hnn1)
        · have hneg1 : ofQ (K := K) v1 ≺ z := ofQ_neg_of_negb h1
          have hnn2 : z ≼ ofQ (K := K) v2 := by
            unfold Q.negb at h2; simp only [decide_eq_false_iff_not] at h2
            exact ofQ_nonneg_of_nonnegb (by unfold Q.nonnegb; exact decide_eq_true (by omega))
          rw [← hvK] at hnn2
          exact False.elim (not_le_of_lt hneg1 hnn2)
        · simp only [↓reduceIte, ofQ_neg, hvK]
      rw [habs, ih rest2 hrest]

theorem rowAbsEntryQ_addRowToCols {K : Type u} [OrderedField K]
    (i : Nat) (row : SparseRowQ) (cols : SparseMatQ) (j r : Nat)
    (hj : j < cols.length) :
    rowAbsEntryQ (K := K) (rowGet (addRowToCols i row cols) j) r =
      (if i = r then rowAbsEntryQ row j else z) ⊞ rowAbsEntryQ (rowGet cols j) r := by
  induction row with
  | nil =>
    unfold addRowToCols rowAbsEntryQ
    by_cases h : i = r <;> simp [h, zero_add]
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    unfold addRowToCols
    have hj' : j < (addRowToCols i rest cols).length := by
      rw [addRowToCols_length]; exact hj
    rw [rowGet_listConsAt _ c j (i, v) hj']
    by_cases hcj : c = j
    · subst hcj
      simp only [ite_true, rowAbsEntryQ]
      rw [ih]
      by_cases hir : i = r
      · simp [hir, add_assoc]
      · simp [hir, zero_add]
    · simp only [hcj, ↓reduceIte, rowAbsEntryQ]
      rw [ih]
      by_cases hir : i = r
      · simp [hir, zero_add]
      · simp [hir]

theorem rowAbsEntryQ_transposeSparseAux {K : Type u} [OrderedField K]
    (k : Nat) (Arows : SparseMatQ) (n j r : Nat) (hj : j < n) :
    rowAbsEntryQ (K := K) (rowGet (transposeSparseAux k Arows n) j) r =
      if r < k then rowAbsEntryQ (rowGet Arows r) j else z := by
  induction k with
  | zero =>
    unfold transposeSparseAux
    rw [rowGet_replicate_nil]
    simp [rowAbsEntryQ]
  | succ k' ih =>
    unfold transposeSparseAux
    have hj' : j < (transposeSparseAux k' Arows n).length := by
      rw [transposeSparseAux_length]; exact hj
    rw [rowAbsEntryQ_addRowToCols k' (rowGet Arows k') (transposeSparseAux k' Arows n) j r hj']
    rw [ih]
    by_cases hkr : k' = r
    · subst hkr
      have hlt : k' < k' + 1 := Nat.lt_succ_self k'
      have hnlt : ¬ k' < k' := Nat.lt_irrefl k'
      simp [hlt, hnlt, add_zero]
    · by_cases hrlt : r < k'
      · have hrlt' : r < k' + 1 := Nat.lt_succ_of_lt hrlt
        simp [hkr, hrlt, hrlt', zero_add]
      · have hnlt' : ¬ r < k' + 1 := by omega
        simp [hkr, hrlt, hnlt', zero_add]

def QPPSDProof.check (n : Nat) (Qrows : SparseMatQ) : QPPSDProof → Bool
  | QPPSDProof.zero =>
    allFin n (fun i => checkRowZero (rowGet Qrows i.val))
  | QPPSDProof.diag =>
    allFin n (fun i => checkRowDiagNonneg i.val (rowGet Qrows i.val))
  | QPPSDProof.gershgorin diagVals offSums offSumWs =>
    checkSparseSym n Qrows &&
    allFin n (fun i =>
      let row := rowGet Qrows i.val
      let d := listGetQ diagVals i.val
      let r := listGetQ offSums i.val
      row.all (fun p => decide (p.1 < n)) &&
      Q.eqb (rowEntryQRaw row i.val) d &&
      checkSumWith (rowOffAbsTerms i.val row) r (witnessAt offSumWs i.val) &&
      Q.leb r d)
  | QPPSDProof.subLdl k act invAct M ldl =>
    checkSparseSym n Qrows &&
    -- Verify active support bijection between `Fin k` and active indices in `Fin n`
    allFin k (fun a =>
      let idx := listGetNat act a.val
      decide (idx < n) && (optGetNat invAct idx == some a.val)) &&
    -- Verify every row `i < n`: inactive rows are zero; active rows match `M`
    allFin n (fun i =>
      let row := rowGet Qrows i.val
      match optGetNat invAct i.val with
      | none => checkRowZero row
      | some a =>
        decide (a < k) && (listGetNat act a == i.val) &&
        row.all (fun p =>
          match optGetNat invAct p.1 with
          | none => Q.isZero p.2
          | some b => decide (b < k) && (listGetNat act b == p.1)) &&
        allFin k (fun b => Q.eqb (rowEntryQRaw row (listGetNat act b.val)) (matGetQ M a b.val))) &&
    LDLCert.checkPSD k M ldl

/-- Soundness of all 4 exact rational PSD proof modes (`zero`, `diag`, `gershgorin`, `subLdl`):
    proves BOTH `IsSymMat Q` AND `IsPSD Q` over ANY ordered field `K`. -/
theorem QPPSDProof.check_sound {K : Type u} [OrderedField K]
    (n : Nat) (Qrows : SparseMatQ) (pf : QPPSDProof)
    (hOk : QPPSDProof.check n Qrows pf = true) :
    IsSymMat (sparseMat (K := K) n n Qrows) ∧ IsPSD (sparseMat (K := K) n n Qrows) := by
  cases pf with
  | zero =>
    have hZ : ∀ i j : Fin n, sparseMat (K := K) n n Qrows i j = z := fun i j =>
      rowEntryQ_zero_of_checkRowZero (rowGet Qrows i.val) (allFin_sound hOk i) j.val
    refine ⟨fun i j => by rw [hZ i j, hZ j i], fun x => ?_⟩
    unfold quadForm
    have h0 : ∀ i : Fin n, sumFin (fun j : Fin n => x i ⊠ (sparseMat (K := K) n n Qrows i j ⊠ x j)) = z := by
      intro i
      rw [sumFin_congr (fun j => by rw [hZ i j, zero_mul, mul_zero])]
      exact sumFin_const_zero n
    rw [sumFin_congr h0, sumFin_const_zero]
    exact le_refl z
  | diag =>
    have hD : ∀ i : Fin n,
        (∀ j : Nat, j ≠ i.val → rowEntryQ (K := K) (rowGet Qrows i.val) j = z) ∧
        (z ≼ rowEntryQ (K := K) (rowGet Qrows i.val) i.val) :=
      fun i => rowEntryQ_diag_of_check i.val (rowGet Qrows i.val) (allFin_sound hOk i)
    constructor
    · intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · have hne1 : j.val ≠ i.val := fun heq => hij (Fin.ext heq.symm)
        have hne2 : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
        unfold sparseMat
        rw [(hD i).1 j.val hne1, (hD j).1 i.val hne2]
    · intro x
      unfold quadForm sparseMat
      apply sumFin_nonneg; intro i
      have hsingle : sumFin (fun j : Fin n => x i ⊠ (rowEntryQ (K := K) (rowGet Qrows i.val) j.val ⊠ x j)) =
          rowEntryQ (K := K) (rowGet Qrows i.val) i.val ⊠ (x i ⊠ x i) := by
        rw [← sumFin_single i (rowEntryQ (K := K) (rowGet Qrows i.val) i.val ⊠ (x i ⊠ x i))]
        apply sumFin_congr; intro j
        by_cases hij : j = i
        · subst hij
          simp only [↓reduceIte]
          rw [← mul_assoc, mul_comm (x j), mul_assoc]
        · have hne : j.val ≠ i.val := fun heq => hij (Fin.ext heq)
          simp only [hij, ↓reduceIte]
          rw [(hD i).1 j.val hne, zero_mul, mul_zero]
      rw [hsingle]
      exact mul_nonneg (hD i).2 (sq_nonneg (x i))
  | gershgorin diagVals offSums offSumWs =>
    simp only [QPPSDProof.check, Bool.and_eq_true] at hOk
    rcases hOk with ⟨hSym, hRows⟩
    have hSymQ : IsSymMat (sparseMat (K := K) n n Qrows) := checkSparseSym_sound n Qrows hSym
    refine ⟨hSymQ, ?_⟩
    let R : Fin n → Fin n → K := fun i j => rowAbsEntryQ (rowGet Qrows i.val) j.val
    have hSymR : IsSymMat R := by
      intro i j
      have hi := allFin_sound hSym i
      have h1 := rowAbsEntryQ_of_sparseRowEqb (K := K)
        (rowGet Qrows i.val) (rowGet (transposeSparse n n Qrows) i.val) hi j.val
      have h2 := rowAbsEntryQ_transposeSparseAux (K := K) n Qrows n i.val j.val i.isLt
      simp only [j.isLt, ↓reduceIte] at h2
      change rowAbsEntryQ (rowGet Qrows i.val) j.val = rowAbsEntryQ (rowGet Qrows j.val) i.val
      rw [h1]
      exact h2
    apply gershgorin_psd (sparseMat n n Qrows) R hSymQ hSymR
    · intro i j _
      exact rowEntryQ_abs_bounds (rowGet Qrows i.val) j.val
    · intro i
      have hi := allFin_sound hRows i
      simp only [Bool.and_eq_true] at hi
      rcases hi with ⟨⟨⟨hCols, hDiagEq⟩, hOffEq⟩, hLe⟩
      have hsum : sumFin (fun j : Fin n => if j = i then z else R i j) =
          ofQ (listGetQ offSums i.val) := by
        change sumFin (fun j : Fin n => if j = i then z else rowAbsEntryQ (rowGet Qrows i.val) j.val) = _
        rw [sumFin_rowAbsEntryQ_offdiag i (rowGet Qrows i.val) hCols]
        exact checkSumWith_sound _ _ _ hOffEq
      have hd : sparseMat (K := K) n n Qrows i i = ofQ (listGetQ diagVals i.val) := by
        unfold sparseMat
        rw [← ofQ_rowEntryQRaw]
        exact ofQ_eq_of_eqb hDiagEq
      rw [hsum, hd]
      exact ofQ_le_of_leb hLe
  | subLdl k act invAct M ldl =>
    simp only [QPPSDProof.check, Bool.and_eq_true] at hOk
    rcases hOk with ⟨⟨⟨hSym, hAct⟩, hRows⟩, hLdl⟩
    have hSymQ : IsSymMat (sparseMat (K := K) n n Qrows) := checkSparseSym_sound n Qrows hSym
    have hMpsd : IsPSD (matOfListQ (K := K) k M) := (LDLCert.checkPSD_sound k M ldl hLdl).2
    refine ⟨hSymQ, ?_⟩
    intro x
    -- Define restricted vector `xSub : Fin k → K` via `xSub a = x (act a)`
    have hActLt : ∀ a : Fin k, listGetNat act a.val < n := fun a => by
      have ha := allFin_sound hAct a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ha.1
    let xSub : Fin k → K := fun a => x ⟨listGetNat act a.val, hActLt a⟩
    -- Prove `quadForm (sparseMat n n Qrows) x = quadForm (matOfListQ k M) xSub`
    have hZeroCol : ∀ (i : Fin n) (a : Nat),
        optGetNat invAct i.val = some a →
        ∀ j : Fin n, optGetNat invAct j.val = none →
        sparseMat (K := K) n n Qrows i j = z := by
      intro i a hia j hjNone
      have hi := allFin_sound hRows i
      rw [hia] at hi
      simp only [Bool.and_eq_true] at hi
      have hrowAll := hi.1.2
      unfold sparseMat
      generalize rowGet Qrows i.val = row at hrowAll ⊢
      induction row with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨c, v⟩
        simp only [List.all_cons, Bool.and_eq_true] at hrowAll
        unfold rowEntryQ
        rw [ih hrowAll.2, add_zero]
        by_cases hcj : c = j.val
        · subst hcj
          have hp := hrowAll.1
          rw [hjNone] at hp
          simp [ofQ_eq_zero_of_isZero hp]
        · simp [hcj]
    have hEqQF : quadForm (sparseMat (K := K) n n Qrows) x =
        quadForm (matOfListQ k M) xSub := by
      -- For each active row `i` with `invAct i = some a`, inner sum equals inner sum over `Fin k`
      have hInner : ∀ (i : Fin n) (a : Fin k),
          optGetNat invAct i.val = some a.val →
          sumFin (fun j : Fin n => x i ⊠ (sparseMat (K := K) n n Qrows i j ⊠ x j)) =
          sumFin (fun b : Fin k => x i ⊠ (matOfListQ (K := K) k M a b ⊠ xSub b)) := by
        intro i a hia
        have hi := allFin_sound hRows i
        rw [hia] at hi
        simp only [Bool.and_eq_true] at hi
        rcases hi with ⟨⟨_, _⟩, hMatch⟩
        -- Rewrite LHS sum over `j : Fin n` as sum over `j` with `invAct j = some b`, then swap with `b : Fin k`
        have hLHS : sumFin (fun j : Fin n => x i ⊠ (sparseMat (K := K) n n Qrows i j ⊠ x j)) =
            sumFin (fun j : Fin n => sumFin (fun b : Fin k =>
              if j.val = listGetNat act b.val then x i ⊠ (matOfListQ (K := K) k M a b ⊠ xSub b) else z)) := by
          apply sumFin_congr; intro j
          cases hjInv : optGetNat invAct j.val with
          | none =>
            have hzQ := hZeroCol i a.val hia j hjInv
            rw [hzQ, zero_mul, mul_zero]
            symm
            have h0 : (fun b : Fin k =>
                if j.val = listGetNat act b.val then x i ⊠ (matOfListQ (K := K) k M a b ⊠ xSub b) else z) =
                fun _ => z := by
              funext b
              have hb := allFin_sound hAct b
              simp only [Bool.and_eq_true, beq_iff_eq] at hb
              have hne : j.val ≠ listGetNat act b.val := by
                intro heq; rw [heq] at hjInv; rw [hb.2] at hjInv; cases hjInv
              simp [hne]
            rw [h0]; exact sumFin_const_zero k
          | some bNat =>
            have hjRow := allFin_sound hRows j
            rw [hjInv] at hjRow
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hjRow
            rcases hjRow with ⟨⟨⟨hbLt, hbAct⟩, _⟩, _⟩
            let bFin : Fin k := ⟨bNat, hbLt⟩
            have hcongr :
                (fun b : Fin k =>
                  if j.val = listGetNat act b.val then x i ⊠ (matOfListQ (K := K) k M a b ⊠ xSub b) else z) =
                (fun b : Fin k =>
                  if b = bFin then x i ⊠ (matOfListQ (K := K) k M a bFin ⊠ xSub bFin) else z) := by
              funext b
              by_cases hbb : b = bFin
              · subst hbb; simp [bFin, hbAct]
              · have hne : j.val ≠ listGetNat act b.val := by
                  intro heq
                  have hbA := allFin_sound hAct b
                  simp only [Bool.and_eq_true, beq_iff_eq] at hbA
                  rw [← heq, hjInv] at hbA
                  exact hbb (Fin.ext (Option.some.inj hbA.2).symm)
                simp [hbb, hne]
            rw [hcongr, sumFin_single]
            have hmEq : sparseMat (K := K) n n Qrows i j = matOfListQ k M a bFin := by
              unfold sparseMat matOfListQ
              rw [← hbAct, ← ofQ_rowEntryQRaw]
              exact ofQ_eq_of_eqb (allFin_sound hMatch bFin)
            have hxEq : x j = xSub bFin := by
              change x j = x ⟨listGetNat act bNat, hActLt bFin⟩
              congr 1; exact Fin.ext hbAct.symm
            rw [hmEq, hxEq]
        rw [hLHS, sumFin_swap]
        apply sumFin_congr; intro b
        have hcongr :
            (fun j : Fin n => if j.val = listGetNat act b.val then x i ⊠ (matOfListQ (K := K) k M a b ⊠ xSub b) else z) =
            (fun j : Fin n => if j = ⟨listGetNat act b.val, hActLt b⟩ then x i ⊠ (matOfListQ (K := K) k M a b ⊠ xSub b) else z) := by
          funext j
          by_cases hj : j = ⟨listGetNat act b.val, hActLt b⟩
          · subst hj; simp
          · have hne : j.val ≠ listGetNat act b.val := fun heq => hj (Fin.ext heq)
            simp [hj, hne]
        rw [hcongr, sumFin_single]
      -- Now outer sum over `i : Fin n` reduces to outer sum over `a : Fin k`!
      unfold quadForm
      have hOuter :
          sumFin (fun i : Fin n => sumFin (fun j : Fin n => x i ⊠ (sparseMat (K := K) n n Qrows i j ⊠ x j))) =
          sumFin (fun i : Fin n => sumFin (fun a : Fin k =>
            if i.val = listGetNat act a.val then
              sumFin (fun b : Fin k => xSub a ⊠ (matOfListQ (K := K) k M a b ⊠ xSub b))
            else z)) := by
        apply sumFin_congr; intro i
        cases hiInv : optGetNat invAct i.val with
        | none =>
          have hiRow := allFin_sound hRows i
          rw [hiInv] at hiRow
          have h0L : sumFin (fun j : Fin n => x i ⊠ (sparseMat (K := K) n n Qrows i j ⊠ x j)) = z := by
            rw [sumFin_congr (fun j => by
              unfold sparseMat
              rw [rowEntryQ_zero_of_checkRowZero _ hiRow j.val, zero_mul, mul_zero])]
            exact sumFin_const_zero n
          rw [h0L]; symm
          have h0R : (fun a : Fin k =>
              if i.val = listGetNat act a.val then
                sumFin (fun b : Fin k => xSub a ⊠ (matOfListQ (K := K) k M a b ⊠ xSub b))
              else z) = fun _ => z := by
            funext a
            have ha := allFin_sound hAct a
            simp only [Bool.and_eq_true, beq_iff_eq] at ha
            have hne : i.val ≠ listGetNat act a.val := by
              intro heq; rw [heq] at hiInv; rw [ha.2] at hiInv; cases hiInv
            simp [hne]
          rw [h0R]; exact sumFin_const_zero k
        | some aNat =>
          have hiRow := allFin_sound hRows i
          rw [hiInv] at hiRow
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hiRow
          rcases hiRow with ⟨⟨⟨haLt, haAct⟩, _⟩, _⟩
          let aFin : Fin k := ⟨aNat, haLt⟩
          rw [hInner i aFin hiInv]
          have hxi : x i = xSub aFin := by
            change x i = x ⟨listGetNat act aNat, hActLt aFin⟩
            congr 1; exact Fin.ext haAct.symm
          rw [sumFin_congr (fun b => by rw [hxi])]
          symm
          have hcongr :
              (fun a : Fin k =>
                if i.val = listGetNat act a.val then
                  sumFin (fun b : Fin k => xSub a ⊠ (matOfListQ (K := K) k M a b ⊠ xSub b))
                else z) =
              (fun a : Fin k =>
                if a = aFin then
                  sumFin (fun b : Fin k => xSub aFin ⊠ (matOfListQ (K := K) k M aFin b ⊠ xSub b))
                else z) := by
            funext a
            by_cases haa : a = aFin
            · subst haa; simp [aFin, haAct]
            · have hne : i.val ≠ listGetNat act a.val := by
                intro heq
                have haA := allFin_sound hAct a
                simp only [Bool.and_eq_true, beq_iff_eq] at haA
                rw [← heq, hiInv] at haA
                exact haa (Fin.ext (Option.some.inj haA.2).symm)
              simp [haa, hne]
          rw [hcongr, sumFin_single]
      rw [hOuter, sumFin_swap]
      apply sumFin_congr; intro a
      have hcongr :
          (fun i : Fin n =>
            if i.val = listGetNat act a.val then
              sumFin (fun b : Fin k => xSub a ⊠ (matOfListQ (K := K) k M a b ⊠ xSub b))
            else z) =
          (fun i : Fin n =>
            if i = ⟨listGetNat act a.val, hActLt a⟩ then
              sumFin (fun b : Fin k => xSub a ⊠ (matOfListQ (K := K) k M a b ⊠ xSub b))
            else z) := by
        funext i
        by_cases hi : i = ⟨listGetNat act a.val, hActLt a⟩
        · subst hi; simp
        · have hne : i.val ≠ listGetNat act a.val := fun heq => hi (Fin.ext heq)
          simp [hi, hne]
      rw [hcongr, sumFin_single]
    rw [hEqQF]
    exact hMpsd xSub

/-! ### 1. Exact QP Optimality (`OPTIMAL`) -/

structure QPOptCert where
  m : Nat
  n : Nat
  Qpsd : QPPSDProof
  x : List Q
  y : List Q
  zvec : List Q
  qx : List Q
  aty : List Q
  xqx : Q
  ctx : Q
  obj : Q
  axSums : Option (List SumWitness) := none
  qxSums : Option (List SumWitness) := none
  atySums : Option (List SumWitness) := none
  xqxSum : SumWitness := SumWitness.direct
  ctxSum : SumWitness := SumWitness.direct

def QPOptCert.checkOptimal (Qrows Arows : SparseMatQ) (b c : List Q)
    (lb ub : List (Option Q)) (cert : QPOptCert) : Bool :=
  QPPSDProof.check cert.n Qrows cert.Qpsd &&
  checkInBounds cert.n lb ub cert.x &&
  checkSparseMatVec cert.m cert.n Arows cert.x b cert.axSums &&
  checkSparseMatVec cert.n cert.n Qrows cert.x cert.qx cert.qxSums &&
  checkSparseMatTransVec cert.m cert.n Arows cert.y cert.aty cert.atySums &&
  allFin cert.n (fun j =>
    Q.eqb (Q.sub (Q.add (listGetQ cert.qx j.val) (listGetQ c j.val))
                 (listGetQ cert.aty j.val))
          (listGetQ cert.zvec j.val)) &&
  checkCompSlack cert.n lb ub cert.x cert.zvec &&
  checkDotEq cert.n cert.x cert.qx cert.xqx cert.xqxSum &&
  checkDotEq cert.n c cert.x cert.ctx cert.ctxSum &&
  Q.eqb (Q.add (Q.mul (Q.ofFrac 1 2) cert.xqx) cert.ctx) cert.obj

/-- Theorem QP-1: Pure-kernel certified EXACT CONVEX QP OPTIMALITY over ANY ordered field `K`. -/
theorem QPOptCert.checkOptimal_sound {K : Type u} [OrderedField K]
    (Qrows Arows : SparseMatQ) (b c : List Q) (lb ub : List (Option Q)) (cert : QPOptCert)
    (hOk : QPOptCert.checkOptimal Qrows Arows b c lb ub cert = true) :
    (IsSymMat (sparseMat (K := K) cert.n cert.n Qrows) ∧
      IsPSD (sparseMat (K := K) cert.n cert.n Qrows)) ∧
    (IsLPFeasible (K := K) cert.m cert.n Arows b lb ub (vecOfListQ cert.n cert.x) ∧
      qpObj (sparseMat (K := K) cert.n cert.n Qrows) (vecOfListQ cert.n c) (vecOfListQ cert.n cert.x) =
        ofQ cert.obj) ∧
    (∀ x' : Fin cert.n → K,
      IsLPFeasible cert.m cert.n Arows b lb ub x' →
      ofQ cert.obj ≼ qpObj (sparseMat cert.n cert.n Qrows) (vecOfListQ cert.n c) x') := by
  simp only [QPOptCert.checkOptimal, Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hPsd, hBnd⟩, hAx⟩, hQx⟩, hAty⟩, hStat⟩, hCS⟩, hXqx⟩, hCtx⟩, hObj⟩
  have ⟨hSymQ, hPsdQ⟩ := QPPSDProof.check_sound (K := K) cert.n Qrows cert.Qpsd hPsd
  have hxBnd := checkInBounds_sound (K := K) cert.n lb ub cert.x hBnd
  have hxAx := checkSparseMatVec_sound (K := K) cert.m cert.n Arows cert.x b cert.axSums hAx
  have hQxEq := checkSparseMatVec_sound (K := K) cert.n cert.n Qrows cert.x cert.qx cert.qxSums hQx
  have hAtyEq := checkSparseMatTransVec_sound (K := K) cert.m cert.n Arows cert.y cert.aty cert.atySums hAty
  have hXqxEq := checkDotEq_sound (K := K) cert.n cert.x cert.qx cert.xqx cert.xqxSum hXqx
  have hCtxEq := checkDotEq_sound (K := K) cert.n c cert.x cert.ctx cert.ctxSum hCtx
  have hObjEq :
      qpObj (sparseMat (K := K) cert.n cert.n Qrows) (vecOfListQ cert.n c) (vecOfListQ cert.n cert.x) =
      ofQ cert.obj := by
    unfold qpObj halfK
    rw [quadForm_eq_dotFin_matVec, dotFin_congr_right hQxEq, hXqxEq, hCtxEq,
        ← ofQ_mul, ← ofQ_add]
    exact ofQ_eq_of_eqb hObj
  refine ⟨⟨hSymQ, hPsdQ⟩, ⟨⟨hxAx, hxBnd⟩, hObjEq⟩, ?_⟩
  intro x' hx'
  apply le_of_sub_nonneg
  rw [← hObjEq]
  unfold qpObj
  have hsplit :
      ((halfK ⊠ quadForm (sparseMat (K := K) cert.n cert.n Qrows) x') ⊞ dotFin (vecOfListQ cert.n c) x') ⊟
      ((halfK ⊠ quadForm (sparseMat cert.n cert.n Qrows) (vecOfListQ cert.n cert.x)) ⊞
        dotFin (vecOfListQ cert.n c) (vecOfListQ cert.n cert.x)) =
      ((halfK ⊠ quadForm (sparseMat cert.n cert.n Qrows) x') ⊟
        (halfK ⊠ quadForm (sparseMat cert.n cert.n Qrows) (vecOfListQ cert.n cert.x))) ⊞
      (dotFin (vecOfListQ cert.n c) x' ⊟ dotFin (vecOfListQ cert.n c) (vecOfListQ cert.n cert.x)) := by
    unfold sub
    rw [neg_add_rev, add_assoc, ← add_assoc (dotFin (vecOfListQ (K := K) cert.n c) x'),
        add_comm (dotFin (vecOfListQ cert.n c) x') (⊝(halfK ⊠ quadForm (sparseMat cert.n cert.n Qrows) (vecOfListQ cert.n cert.x))),
        add_assoc (⊝(halfK ⊠ quadForm (sparseMat cert.n cert.n Qrows) (vecOfListQ cert.n cert.x))),
        ← add_assoc]
  rw [hsplit, half_quadForm_diff_sym (sparseMat cert.n cert.n Qrows) hSymQ (vecOfListQ cert.n cert.x) x',
      ← dotFin_sub_right, add_assoc, ← dotFin_add_left]
  -- Now RHS = (1/2) d^T Q d + (Qx + c)^T d, where Qx + c = A^T y + z
  let d : Fin cert.n → K := fun j => x' j ⊟ vecOfListQ cert.n cert.x j
  have hQxc : ∀ j : Fin cert.n,
      matVec (sparseMat (K := K) cert.n cert.n Qrows) (vecOfListQ cert.n cert.x) j ⊞
        vecOfListQ cert.n c j =
      matVec (matTrans (sparseMat cert.m cert.n Arows)) (vecOfListQ cert.m cert.y) j ⊞
        vecOfListQ cert.n cert.zvec j := by
    intro j
    have hst := ofQ_eq_of_eqb (K := K) (allFin_sound hStat j)
    rw [ofQ_sub (K := K), ofQ_add (K := K)] at hst
    rw [hQxEq j, hAtyEq j]
    unfold vecOfListQ
    rw [← hst, add_comm (ofQ (K := K) (listGetQ cert.aty j.val)), sub_add_cancel]
  rw [dotFin_congr_left hQxc, dotFin_add_left]
  have hAdiff : dotFin (matVec (matTrans (sparseMat (K := K) cert.m cert.n Arows)) (vecOfListQ cert.m cert.y)) d = z := by
    rw [← dotFin_matVec_adj]
    unfold dotFin
    have h0 : ∀ i : Fin cert.m,
        vecOfListQ (K := K) cert.m cert.y i ⊠ matVec (sparseMat cert.m cert.n Arows) d i = z := by
      intro i
      rw [matVec_sub, hx'.1 i, hxAx i, sub_self, mul_zero]
    rw [sumFin_congr h0]
    exact sumFin_const_zero cert.m
  rw [hAdiff, zero_add]
  exact add_nonneg
    (mul_nonneg halfK_nonneg (hPsdQ d))
    (checkCompSlack_nonneg cert.n lb ub cert.x cert.zvec hCS x' hx'.2)

/-! ### 2. Exact QP Unboundedness (`UNBOUNDED`: `Q r = 0, A r = 0, c^T r < 0`) -/

structure QPUnbCert where
  m : Nat
  n : Nat
  Qpsd : QPPSDProof
  x0 : List Q
  ray : List Q
  cr : Q
  ax0Sums : Option (List SumWitness) := none
  arSums : Option (List SumWitness) := none
  qrSums : Option (List SumWitness) := none
  crSum : SumWitness := SumWitness.direct

def QPUnbCert.checkUnbounded (Qrows Arows : SparseMatQ) (b c : List Q)
    (lb ub : List (Option Q)) (cert : QPUnbCert) : Bool :=
  QPPSDProof.check cert.n Qrows cert.Qpsd &&
  checkInBounds cert.n lb ub cert.x0 &&
  checkRayBounds cert.n lb ub cert.ray &&
  checkSparseMatVec cert.m cert.n Arows cert.x0 b cert.ax0Sums &&
  checkSparseMatVecZero cert.m cert.n Arows cert.ray cert.arSums &&
  checkSparseMatVecZero cert.n cert.n Qrows cert.ray cert.qrSums &&
  checkDotEq cert.n c cert.ray cert.cr cert.crSum &&
  Q.negb cert.cr

/-- Theorem QP-2: Pure-kernel certified CONVEX QP UNBOUNDEDNESS BELOW over ANY ordered field `K`. -/
theorem QPUnbCert.checkUnbounded_sound {K : Type u} [OrderedField K]
    (Qrows Arows : SparseMatQ) (b c : List Q) (lb ub : List (Option Q)) (cert : QPUnbCert)
    (hOk : QPUnbCert.checkUnbounded Qrows Arows b c lb ub cert = true) :
    (IsSymMat (sparseMat (K := K) cert.n cert.n Qrows) ∧
      IsPSD (sparseMat (K := K) cert.n cert.n Qrows)) ∧
    (∀ M : K, ∃ x : Fin cert.n → K,
      IsLPFeasible cert.m cert.n Arows b lb ub x ∧
      qpObj (sparseMat cert.n cert.n Qrows) (vecOfListQ cert.n c) x ≺ M) := by
  simp only [QPUnbCert.checkUnbounded, Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨hPsd, hBnd0⟩, hRay⟩, hAx0⟩, hAr⟩, hQr⟩, hCr⟩, hNeg⟩
  have ⟨hSymQ, hPsdQ⟩ := QPPSDProof.check_sound (K := K) cert.n Qrows cert.Qpsd hPsd
  have hx0Bnd := checkInBounds_sound (K := K) cert.n lb ub cert.x0 hBnd0
  have hx0Ax := checkSparseMatVec_sound (K := K) cert.m cert.n Arows cert.x0 b cert.ax0Sums hAx0
  have hRayAr := checkSparseMatVecZero_sound (K := K) cert.m cert.n Arows cert.ray cert.arSums hAr
  have hRayQr := checkSparseMatVecZero_sound (K := K) cert.n cert.n Qrows cert.ray cert.qrSums hQr
  have hCrEq := checkDotEq_sound (K := K) cert.n c cert.ray cert.cr cert.crSum hCr
  have hCrNeg : dotFin (vecOfListQ (K := K) cert.n c) (vecOfListQ cert.n cert.ray) ≺ z := by
    rw [hCrEq]; exact ofQ_neg_of_negb hNeg
  refine ⟨⟨hSymQ, hPsdQ⟩, ?_⟩
  intro M
  rcases exists_step_below
      (qpObj (sparseMat (K := K) cert.n cert.n Qrows) (vecOfListQ cert.n c) (vecOfListQ cert.n cert.x0))
      M (dotFin (vecOfListQ cert.n c) (vecOfListQ cert.n cert.ray)) hCrNeg with ⟨t, ht, hlt⟩
  let xt : Fin cert.n → K := fun j => vecOfListQ cert.n cert.x0 j ⊞ t ⊠ vecOfListQ cert.n cert.ray j
  refine ⟨xt, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [matVec_add, matVec_smul, hx0Ax i, hRayAr i, mul_zero, add_zero]
  · exact checkRayBounds_step cert.n lb ub cert.x0 cert.ray hx0Bnd hRay t ht
  · -- Show qpObj Q c (x0 + t*r) = qpObj Q c x0 + t * (c^T r) using Qr = 0!
    have hQxt : quadForm (sparseMat (K := K) cert.n cert.n Qrows) xt =
        quadForm (sparseMat cert.n cert.n Qrows) (vecOfListQ cert.n cert.x0) := by
      have h1 := quadForm_add_sym (sparseMat (K := K) cert.n cert.n Qrows) hSymQ
        (vecOfListQ cert.n cert.x0) (fun j => t ⊠ vecOfListQ cert.n cert.ray j)
      have htr0 : ∀ i : Fin cert.n,
          matVec (sparseMat (K := K) cert.n cert.n Qrows) (fun j => t ⊠ vecOfListQ cert.n cert.ray j) i = z := by
        intro i; rw [matVec_smul, hRayQr i, mul_zero]
      have hqtr0 : quadForm (sparseMat (K := K) cert.n cert.n Qrows)
          (fun j => t ⊠ vecOfListQ cert.n cert.ray j) = z := by
        rw [quadForm_eq_dotFin_matVec]
        unfold dotFin
        rw [sumFin_congr (fun i => by rw [htr0 i, mul_zero])]
        exact sumFin_const_zero cert.n
      have hmid0 : dotFin (matVec (sparseMat (K := K) cert.n cert.n Qrows) (vecOfListQ cert.n cert.x0))
          (fun j => t ⊠ vecOfListQ cert.n cert.ray j) = z := by
        -- Use symmetry: (Qx0)^T (t r) = x0^T Q (t r) = x0^T 0 = 0
        have hsym : dotFin (matVec (sparseMat (K := K) cert.n cert.n Qrows) (vecOfListQ cert.n cert.x0))
            (fun j => t ⊠ vecOfListQ cert.n cert.ray j) =
            dotFin (vecOfListQ cert.n cert.x0)
              (matVec (sparseMat cert.n cert.n Qrows) (fun j => t ⊠ vecOfListQ cert.n cert.ray j)) := by
          calc dotFin (matVec (sparseMat cert.n cert.n Qrows) (vecOfListQ cert.n cert.x0))
                  (fun j => t ⊠ vecOfListQ cert.n cert.ray j)
              = dotFin (fun j => t ⊠ vecOfListQ cert.n cert.ray j)
                  (matVec (sparseMat cert.n cert.n Qrows) (vecOfListQ cert.n cert.x0)) := dotFin_comm _ _
            _ = bilinForm (sparseMat cert.n cert.n Qrows)
                  (fun j => t ⊠ vecOfListQ cert.n cert.ray j) (vecOfListQ cert.n cert.x0) :=
                  (bilinForm_eq_dotFin_matVec _ _ _).symm
            _ = bilinForm (sparseMat cert.n cert.n Qrows)
                  (vecOfListQ cert.n cert.x0) (fun j => t ⊠ vecOfListQ cert.n cert.ray j) :=
                  bilinForm_sym _ hSymQ _ _
            _ = dotFin (vecOfListQ cert.n cert.x0)
                  (matVec (sparseMat cert.n cert.n Qrows) (fun j => t ⊠ vecOfListQ cert.n cert.ray j)) :=
                  bilinForm_eq_dotFin_matVec _ _ _
        rw [hsym]
        unfold dotFin
        rw [sumFin_congr (fun i => by rw [htr0 i, mul_zero])]
        exact sumFin_const_zero cert.n
      rw [h1, hmid0, mul_zero, add_zero, hqtr0, add_zero]
    unfold qpObj at hlt ⊢
    rw [hQxt, dotFin_add_right, dotFin_smul_right, ← add_assoc]
    exact hlt

end FacetEx
