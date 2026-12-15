/-
FacetExLean/IntervalSDP.lean
============================
Zero-trust pure-kernel Continuous-Parameter Interval-Matrix PD & PSD
soundness (`FacetEx-IntervalSDP-Cert-v1`), supporting BOTH:
  - `d_scaled_gershgorin` (Perron-Frobenius D-scaled Rump/SOS padding), and
  - `frobenius` (exact squared-Frobenius Cauchy-Schwarz padding).
ZERO eigenvalues, ZERO square roots, ZERO floating-point, valid over ANY
ordered field `K` (`ℚ`, `ℝ`, ...)!
-/
import FacetExLean.PolytopePSD

namespace FacetEx
open OF

section IntervalSDPTheory

variable {K : Type u} [OrderedField K]

/-- Pairwise SOS inequality for D-scaled Gershgorin / Rump padding:
    If `d_i > 0`, `d_j > 0`, and `-e ≤ Δ ≤ e`, then
    `e * ((d_j/d_i) x_i^2 + (d_i/d_j) x_j^2) + 2 Δ x_i x_j ≥ 0`.
    Pure elementary algebra, zero square roots! -/
theorem d_scaled_pair_nonneg (di dj e Δ xi xj : K)
    (hdi : z ≺ di) (hdj : z ≺ dj)
    (hlo : z ≼ e ⊞ Δ) (hhi : z ≼ e ⊟ Δ) :
    z ≼ (e ⊠ ((dj ⊘ di) ⊠ (xi ⊠ xi) ⊞ (di ⊘ dj) ⊠ (xj ⊠ xj))) ⊞
        ((Δ ⊠ (xi ⊠ xj)) ⊞ (Δ ⊠ (xi ⊠ xj))) := by
  have hdi_ne : di ≠ z := Ne.symm hdi.2
  have hdj_ne : dj ≠ z := Ne.symm hdj.2
  have hdidj_pos : z ≺ di ⊠ dj := mul_pos hdi hdj
  have hdidj_ne : di ⊠ dj ≠ z := Ne.symm hdidj_pos.2
  have hinv_pos : z ≺ inv (di ⊠ dj) := inv_pos hdidj_pos
  have hbase_nonneg : z ≼ (dj ⊘ di) ⊠ (xi ⊠ xi) ⊞ (di ⊘ dj) ⊠ (xj ⊠ xj) :=
    add_nonneg (mul_nonneg (mul_nonneg hdj.1 (inv_pos hdi).1) (sq_nonneg xi))
               (mul_nonneg (mul_nonneg hdi.1 (inv_pos hdj).1) (sq_nonneg xj))
  -- Identity: (dj/di) xi^2 + (di/dj) xj^2 + 2 xi xj = inv(di*dj) * (dj*xi + di*xj)^2
  --       and (dj/di) xi^2 + (di/dj) xj^2 - 2 xi xj = inv(di*dj) * (dj*xi - di*xj)^2
  have hsq_plus :
      ((dj ⊘ di) ⊠ (xi ⊠ xi) ⊞ (di ⊘ dj) ⊠ (xj ⊠ xj)) ⊞ ((xi ⊠ xj) ⊞ (xi ⊠ xj)) =
      inv (di ⊠ dj) ⊠ (((dj ⊠ xi) ⊞ (di ⊠ xj)) ⊠ ((dj ⊠ xi) ⊞ (di ⊠ xj))) := by
    apply mul_left_cancel hdidj_ne
    rw [← mul_assoc (di ⊠ dj) (inv (di ⊠ dj)), mul_inv_cancel hdidj_ne, one_mul, left_distrib, left_distrib]
    have t1 : (di ⊠ dj) ⊠ ((dj ⊘ di) ⊠ (xi ⊠ xi)) = (dj ⊠ xi) ⊠ (dj ⊠ xi) := by
      have h1 : (di ⊠ dj) ⊠ (dj ⊘ di) = dj ⊠ dj := by
        rw [mul_comm di dj, mul_assoc, mul_div_cancel hdi_ne]
      rw [← mul_assoc, h1, mul_assoc, ← mul_assoc dj xi xi, mul_comm dj xi,
          mul_assoc xi dj xi, ← mul_assoc, mul_comm dj xi]
    have t2 : (di ⊠ dj) ⊠ ((di ⊘ dj) ⊠ (xj ⊠ xj)) = (di ⊠ xj) ⊠ (di ⊠ xj) := by
      have h1 : (di ⊠ dj) ⊠ (di ⊘ dj) = di ⊠ di := by
        rw [mul_assoc, mul_div_cancel hdj_ne]
      rw [← mul_assoc, h1, mul_assoc, ← mul_assoc di xj xj, mul_comm di xj,
          mul_assoc xj di xj, ← mul_assoc, mul_comm di xj]
    have t3 : (di ⊠ dj) ⊠ (xi ⊠ xj) = (dj ⊠ xi) ⊠ (di ⊠ xj) := by
      rw [mul_comm di dj, mul_assoc, ← mul_assoc di xi xj, mul_comm di xi,
          mul_assoc xi di xj, ← mul_assoc]
    rw [t1, t2, left_distrib, t3]
    -- Now expand RHS: (a + b)(a + b) = (a*a + b*b) + (a*b + a*b)
    let a := dj ⊠ xi
    let b := di ⊠ xj
    change ((a ⊠ a) ⊞ (b ⊠ b)) ⊞ ((a ⊠ b) ⊞ (a ⊠ b)) = (a ⊞ b) ⊠ (a ⊞ b)
    rw [right_distrib, left_distrib, left_distrib, mul_comm b a]
    rw [add_assoc (a ⊠ a) (b ⊠ b), add_comm (b ⊠ b) ((a ⊠ b) ⊞ (a ⊠ b)),
        add_assoc (a ⊠ b) (a ⊠ b) (b ⊠ b), ← add_assoc (a ⊠ a) (a ⊠ b)]
  have hsq_minus :
      ((dj ⊘ di) ⊠ (xi ⊠ xi) ⊞ (di ⊘ dj) ⊠ (xj ⊠ xj)) ⊟ ((xi ⊠ xj) ⊞ (xi ⊠ xj)) =
      inv (di ⊠ dj) ⊠ (((dj ⊠ xi) ⊟ (di ⊠ xj)) ⊠ ((dj ⊠ xi) ⊟ (di ⊠ xj))) := by
    apply mul_left_cancel hdidj_ne
    rw [← mul_assoc (di ⊠ dj) (inv (di ⊠ dj)), mul_inv_cancel hdidj_ne, one_mul, mul_sub, left_distrib]
    have t1 : (di ⊠ dj) ⊠ ((dj ⊘ di) ⊠ (xi ⊠ xi)) = (dj ⊠ xi) ⊠ (dj ⊠ xi) := by
      have h1 : (di ⊠ dj) ⊠ (dj ⊘ di) = dj ⊠ dj := by
        rw [mul_comm di dj, mul_assoc, mul_div_cancel hdi_ne]
      rw [← mul_assoc, h1, mul_assoc, ← mul_assoc dj xi xi, mul_comm dj xi,
          mul_assoc xi dj xi, ← mul_assoc, mul_comm dj xi]
    have t2 : (di ⊠ dj) ⊠ ((di ⊘ dj) ⊠ (xj ⊠ xj)) = (di ⊠ xj) ⊠ (di ⊠ xj) := by
      have h1 : (di ⊠ dj) ⊠ (di ⊘ dj) = di ⊠ di := by
        rw [mul_assoc, mul_div_cancel hdj_ne]
      rw [← mul_assoc, h1, mul_assoc, ← mul_assoc di xj xj, mul_comm di xj,
          mul_assoc xj di xj, ← mul_assoc, mul_comm di xj]
    have t3 : (di ⊠ dj) ⊠ (xi ⊠ xj) = (dj ⊠ xi) ⊠ (di ⊠ xj) := by
      rw [mul_comm di dj, mul_assoc, ← mul_assoc di xi xj, mul_comm di xi,
          mul_assoc xi di xj, ← mul_assoc]
    rw [t1, t2, left_distrib, t3]
    let a := dj ⊠ xi
    let b := di ⊠ xj
    change ((a ⊠ a) ⊞ (b ⊠ b)) ⊟ ((a ⊠ b) ⊞ (a ⊠ b)) = (a ⊟ b) ⊠ (a ⊟ b)
    unfold sub
    rw [right_distrib, left_distrib, left_distrib, mul_neg, neg_mul, neg_mul_neg,
        mul_comm b a, neg_add_rev]
    rw [add_assoc (a ⊠ a) (b ⊠ b), add_comm (b ⊠ b) (⊝(a ⊠ b) ⊞ ⊝(a ⊠ b)),
        add_assoc (⊝(a ⊠ b)) (⊝(a ⊠ b)) (b ⊠ b), ← add_assoc (a ⊠ a) (⊝(a ⊠ b))]
  let B := (dj ⊘ di) ⊠ (xi ⊠ xi) ⊞ (di ⊘ dj) ⊠ (xj ⊠ xj)
  let C := (xi ⊠ xj) ⊞ (xi ⊠ xj)
  cases le_total z Δ with
  | inl hΔ =>
    have heq : (e ⊠ B) ⊞ ((Δ ⊠ (xi ⊠ xj)) ⊞ (Δ ⊠ (xi ⊠ xj))) =
               ((e ⊟ Δ) ⊠ B) ⊞ (Δ ⊠ (B ⊞ C)) := by
      have hDC : Δ ⊠ C = (Δ ⊠ (xi ⊠ xj)) ⊞ (Δ ⊠ (xi ⊠ xj)) := left_distrib Δ _ _
      rw [left_distrib Δ B C, ← add_assoc ((e ⊟ Δ) ⊠ B) (Δ ⊠ B) (Δ ⊠ C),
          ← right_distrib (e ⊟ Δ) Δ B, sub_add_cancel, hDC]
    change z ≼ (e ⊠ B) ⊞ ((Δ ⊠ (xi ⊠ xj)) ⊞ (Δ ⊠ (xi ⊠ xj)))
    rw [heq]
    have hsqp : B ⊞ C = inv (di ⊠ dj) ⊠ (((dj ⊠ xi) ⊞ (di ⊠ xj)) ⊠ ((dj ⊠ xi) ⊞ (di ⊠ xj))) := hsq_plus
    rw [hsqp]
    exact add_nonneg (mul_nonneg hhi hbase_nonneg)
                     (mul_nonneg hΔ (mul_nonneg hinv_pos.1 (sq_nonneg _)))
  | inr hΔ =>
    have hnegΔ : z ≼ ⊝Δ := neg_nonneg_of_nonpos hΔ
    have heq : (e ⊠ B) ⊞ ((Δ ⊠ (xi ⊠ xj)) ⊞ (Δ ⊠ (xi ⊠ xj))) =
               ((e ⊞ Δ) ⊠ B) ⊞ ((⊝Δ) ⊠ (B ⊟ C)) := by
      have hDC : ⊝((⊝Δ) ⊠ C) = (Δ ⊠ (xi ⊠ xj)) ⊞ (Δ ⊠ (xi ⊠ xj)) := by
        rw [neg_mul, neg_neg, left_distrib Δ]
      rw [mul_sub (⊝Δ) B C]
      unfold sub
      rw [← add_assoc ((e ⊞ Δ) ⊠ B) ((⊝Δ) ⊠ B) (⊝((⊝Δ) ⊠ C)),
          ← right_distrib (e ⊞ Δ) (⊝Δ) B, add_assoc e Δ (⊝Δ), add_neg, add_zero, hDC]
    change z ≼ (e ⊠ B) ⊞ ((Δ ⊠ (xi ⊠ xj)) ⊞ (Δ ⊠ (xi ⊠ xj)))
    rw [heq]
    have hsqm : B ⊟ C = inv (di ⊠ dj) ⊠ (((dj ⊠ xi) ⊟ (di ⊠ xj)) ⊠ ((dj ⊠ xi) ⊟ (di ⊠ xj))) := hsq_minus
    rw [hsqm]
    exact add_nonneg (mul_nonneg hlo hbase_nonneg)
                     (mul_nonneg hnegΔ (mul_nonneg hinv_pos.1 (sq_nonneg _)))

/-- If `0 ≤ A` and `s^2 ≤ A^2`, then `0 ≤ A + s` (zero square roots). -/
theorem add_nonneg_of_sq_le_sq {A s : K} (hA : z ≼ A) (hsq : s ⊠ s ≼ A ⊠ A) :
    z ≼ A ⊞ s := by
  have hdiff : z ≼ (A ⊟ s) ⊠ (A ⊞ s) := by
    have hfac : (A ⊟ s) ⊠ (A ⊞ s) = (A ⊠ A) ⊟ (s ⊠ s) := by
      unfold sub
      rw [right_distrib, left_distrib, left_distrib, neg_mul, neg_mul, mul_comm s A,
          add_assoc (A ⊠ A), ← add_assoc (A ⊠ s) (⊝(A ⊠ s)), add_neg, zero_add]
    rw [hfac]
    exact sub_nonneg_of_le hsq
  cases le_total z (A ⊞ s) with
  | inl h => exact h
  | inr hle =>
    -- If A + s ≤ 0 and A + s ≠ 0, then s < -A ≤ 0 ≤ A, so A - s > 0, giving (A - s)(A + s) < 0!
    by_cases heq : A ⊞ s = z
    · rw [heq]; exact le_refl z
    · exfalso
      have hneg : A ⊞ s ≺ z := ⟨hle, heq⟩
      have hAs : z ≺ A ⊟ s := by
        -- A - s = 2A - (A + s) ≥ -(A + s) > 0
        have h2A : z ≼ A ⊞ A := add_nonneg hA hA
        have hpos : z ≺ ⊝(A ⊞ s) := by
          have h1 := add_lt_add_right (⊝(A ⊞ s)) hneg
          rw [add_neg, zero_add] at h1
          exact h1
        have hrel : (A ⊞ A) ⊞ (⊝(A ⊞ s)) = A ⊟ s := by
          rw [neg_add_rev, add_assoc A A, ← add_assoc A (⊝A), add_neg, zero_add]; rfl
        rw [← hrel]
        exact add_pos_of_nonneg_of_pos h2A hpos
      have hprod_neg : (A ⊟ s) ⊠ (A ⊞ s) ≺ z := by
        have h1 := mul_lt_mul_of_pos_left hAs hneg
        rw [mul_zero] at h1
        exact h1
      exact not_le_of_lt hprod_neg hdiff

/-- Double-sum Cauchy-Schwarz over `Fin n × Fin n`:
    `(∑_i ∑_j a_{i,j} b_{i,j})^2 ≤ (∑_i ∑_j a_{i,j}^2)(∑_i ∑_j b_{i,j}^2)`. -/
theorem cauchy_schwarz_mat {n : Nat} (a b : Fin n → Fin n → K) :
    let s := sumFin (fun i => sumFin (fun j => a i j ⊠ b i j))
    let sa := sumFin (fun i => sumFin (fun j => a i j ⊠ a i j))
    let sb := sumFin (fun i => sumFin (fun j => b i j ⊠ b i j))
    s ⊠ s ≼ sa ⊠ sb := by
  intro s sa sb
  -- Map Fin n × Fin n bijectively to Fin (n * n) using div/mod!
  let enc : Fin n → Fin n → Fin (n * n) := fun i j =>
    ⟨i.val * n + j.val, by
      have h1 : i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      have h2 : i.val * n + n = (i.val + 1) * n := by rw [Nat.succ_mul]
      have h3 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
      omega⟩
  -- Or simpler: direct induction on m for `Fin m → Fin n → K`!
  -- Actually let's prove for arbitrary `m n` by induction on `m` (zero div/mod needed!)
  have hgen : ∀ (m : Nat) (u v : Fin m → Fin n → K),
      (sumFin (fun i => sumFin (fun j => u i j ⊠ v i j))) ⊠
      (sumFin (fun i => sumFin (fun j => u i j ⊠ v i j))) ≼
      (sumFin (fun i => sumFin (fun j => u i j ⊠ u i j))) ⊠
      (sumFin (fun i => sumFin (fun j => v i j ⊠ v i j))) := by
    intro m u v
    -- Direct 2D Lagrange identity: 0 ≤ ∑_{i,j} ∑_{p,q} (u_{ij} v_{pq} - u_{pq} v_{ij})^2
    -- = 2 (∑ u^2)(∑ v^2) - 2 (∑ u v)^2!
    let S := sumFin (fun i => sumFin (fun j => u i j ⊠ v i j))
    let U := sumFin (fun i => sumFin (fun j => u i j ⊠ u i j))
    let V := sumFin (fun i => sumFin (fun j => v i j ⊠ v i j))
    have hnonneg : z ≼ sumFin (fun i => sumFin (fun j => sumFin (fun p => sumFin (fun q =>
        ((u i j ⊠ v p q) ⊟ (u p q ⊠ v i j)) ⊠ ((u i j ⊠ v p q) ⊟ (u p q ⊠ v i j)))))) :=
      sumFin_nonneg (fun _ => sumFin_nonneg (fun _ => sumFin_nonneg (fun _ => sumFin_nonneg (fun _ => sq_nonneg _))))
    have hexpand : ∀ i p : Fin m, ∀ j q : Fin n,
        ((u i j ⊠ v p q) ⊟ (u p q ⊠ v i j)) ⊠ ((u i j ⊠ v p q) ⊟ (u p q ⊠ v i j)) =
        (((u i j ⊠ u i j) ⊠ (v p q ⊠ v p q)) ⊞ ((u p q ⊠ u p q) ⊠ (v i j ⊠ v i j))) ⊟
        (((u i j ⊠ v i j) ⊠ (u p q ⊠ v p q)) ⊞ ((u i j ⊠ v i j) ⊠ (u p q ⊠ v p q))) := by
      intro i p j q
      have hsq : ∀ x y : K, (x ⊟ y) ⊠ (x ⊟ y) = ((x ⊠ x) ⊞ (y ⊠ y)) ⊟ ((x ⊠ y) ⊞ (x ⊠ y)) := by
        intro x y
        unfold sub
        rw [right_distrib, left_distrib, left_distrib, mul_neg, neg_mul, neg_mul_neg,
            mul_comm y x, neg_add_rev]
        rw [add_assoc (x ⊠ x), ← add_assoc (⊝(x ⊠ y)) (⊝(x ⊠ y)) (y ⊠ y),
            add_comm (⊝(x ⊠ y) ⊞ ⊝(x ⊠ y)) (y ⊠ y), ← add_assoc]
      have h1 : (u i j ⊠ v p q) ⊠ (u i j ⊠ v p q) = (u i j ⊠ u i j) ⊠ (v p q ⊠ v p q) := by
        rw [mul_assoc, ← mul_assoc (v p q) (u i j), mul_comm (v p q) (u i j),
            mul_assoc (u i j) (v p q), ← mul_assoc]
      have h2 : (u p q ⊠ v i j) ⊠ (u p q ⊠ v i j) = (u p q ⊠ u p q) ⊠ (v i j ⊠ v i j) := by
        rw [mul_assoc, ← mul_assoc (v i j) (u p q), mul_comm (v i j) (u p q),
            mul_assoc (u p q) (v i j), ← mul_assoc]
      have h3 : (u i j ⊠ v p q) ⊠ (u p q ⊠ v i j) = (u i j ⊠ v i j) ⊠ (u p q ⊠ v p q) := by
        rw [mul_assoc, ← mul_assoc (v p q) (u p q), mul_comm (v p q) (u p q),
            mul_assoc (u p q) (v p q), mul_comm (v p q) (v i j), ← mul_assoc (u p q),
            mul_comm (u p q) (v i j), mul_assoc (v i j) (u p q), ← mul_assoc]
      rw [hsq (u i j ⊠ v p q) (u p q ⊠ v i j), h1, h2, h3]
    have hfactor : ∀ (f g : Fin m → Fin n → K),
        sumFin (fun i => sumFin (fun j => sumFin (fun p => sumFin (fun q => f i j ⊠ g p q)))) =
        sumFin (fun i => sumFin (fun j => f i j)) ⊠ sumFin (fun p => sumFin (fun q => g p q)) := by
      intro f g
      rw [sumFin_congr (fun i => sumFin_congr (fun j => by
        rw [sumFin_congr (fun p => sumFin_mul_left (f i j) (fun q => g p q)),
            sumFin_mul_left (f i j)]))]
      rw [sumFin_congr (fun i => sumFin_mul_right (fun j => f i j) _), sumFin_mul_right]
    have hfactor_rev : ∀ (f g : Fin m → Fin n → K),
        sumFin (fun i => sumFin (fun j => sumFin (fun p => sumFin (fun q => f p q ⊠ g i j)))) =
        sumFin (fun p => sumFin (fun q => f p q)) ⊠ sumFin (fun i => sumFin (fun j => g i j)) := by
      intro f g
      rw [sumFin_congr (fun i => sumFin_congr (fun j => sumFin_congr (fun p =>
        sumFin_congr (fun q => mul_comm (f p q) (g i j)))))]
      rw [hfactor g f, mul_comm]
    have hsum :
        sumFin (fun i => sumFin (fun j => sumFin (fun p => sumFin (fun q =>
          ((u i j ⊠ v p q) ⊟ (u p q ⊠ v i j)) ⊠ ((u i j ⊠ v p q) ⊟ (u p q ⊠ v i j)))))) =
        ((U ⊠ V) ⊞ (U ⊠ V)) ⊟ ((S ⊠ S) ⊞ (S ⊠ S)) := by
      rw [sumFin_congr (fun i => sumFin_congr (fun j => sumFin_congr (fun p =>
        sumFin_congr (fun q => hexpand i p j q))))]
      rw [sumFin_congr (fun i => sumFin_congr (fun j => sumFin_congr (fun p => sumFin_sub _ _))),
          sumFin_congr (fun i => sumFin_congr (fun j => sumFin_sub _ _)),
          sumFin_congr (fun i => sumFin_sub _ _), sumFin_sub]
      rw [sumFin_congr (fun i => sumFin_congr (fun j => sumFin_congr (fun p => sumFin_add _ _))),
          sumFin_congr (fun i => sumFin_congr (fun j => sumFin_add _ _)),
          sumFin_congr (fun i => sumFin_add _ _), sumFin_add]
      rw [sumFin_congr (fun i => sumFin_congr (fun j => sumFin_congr (fun p => sumFin_add _ _))),
          sumFin_congr (fun i => sumFin_congr (fun j => sumFin_add _ _)),
          sumFin_congr (fun i => sumFin_add _ _), sumFin_add]
      rw [hfactor (fun i j => u i j ⊠ u i j) (fun p q => v p q ⊠ v p q),
          hfactor_rev (fun p q => u p q ⊠ u p q) (fun i j => v i j ⊠ v i j),
          hfactor (fun i j => u i j ⊠ v i j) (fun p q => u p q ⊠ v p q)]
    rw [hsum] at hnonneg
    have h2le : (S ⊠ S) ⊞ (S ⊠ S) ≼ (U ⊠ V) ⊞ (U ⊠ V) := le_of_sub_nonneg hnonneg
    have htwo : (z : K) ≺ (o ⊞ o) := add_pos zero_lt_one zero_lt_one
    apply le_of_mul_le_mul_left htwo
    rw [right_distrib, one_mul, right_distrib, one_mul]
    exact h2le
  exact hgen n a b

/-- Main comparison lemma for D-scaled Gershgorin/Rump padding:
    `quadForm H x ≤ quadForm M x` for every symmetric `M ∈ [M_lo, M_hi]`. -/
theorem quadForm_ge_of_d_scaled {n : Nat}
    (Msnap H M : Fin n → Fin n → K) (e : Fin n → Fin n → K)
    (d r : Fin n → K)
    (hSymM : IsSymMat M) (hSymSnap : IsSymMat Msnap) (hSymE : IsSymMat e)
    (hDiagSnap : ∀ i, Msnap i i ≼ M i i)
    (hOffLo : ∀ i j, i ≠ j → z ≼ e i j ⊞ (M i j ⊟ Msnap i j))
    (hOffHi : ∀ i j, i ≠ j → z ≼ e i j ⊟ (M i j ⊟ Msnap i j))
    (hEDiag : ∀ i, e i i = z)
    (hdPos : ∀ i, z ≺ d i)
    (hPad : ∀ i, sumFin (fun j => e i j ⊠ d j) ≼ r i ⊠ d i)
    (hHdiag : ∀ i, H i i = Msnap i i ⊟ r i)
    (hHoff : ∀ i j, i ≠ j → H i j = Msnap i j)
    (x : Fin n → K) :
    quadForm H x ≼ quadForm M x := by
  let Δ : Fin n → Fin n → K := fun i j => if i = j then z else M i j ⊟ Msnap i j
  have hSymΔ : IsSymMat Δ := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [Δ, hij, hji, hSymM i j, hSymSnap i j]
  -- 1. Entrywise split: M i j - H i j = (if i = j then (M i i - Msnap i i) + r i else Δ i j)
  have hdiff_ge :
      sumFin (fun i => r i ⊠ (x i ⊠ x i)) ⊞ quadForm Δ x ≼ quadForm M x ⊟ quadForm H x := by
    unfold quadForm
    rw [← sumFin_add, ← sumFin_sub]
    apply sumFin_le_sumFin; intro i
    rw [← sumFin_sub]
    have hterm : ∀ j : Fin n,
        (if j = i then r i ⊠ (x i ⊠ x i) else z) ⊞ (x i ⊠ (Δ i j ⊠ x j)) ≼
        (x i ⊠ (M i j ⊠ x j)) ⊟ (x i ⊠ (H i j ⊠ x j)) := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, Δ, zero_mul, mul_zero, add_zero]
        rw [← mul_sub, ← sub_mul, hHdiag j]
        have hsub : M j j ⊟ (Msnap j j ⊟ r j) = (M j j ⊟ Msnap j j) ⊞ r j := by
          unfold sub
          rw [neg_add_rev, neg_neg, add_assoc]
        rw [hsub, right_distrib, left_distrib]
        have h1 : x j ⊠ ((M j j ⊟ Msnap j j) ⊠ x j) = (M j j ⊟ Msnap j j) ⊠ (x j ⊠ x j) := by
          rw [← mul_assoc, mul_comm (x j), mul_assoc]
        have h2 : x j ⊠ (r j ⊠ x j) = r j ⊠ (x j ⊠ x j) := by
          rw [← mul_assoc, mul_comm (x j), mul_assoc]
        rw [h1, h2]
        have hge0 : z ≼ (M j j ⊟ Msnap j j) ⊠ (x j ⊠ x j) :=
          mul_nonneg (sub_nonneg_of_le (hDiagSnap j)) (sq_nonneg _)
        have h3 := add_le_add_right (r j ⊠ (x j ⊠ x j)) hge0
        rw [zero_add] at h3
        exact h3
      · have hij : i ≠ j := Ne.symm hji
        simp only [hji, ↓reduceIte, zero_add, Δ, hij]
        rw [← mul_sub, ← sub_mul, hHoff i j hij]
        exact le_refl _
    have hsum_le := sumFin_le_sumFin hterm
    rw [sumFin_add, sumFin_single i (r i ⊠ (x i ⊠ x i))] at hsum_le
    exact hsum_le
  -- 2. r_i ≥ ∑_j e_{i,j} * (d_j / d_i)
  have hr_ge : sumFin (fun i => sumFin (fun j => e i j ⊠ ((d j ⊘ d i) ⊠ (x i ⊠ x i)))) ≼
               sumFin (fun i => r i ⊠ (x i ⊠ x i)) := by
    apply sumFin_le_sumFin; intro i
    have hdi := hdPos i
    have hinv_le : sumFin (fun j => e i j ⊠ (d j ⊘ d i)) ≼ r i := by
      apply le_of_mul_le_mul_left hdi
      rw [← sumFin_mul_left, mul_comm (d i) (r i)]
      have hcongr : ∀ j : Fin n, d i ⊠ (e i j ⊠ (d j ⊘ d i)) = e i j ⊠ d j := by
        intro j
        rw [← mul_assoc, mul_comm (d i) (e i j), mul_assoc, mul_div_cancel (Ne.symm hdi.2)]
      rw [sumFin_congr hcongr]
      exact hPad i
    have hmul := mul_le_mul_of_nonneg_right (sq_nonneg (x i)) hinv_le
    rw [← sumFin_mul_right] at hmul
    rw [sumFin_congr (fun j => (mul_assoc (e i j) (d j ⊘ d i) (x i ⊠ x i)).symm)]
    exact hmul
  -- 3. Combine: 0 ≤ 2 * (∑_{i,j} e_{ij} (d_j/d_i) x_i^2 + quadForm Δ x)
  have hdouble_nonneg :
      z ≼ (sumFin (fun i => sumFin (fun j => e i j ⊠ ((d j ⊘ d i) ⊠ (x i ⊠ x i)))) ⊞ quadForm Δ x) ⊞
          (sumFin (fun i => sumFin (fun j => e i j ⊠ ((d j ⊘ d i) ⊠ (x i ⊠ x i)))) ⊞ quadForm Δ x) := by
    let A := sumFin (fun i => sumFin (fun j => e i j ⊠ ((d j ⊘ d i) ⊠ (x i ⊠ x i))))
    have hA_swap : A = sumFin (fun i => sumFin (fun j => e i j ⊠ ((d i ⊘ d j) ⊠ (x j ⊠ x j)))) := by
      unfold A
      rw [sumFin_swap]
      apply sumFin_congr; intro i; apply sumFin_congr; intro j
      rw [hSymE j i]
    have hQ_rew : quadForm Δ x = sumFin (fun i => sumFin (fun j => Δ i j ⊠ (x i ⊠ x j))) := by
      unfold quadForm
      apply sumFin_congr; intro i; apply sumFin_congr; intro j
      rw [← mul_assoc, mul_comm (x i) (Δ i j), mul_assoc]
    have hcomb :
        (A ⊞ quadForm Δ x) ⊞ (A ⊞ quadForm Δ x) =
        sumFin (fun i => sumFin (fun j =>
          (e i j ⊠ ((d j ⊘ d i) ⊠ (x i ⊠ x i) ⊞ (d i ⊘ d j) ⊠ (x j ⊠ x j))) ⊞
          ((Δ i j ⊠ (x i ⊠ x j)) ⊞ (Δ i j ⊠ (x i ⊠ x j))))) := by
      have hrearr : (A ⊞ quadForm Δ x) ⊞ (A ⊞ quadForm Δ x) =
                    (A ⊞ A) ⊞ (quadForm Δ x ⊞ quadForm Δ x) := by
        rw [add_assoc A, ← add_assoc (quadForm Δ x) A, add_comm (quadForm Δ x) A,
            add_assoc A (quadForm Δ x), ← add_assoc A A]
      rw [hrearr]
      conv => lhs; lhs; rhs; rw [hA_swap]
      rw [hQ_rew]
      rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro i
      rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro j
      rw [left_distrib (e i j)]
    rw [hcomb]
    apply sumFin_nonneg; intro i; apply sumFin_nonneg; intro j
    by_cases hij : i = j
    · subst hij
      have h1 : Δ i i = z := by simp [Δ]
      rw [hEDiag i, h1, zero_mul, zero_mul, add_zero, add_zero]
      exact le_refl z
    · exact d_scaled_pair_nonneg (d i) (d j) (e i j) (Δ i j) (x i) (x j)
        (hdPos i) (hdPos j)
        (by simp [Δ, hij]; exact hOffLo i j hij)
        (by simp [Δ, hij]; exact hOffHi i j hij)
  have htwo : (z : K) ≺ (o ⊞ o) := add_pos zero_lt_one zero_lt_one
  have hcore_nonneg :
      z ≼ sumFin (fun i => sumFin (fun j => e i j ⊠ ((d j ⊘ d i) ⊠ (x i ⊠ x i)))) ⊞ quadForm Δ x := by
    apply le_of_mul_le_mul_left htwo
    rw [mul_zero, right_distrib, one_mul]
    exact hdouble_nonneg
  have hstep1 := add_le_add_right (quadForm Δ x) hr_ge
  have hfinal := le_trans hcore_nonneg (le_trans hstep1 hdiff_ge)
  exact le_of_sub_nonneg hfinal

/-- Main comparison lemma for Frobenius padding:
    `quadForm H x ≤ quadForm M x` for every symmetric `M ∈ [M_lo, M_hi]`. -/
theorem quadForm_ge_of_frobenius {n : Nat}
    (Msnap H M : Fin n → Fin n → K) (e : Fin n → Fin n → K)
    (δ : K)
    (hDiagSnap : ∀ i, Msnap i i ≼ M i i)
    (hOffLo : ∀ i j, i ≠ j → z ≼ e i j ⊞ (M i j ⊟ Msnap i j))
    (hOffHi : ∀ i j, i ≠ j → z ≼ e i j ⊟ (M i j ⊟ Msnap i j))
    (hEDiag : ∀ i, e i i = z)
    (hδNonneg : z ≼ δ)
    (hFrob : sumFin (fun i => sumFin (fun j => e i j ⊠ e i j)) ≼ δ ⊠ δ)
    (hHdiag : ∀ i, H i i = Msnap i i ⊟ δ)
    (hHoff : ∀ i j, i ≠ j → H i j = Msnap i j)
    (x : Fin n → K) :
    quadForm H x ≼ quadForm M x := by
  let Δ : Fin n → Fin n → K := fun i j => if i = j then z else M i j ⊟ Msnap i j
  let N := sumFin (fun i => x i ⊠ x i)
  have hN : z ≼ N := sumFin_nonneg (fun i => sq_nonneg (x i))
  -- 1. δ * N + quadForm Δ x ≤ quadForm M x - quadForm H x
  have hdiff_ge : (δ ⊠ N) ⊞ quadForm Δ x ≼ quadForm M x ⊟ quadForm H x := by
    unfold quadForm N
    rw [← sumFin_mul_left, ← sumFin_add, ← sumFin_sub]
    apply sumFin_le_sumFin; intro i
    rw [← sumFin_sub]
    have hterm : ∀ j : Fin n,
        (if j = i then δ ⊠ (x i ⊠ x i) else z) ⊞ (x i ⊠ (Δ i j ⊠ x j)) ≼
        (x i ⊠ (M i j ⊠ x j)) ⊟ (x i ⊠ (H i j ⊠ x j)) := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, Δ, zero_mul, mul_zero, add_zero]
        rw [← mul_sub, ← sub_mul, hHdiag j]
        have hsub : M j j ⊟ (Msnap j j ⊟ δ) = (M j j ⊟ Msnap j j) ⊞ δ := by
          unfold sub; rw [neg_add_rev, neg_neg, add_assoc]
        rw [hsub, right_distrib, left_distrib]
        have h1 : x j ⊠ ((M j j ⊟ Msnap j j) ⊠ x j) = (M j j ⊟ Msnap j j) ⊠ (x j ⊠ x j) := by
          rw [← mul_assoc, mul_comm (x j), mul_assoc]
        have h2 : x j ⊠ (δ ⊠ x j) = δ ⊠ (x j ⊠ x j) := by
          rw [← mul_assoc, mul_comm (x j), mul_assoc]
        rw [h1, h2]
        have hge0 : z ≼ (M j j ⊟ Msnap j j) ⊠ (x j ⊠ x j) :=
          mul_nonneg (sub_nonneg_of_le (hDiagSnap j)) (sq_nonneg _)
        have h3 := add_le_add_right (δ ⊠ (x j ⊠ x j)) hge0
        rw [zero_add] at h3
        exact h3
      · have hij : i ≠ j := Ne.symm hji
        simp only [hji, ↓reduceIte, zero_add, Δ, hij]
        rw [← mul_sub, ← sub_mul, hHoff i j hij]
        exact le_refl _
    have hsum_le := sumFin_le_sumFin hterm
    rw [sumFin_add, sumFin_single i (δ ⊠ (x i ⊠ x i))] at hsum_le
    exact hsum_le
  -- 2. (quadForm Δ x)^2 ≤ (∑_{i,j} Δ_{ij}^2) * N^2 ≤ (∑_{i,j} e_{ij}^2) * N^2 ≤ (δ * N)^2
  have hsq_le : quadForm Δ x ⊠ quadForm Δ x ≼ (δ ⊠ N) ⊠ (δ ⊠ N) := by
    have hQ_rew : quadForm Δ x = sumFin (fun i => sumFin (fun j => Δ i j ⊠ (x i ⊠ x j))) := by
      unfold quadForm
      apply sumFin_congr; intro i; apply sumFin_congr; intro j
      rw [← mul_assoc, mul_comm (x i) (Δ i j), mul_assoc]
    rw [hQ_rew]
    have hcs := cauchy_schwarz_mat Δ (fun i j => x i ⊠ x j)
    have hxx : sumFin (fun i => sumFin (fun j => (x i ⊠ x j) ⊠ (x i ⊠ x j))) = N ⊠ N := by
      have h1 : ∀ i j : Fin n, (x i ⊠ x j) ⊠ (x i ⊠ x j) = (x i ⊠ x i) ⊠ (x j ⊠ x j) := by
        intro i j
        rw [mul_assoc, ← mul_assoc (x j) (x i), mul_comm (x j) (x i),
            mul_assoc (x i) (x j), ← mul_assoc]
      rw [sumFin_congr (fun i => sumFin_congr (fun j => h1 i j))]
      rw [sumFin_congr (fun i => sumFin_mul_left (x i ⊠ x i) (fun j => x j ⊠ x j)),
          sumFin_mul_right]
    have hΔe : sumFin (fun i => sumFin (fun j => Δ i j ⊠ Δ i j)) ≼
               sumFin (fun i => sumFin (fun j => e i j ⊠ e i j)) := by
      apply sumFin_le_sumFin; intro i; apply sumFin_le_sumFin; intro j
      by_cases hij : i = j
      · subst hij; simp [Δ, hEDiag i]; exact le_refl _
      · -- (e - Δ)(e + Δ) = e^2 - Δ^2 ≥ 0
        have h1 : z ≼ (e i j ⊟ Δ i j) ⊠ (e i j ⊞ Δ i j) := by
          simp only [Δ, hij, ↓reduceIte]
          exact mul_nonneg (hOffHi i j hij) (hOffLo i j hij)
        have hfac : (e i j ⊟ Δ i j) ⊠ (e i j ⊞ Δ i j) = (e i j ⊠ e i j) ⊟ (Δ i j ⊠ Δ i j) := by
          unfold sub
          rw [right_distrib, left_distrib, left_distrib, neg_mul, neg_mul, mul_comm (Δ i j) (e i j),
              add_assoc (e i j ⊠ e i j), ← add_assoc (e i j ⊠ Δ i j) (⊝(e i j ⊠ Δ i j)), add_neg, zero_add]
        rw [hfac] at h1
        exact le_of_sub_nonneg h1
    rw [hxx] at hcs
    have hNN : z ≼ N ⊠ N := sq_nonneg N
    have hstep : sumFin (fun i => sumFin (fun j => Δ i j ⊠ Δ i j)) ⊠ (N ⊠ N) ≼ (δ ⊠ δ) ⊠ (N ⊠ N) :=
      mul_le_mul_of_nonneg_right hNN (le_trans hΔe hFrob)
    have hrhs : (δ ⊠ δ) ⊠ (N ⊠ N) = (δ ⊠ N) ⊠ (δ ⊠ N) := by
      rw [mul_assoc, ← mul_assoc δ N N, mul_comm δ N, mul_assoc N δ N, mul_comm N δ, ← mul_assoc]
    rw [hrhs] at hstep
    exact le_trans hcs hstep
  have hcore : z ≼ (δ ⊠ N) ⊞ quadForm Δ x :=
    add_nonneg_of_sq_le_sq (mul_nonneg hδNonneg hN) hsq_le
  exact le_of_sub_nonneg (le_trans hcore hdiff_ge)

end IntervalSDPTheory

/-! ## `FacetEx-IntervalSDP-Cert-v1` Structure & Pure-Kernel Soundness -/

inductive IntervalPadMode where
  | dScaled (scalingD : List Q) (diagPad : List Q) (rowSumW : Option (List SumWitness) := none)
  | frobenius (delta : Q) (errSqSum : Q) (errSqW : SumWitness := SumWitness.direct)
  deriving Repr, DecidableEq

structure IntervalSDPCert where
  n        : Nat
  strictPD : Bool
  Msnap    : List (List Q)
  pad      : IntervalPadMode
  Hmat     : List (List Q)
  Hldl     : LDLCert
  deriving Repr, DecidableEq

namespace IntervalSDPCert

def offErrQ (Mlo Mhi Msnap : List (List Q)) (i j : Nat) : Q :=
  if i == j then Q.zero
  else Q.max (Q.sub (matGetQ Mhi i j) (matGetQ Msnap i j))
             (Q.sub (matGetQ Msnap i j) (matGetQ Mlo i j))

def getRowW (opt : Option (List SumWitness)) (i : Nat) : SumWitness :=
  match opt with
  | none => SumWitness.direct
  | some xs =>
    match xs[i]? with
    | none => SumWitness.direct
    | some sw => sw

def checkPad (n : Nat) (Mlo Mhi Msnap Hmat : List (List Q)) : IntervalPadMode → Bool
  | IntervalPadMode.dScaled scalingD diagPad rowW =>
    allFin n (fun i =>
      let di := listGetQ scalingD i.val
      let ri := listGetQ diagPad i.val
      Q.posb di &&
      Q.nonnegb ri &&
      Q.eqb (matGetQ Hmat i.val i.val) (Q.sub (matGetQ Msnap i.val i.val) ri) &&
      allFin n (fun j =>
        if i.val == j.val then true
        else Q.eqb (matGetQ Hmat i.val j.val) (matGetQ Msnap i.val j.val)) &&
      -- Check ∑_j offErr(i, j) * d_j ≤ r_i * d_i
      -- If rowW is none, use direct sum; else check sum == target ≤ r_i * d_i
      let terms := finList n (fun j => Q.mul (offErrQ Mlo Mhi Msnap i.val j.val) (listGetQ scalingD j.val))
      match getRowW rowW i.val with
      | SumWitness.direct => Q.leb (sumListQRaw terms) (Q.mul ri di)
      | SumWitness.steps acc =>
        match acc.getLast? with
        | none => false
        | some sLast => checkSumSteps terms acc sLast && Q.leb sLast (Q.mul ri di))
  | IntervalPadMode.frobenius delta errSqSum errSqW =>
    Q.nonnegb delta &&
    allFin n (fun i =>
      Q.eqb (matGetQ Hmat i.val i.val) (Q.sub (matGetQ Msnap i.val i.val) delta) &&
      allFin n (fun j =>
        if i.val == j.val then true
        else Q.eqb (matGetQ Hmat i.val j.val) (matGetQ Msnap i.val j.val))) &&
    let sqTerms := (finList n (fun i => finList n (fun j =>
      let e := offErrQ Mlo Mhi Msnap i.val j.val
      Q.mul e e))).flatten
    checkSumWith sqTerms errSqSum errSqW &&
    Q.leb errSqSum (Q.mul delta delta)

def checkIntervalBase (Mlo Mhi : List (List Q)) (cert : IntervalSDPCert) : Bool :=
  let n := cert.n
  LDLCert.checkSymMatQ n Mlo &&
  LDLCert.checkSymMatQ n Mhi &&
  LDLCert.checkSymMatQ n cert.Msnap &&
  allFin n (fun i =>
    Q.leb (matGetQ cert.Msnap i.val i.val) (matGetQ Mlo i.val i.val) &&
    allFin n (fun j => Q.leb (matGetQ Mlo i.val j.val) (matGetQ Mhi i.val j.val))) &&
  checkPad n Mlo Mhi cert.Msnap cert.Hmat cert.pad

def checkIntervalPD (Mlo Mhi : List (List Q)) (cert : IntervalSDPCert) : Bool :=
  cert.strictPD &&
  checkIntervalBase Mlo Mhi cert &&
  LDLCert.checkPD cert.n cert.Hmat cert.Hldl

def checkIntervalPSD (Mlo Mhi : List (List Q)) (cert : IntervalSDPCert) : Bool :=
  checkIntervalBase Mlo Mhi cert &&
  LDLCert.checkPSD cert.n cert.Hmat cert.Hldl

theorem checkIntervalBase_quadForm_ge {K : Type u} [OrderedField K]
    (Mlo Mhi : List (List Q)) (cert : IntervalSDPCert)
    (h : checkIntervalBase Mlo Mhi cert = true)
    (M : Fin cert.n → Fin cert.n → K)
    (hSymM : IsSymMat M) (hBox : InIntervalBox Mlo Mhi M)
    (x : Fin cert.n → K) :
    quadForm (matOfListQ cert.n cert.Hmat) x ≼ quadForm M x := by
  unfold checkIntervalBase at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hSymLo, hSymHi⟩, hSymSnap⟩, hBounds⟩, hPad⟩
  let MsnapK : Fin cert.n → Fin cert.n → K := matOfListQ cert.n cert.Msnap
  let HK : Fin cert.n → Fin cert.n → K := matOfListQ cert.n cert.Hmat
  let eK : Fin cert.n → Fin cert.n → K := fun i j => ofQ (offErrQ Mlo Mhi cert.Msnap i.val j.val)
  have hSymSnapK : IsSymMat MsnapK := LDLCert.checkSymMatQ_sound hSymSnap
  have hSymEK : IsSymMat eK := by
    intro i j
    unfold eK offErrQ
    by_cases hij : i.val = j.val
    · rw [hij]
    · have hji : j.val ≠ i.val := Ne.symm hij
      have b1 : (i.val == j.val) = false := beq_false_of_ne hij
      have b2 : (j.val == i.val) = false := beq_false_of_ne hji
      simp only [b1, b2, Bool.false_eq_true, ↓reduceIte]
      have hlo : ofQ (K := K) (matGetQ Mlo i.val j.val) = ofQ (matGetQ Mlo j.val i.val) :=
        LDLCert.checkSymMatQ_sound hSymLo i j
      have hhi : ofQ (K := K) (matGetQ Mhi i.val j.val) = ofQ (matGetQ Mhi j.val i.val) :=
        LDLCert.checkSymMatQ_sound hSymHi i j
      have hsn : ofQ (K := K) (matGetQ cert.Msnap i.val j.val) = ofQ (matGetQ cert.Msnap j.val i.val) :=
        hSymSnapK i j
      -- Both maxes agree in K because their operands agree in K!
      have hmax_congr : ∀ a b a' b' : Q,
          ofQ (K := K) a = ofQ a' → ofQ (K := K) b = ofQ b' →
          ofQ (K := K) (Q.max a b) = ofQ (Q.max a' b') := by
        intro a b a' b' ha hb
        apply le_antisymm
        · cases hc : Q.leb a b
          · have : Q.max a b = a := by simp [Q.max, hc]
            rw [this, ha]; exact ofQ_le_max_left a' b'
          · have : Q.max a b = b := by simp [Q.max, hc]
            rw [this, hb]; exact ofQ_le_max_right a' b'
        · cases hc : Q.leb a' b'
          · have : Q.max a' b' = a' := by simp [Q.max, hc]
            rw [this, ← ha]; exact ofQ_le_max_left a b
          · have : Q.max a' b' = b' := by simp [Q.max, hc]
            rw [this, ← hb]; exact ofQ_le_max_right a b
      exact hmax_congr _ _ _ _ (by rw [ofQ_sub, ofQ_sub, hhi, hsn]) (by rw [ofQ_sub, ofQ_sub, hsn, hlo])
  have hDiagSnap : ∀ i : Fin cert.n, MsnapK i i ≼ M i i := by
    intro i
    have hi := allFin_sound hBounds i
    simp only [Bool.and_eq_true] at hi
    exact le_trans (ofQ_le_of_leb hi.1) (hBox i i).1
  have hOffLo : ∀ i j : Fin cert.n, i ≠ j → z ≼ eK i j ⊞ (M i j ⊟ MsnapK i j) := by
    intro i j hij
    have hval : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    have hb : (i.val == j.val) = false := beq_false_of_ne hval
    have hge : ofQ (K := K) (Q.sub (matGetQ cert.Msnap i.val j.val) (matGetQ Mlo i.val j.val)) ≼ eK i j := by
      unfold eK offErrQ; simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ofQ_le_max_right _ _
    rw [ofQ_sub] at hge
    have hMlo : MsnapK i j ⊟ M i j ≼ MsnapK i j ⊟ ofQ (matGetQ Mlo i.val j.val) :=
      add_le_add_left (MsnapK i j) (neg_le_neg (hBox i j).1)
    have h1 := le_trans hMlo hge
    have h2 := sub_nonneg_of_le h1
    -- e - (Msnap - M) = e + (M - Msnap)
    have hrew : eK i j ⊟ (MsnapK i j ⊟ M i j) = eK i j ⊞ (M i j ⊟ MsnapK i j) := by
      unfold sub; rw [neg_add_rev, neg_neg, add_comm (⊝MsnapK i j)]
    rw [hrew] at h2
    exact h2
  have hOffHi : ∀ i j : Fin cert.n, i ≠ j → z ≼ eK i j ⊟ (M i j ⊟ MsnapK i j) := by
    intro i j hij
    have hval : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    have hb : (i.val == j.val) = false := beq_false_of_ne hval
    have hge : ofQ (K := K) (Q.sub (matGetQ Mhi i.val j.val) (matGetQ cert.Msnap i.val j.val)) ≼ eK i j := by
      unfold eK offErrQ; simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ofQ_le_max_left _ _
    rw [ofQ_sub] at hge
    have hMhi : M i j ⊟ MsnapK i j ≼ ofQ (matGetQ Mhi i.val j.val) ⊟ MsnapK i j :=
      add_le_add_right (⊝MsnapK i j) (hBox i j).2
    exact sub_nonneg_of_le (le_trans hMhi hge)
  have hEDiag : ∀ i : Fin cert.n, eK i i = z := by
    intro i; unfold eK offErrQ; simp only [beq_self_eq_true, ↓reduceIte]; exact ofQ_zero
  have hmain : ∀ padMode : IntervalPadMode,
      checkPad cert.n Mlo Mhi cert.Msnap cert.Hmat padMode = true →
      quadForm HK x ≼ quadForm M x := by
    intro padMode hPadM
    cases padMode with
    | dScaled scalingD diagPad rowW =>
      unfold checkPad at hPadM
      have hRow := allFin_sound hPadM
      have hdPos : ∀ i : Fin cert.n, z ≺ vecOfListQ (K := K) cert.n scalingD i := by
        intro i
        have hi := hRow i; simp only [Bool.and_eq_true] at hi
        exact ofQ_pos_of_posb hi.1.1.1.1
      have hHdiag : ∀ i : Fin cert.n, HK i i = MsnapK i i ⊟ vecOfListQ (K := K) cert.n diagPad i := by
        intro i
        have hi := hRow i; simp only [Bool.and_eq_true] at hi
        have heq := ofQ_eq_of_eqb (K := K) hi.1.1.2
        rw [ofQ_sub] at heq
        exact heq
      have hHoff : ∀ i j : Fin cert.n, i ≠ j → HK i j = MsnapK i j := by
        intro i j hij
        have hi := hRow i; simp only [Bool.and_eq_true] at hi
        have hj := allFin_sound hi.1.2 j
        have hb : (i.val == j.val) = false := beq_false_of_ne (fun hv => hij (Fin.ext hv))
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hj
        exact ofQ_eq_of_eqb hj
      have hPadIne : ∀ i : Fin cert.n,
          sumFin (fun j => eK i j ⊠ vecOfListQ cert.n scalingD j) ≼
          vecOfListQ cert.n diagPad i ⊠ vecOfListQ cert.n scalingD i := by
        intro i
        have hi := hRow i; simp only [Bool.and_eq_true] at hi
        have hchk := hi.2
        have hsum_eq : sumListQ (K := K) (finList cert.n (fun j =>
            Q.mul (offErrQ Mlo Mhi cert.Msnap i.val j.val) (listGetQ scalingD j.val))) =
            sumFin (fun j => eK i j ⊠ vecOfListQ cert.n scalingD j) := by
          rw [sumListQ_finList]
          apply sumFin_congr; intro j; exact ofQ_mul _ _
        cases hsw : getRowW rowW i.val with
        | direct =>
          rw [hsw] at hchk
          have hle := ofQ_le_of_leb (K := K) hchk
          rw [ofQ_sumListQRaw, hsum_eq, ofQ_mul] at hle
          exact hle
        | steps acc =>
          rw [hsw] at hchk
          dsimp only at hchk
          cases hlast : acc.getLast? with
          | none => simp [hlast] at hchk
          | some sLast =>
            rw [hlast] at hchk
            simp only [Bool.and_eq_true] at hchk
            have hs := checkSumSteps_sound (K := K) _ _ _ hchk.1
            rw [hsum_eq] at hs
            rw [hs]
            have hle := ofQ_le_of_leb (K := K) hchk.2
            rw [ofQ_mul] at hle
            exact hle
      exact quadForm_ge_of_d_scaled MsnapK HK M eK (vecOfListQ cert.n scalingD) (vecOfListQ cert.n diagPad)
        hSymM hSymSnapK hSymEK hDiagSnap hOffLo hOffHi hEDiag hdPos hPadIne hHdiag hHoff x
    | frobenius delta errSqSum errSqW =>
      unfold checkPad at hPadM
      simp only [Bool.and_eq_true] at hPadM
      rcases hPadM with ⟨⟨hδ, hH⟩, ⟨hSqSum, hFrobLe⟩⟩
      have hHdiag : ∀ i : Fin cert.n, HK i i = MsnapK i i ⊟ ofQ delta := by
        intro i
        have hi := allFin_sound hH i; simp only [Bool.and_eq_true] at hi
        have heq := ofQ_eq_of_eqb (K := K) hi.1
        rw [ofQ_sub] at heq; exact heq
      have hHoff : ∀ i j : Fin cert.n, i ≠ j → HK i j = MsnapK i j := by
        intro i j hij
        have hi := allFin_sound hH i; simp only [Bool.and_eq_true] at hi
        have hj := allFin_sound hi.2 j
        have hb : (i.val == j.val) = false := beq_false_of_ne (fun hv => hij (Fin.ext hv))
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hj
        exact ofQ_eq_of_eqb hj
      have hFrobIne : sumFin (fun i => sumFin (fun j => eK i j ⊠ eK i j)) ≼ ofQ delta ⊠ ofQ delta := by
        have hs := checkSumWith_sound (K := K) _ _ _ hSqSum
        rw [PolytopePSDCert.sumListQ_flatten_finList] at hs
        have hrew : sumFin (fun i => sumFin (fun j => ofQ (K := K)
            (Q.mul (offErrQ Mlo Mhi cert.Msnap i.val j.val) (offErrQ Mlo Mhi cert.Msnap i.val j.val)))) =
            sumFin (fun i => sumFin (fun j => eK i j ⊠ eK i j)) :=
          sumFin_congr (fun i => sumFin_congr (fun j => ofQ_mul _ _))
        rw [hrew] at hs
        rw [hs]
        have hle := ofQ_le_of_leb (K := K) hFrobLe
        rw [ofQ_mul] at hle
        exact hle
      exact quadForm_ge_of_frobenius MsnapK HK M eK (ofQ delta)
        hDiagSnap hOffLo hOffHi hEDiag (ofQ_nonneg_of_nonnegb hδ) hFrobIne hHdiag hHoff x
  exact hmain cert.pad hPad

/-- Master Soundness Theorem for `FacetEx-IntervalSDP-Cert-v1` (Strict PD):
    Proves `IsPD M` UNIFORMLY for EVERY symmetric `M ∈ [M_lo, M_hi]` over ANY ordered field `K`! -/
theorem checkIntervalPD_sound {K : Type u} [OrderedField K]
    (Mlo Mhi : List (List Q)) (cert : IntervalSDPCert)
    (h : checkIntervalPD Mlo Mhi cert = true)
    (M : Fin cert.n → Fin cert.n → K)
    (hSym : IsSymMat M) (hBox : InIntervalBox Mlo Mhi M) :
    IsPD M := by
  unfold checkIntervalPD at h
  simp only [Bool.and_eq_true] at h
  have hHpd := (LDLCert.checkPD_sound (K := K) cert.n cert.Hmat cert.Hldl h.2).2
  intro x hx
  exact lt_of_lt_of_le (hHpd x hx) (checkIntervalBase_quadForm_ge Mlo Mhi cert h.1.2 M hSym hBox x)

/-- Master Soundness Theorem for `FacetEx-IntervalSDP-Cert-v1` (PSD):
    Proves `IsPSD M` UNIFORMLY for EVERY symmetric `M ∈ [M_lo, M_hi]` over ANY ordered field `K`! -/
theorem checkIntervalPSD_sound {K : Type u} [OrderedField K]
    (Mlo Mhi : List (List Q)) (cert : IntervalSDPCert)
    (h : checkIntervalPSD Mlo Mhi cert = true)
    (M : Fin cert.n → Fin cert.n → K)
    (hSym : IsSymMat M) (hBox : InIntervalBox Mlo Mhi M) :
    IsPSD M := by
  unfold checkIntervalPSD at h
  simp only [Bool.and_eq_true] at h
  have hHpsd := (LDLCert.checkPSD_sound (K := K) cert.n cert.Hmat cert.Hldl h.2).2
  intro x
  exact le_trans (hHpsd x) (checkIntervalBase_quadForm_ge Mlo Mhi cert h.1 M hSym hBox x)

end IntervalSDPCert
end FacetEx
