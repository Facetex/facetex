/-
FacetExLean/LDL.lean
====================
Zero-square-root pivoted LDL^T PSD & PD soundness theorems, bilinear trace
positivity (`<W, X> >= 0` without spectral theorem), PSD nullspace lemma
(for Pataki/Ramana facial reduction), and pure-kernel `checkLDL` / `checkLDLPD`
reflection checkers supporting optional reduced `LD` & partial-sum witnesses.
-/
import FacetExLean.Algebra

namespace FacetEx
open OF

section MatrixTheory

variable {K : Type u} [OrderedField K]

/-- Symmetry of an `n × n` matrix over `K`. -/
def IsSymMat {n : Nat} (M : Fin n → Fin n → K) : Prop :=
  ∀ i j : Fin n, M i j = M j i

/-- Quadratic form `x^T M x = ∑_i ∑_j x_i M_{i,j} x_j`. -/
def quadForm {n : Nat} (M : Fin n → Fin n → K) (x : Fin n → K) : K :=
  sumFin (fun i => sumFin (fun j => x i ⊠ (M i j ⊠ x j)))

/-- Bilinear form `u^T M v = ∑_i ∑_j u_i M_{i,j} v_j`. -/
def bilinForm {n : Nat} (M : Fin n → Fin n → K) (u v : Fin n → K) : K :=
  sumFin (fun i => sumFin (fun j => u i ⊠ (M i j ⊠ v j)))

/-- Positive semidefinite matrix (`x^T M x ≥ 0` for all `x`). -/
def IsPSD {n : Nat} (M : Fin n → Fin n → K) : Prop :=
  ∀ x : Fin n → K, z ≼ quadForm M x

/-- Strictly positive definite matrix (`x^T M x > 0` for all `x ≠ 0`). -/
def IsPD {n : Nat} (M : Fin n → Fin n → K) : Prop :=
  ∀ x : Fin n → K, (∃ i : Fin n, x i ≠ z) → z ≺ quadForm M x

/-- Frobenius / symmetric matrix inner product `<A, B> = ∑_i ∑_j A_{i,j} B_{i,j}`. -/
def symInner {n : Nat} (A B : Fin n → Fin n → K) : K :=
  sumFin (fun i => sumFin (fun j => A i j ⊠ B i j))

/-- Matrix multiplication `(A B)_{i,j} = ∑_k A_{i,k} B_{k,j}`. -/
def matMul {m k n : Nat} (A : Fin m → Fin k → K) (B : Fin k → Fin n → K) : Fin m → Fin n → K :=
  fun i j => sumFin (fun t => A i t ⊠ B t j)

/-- Matrix transpose `(A^T)_{i,j} = A_{j,i}`. -/
def matTrans {m n : Nat} (A : Fin m → Fin n → K) : Fin n → Fin m → K :=
  fun i j => A j i

/-- Matrix-vector product `(A x)_i = ∑_j A_{i,j} x_j`. -/
def matVec {m n : Nat} (A : Fin m → Fin n → K) (x : Fin n → K) : Fin m → K :=
  fun i => sumFin (fun j => A i j ⊠ x j)

/-- Congruence `V^T M V`. -/
def matCong {m r : Nat} (V : Fin m → Fin r → K) (M : Fin m → Fin m → K) : Fin r → Fin r → K :=
  matMul (matTrans V) (matMul M V)

theorem isPSD_of_isPD {n : Nat} {M : Fin n → Fin n → K} (h : IsPD M) : IsPSD M := by
  intro x
  -- Either all entries of x are zero, or some entry is nonzero.
  -- Avoid Classical.em by direct finite-case analysis or Classical.byCases:
  by_cases hx : ∃ i : Fin n, x i ≠ z
  · exact (h x hx).1
  · have hzero : ∀ i : Fin n, x i = z := by
      intro i
      by_cases hi : x i = z
      · exact hi
      · exact False.elim (hx ⟨i, hi⟩)
    have hq : quadForm M x = z := by
      unfold quadForm
      have hrow : ∀ i : Fin n, sumFin (fun j => x i ⊠ (M i j ⊠ x j)) = z := by
        intro i
        rw [sumFin_congr (fun j => by rw [hzero i, zero_mul])]
        exact sumFin_const_zero n
      rw [sumFin_congr hrow]
      exact sumFin_const_zero n
    rw [hq]; exact le_refl z

theorem symInner_comm {n : Nat} (A B : Fin n → Fin n → K) :
    symInner A B = symInner B A := by
  unfold symInner
  exact sumFin_congr (fun i => sumFin_congr (fun j => mul_comm (A i j) (B i j)))

theorem symInner_add_left {n : Nat} (A B C : Fin n → Fin n → K) :
    symInner (fun i j => A i j ⊞ B i j) C = symInner A C ⊞ symInner B C := by
  unfold symInner
  rw [sumFin_congr (fun i => by
    rw [sumFin_congr (fun j => right_distrib (A i j) (B i j) (C i j)), sumFin_add])]
  exact sumFin_add _ _

theorem symInner_sub_left {n : Nat} (A B C : Fin n → Fin n → K) :
    symInner (fun i j => A i j ⊟ B i j) C = symInner A C ⊟ symInner B C := by
  unfold symInner
  rw [sumFin_congr (fun i => by
    rw [sumFin_congr (fun j => sub_mul (A i j) (B i j) (C i j)), sumFin_sub])]
  exact sumFin_sub _ _

theorem symInner_smul_left {n : Nat} (c : K) (A B : Fin n → Fin n → K) :
    symInner (fun i j => c ⊠ A i j) B = c ⊠ symInner A B := by
  unfold symInner
  rw [sumFin_congr (fun i => by
    rw [sumFin_congr (fun j => mul_assoc c (A i j) (B i j)), sumFin_mul_left])]
  exact sumFin_mul_left _ _

theorem symInner_rank1 {n : Nat} (v : Fin n → K) (X : Fin n → Fin n → K) :
    symInner (fun i j => v i ⊠ v j) X = quadForm X v := by
  unfold symInner quadForm
  apply sumFin_congr; intro i
  apply sumFin_congr; intro j
  rw [mul_assoc, mul_comm (v j) (X i j)]

/-- Adjointness of congruence under Frobenius inner product:
    `<A, V Z V^T> = <V^T A V, Z>`. -/
theorem symInner_cong_adj {m r : Nat}
    (A : Fin m → Fin m → K) (V : Fin m → Fin r → K) (Z : Fin r → Fin r → K) :
    symInner A (matMul (matMul V Z) (matTrans V)) = symInner (matCong V A) Z := by
  unfold symInner matCong matMul matTrans
  -- LHS = ∑_i ∑_j A i j * (∑_b (∑_a V i a * Z a b) * V j b)
  -- RHS = ∑_a ∑_b (∑_i V i a * (∑_j A i j * V j b)) * Z a b
  have hlhs :
      sumFin (fun i => sumFin (fun j =>
        A i j ⊠ sumFin (fun b => sumFin (fun a => V i a ⊠ Z a b) ⊠ V j b))) =
      sumFin (fun a => sumFin (fun b =>
        sumFin (fun i => sumFin (fun j => (V i a ⊠ (A i j ⊠ V j b)) ⊠ Z a b)))) := by
    calc sumFin (fun i => sumFin (fun j =>
            A i j ⊠ sumFin (fun b => sumFin (fun a => V i a ⊠ Z a b) ⊠ V j b)))
        = sumFin (fun i => sumFin (fun j => sumFin (fun b => sumFin (fun a =>
            (V i a ⊠ (A i j ⊠ V j b)) ⊠ Z a b)))) := by
            apply sumFin_congr; intro i; apply sumFin_congr; intro j
            rw [← sumFin_mul_left]
            apply sumFin_congr; intro b
            rw [← sumFin_mul_right, ← sumFin_mul_left]
            apply sumFin_congr; intro a
            -- A i j * ((V i a * Z a b) * V j b) = (V i a * (A i j * V j b)) * Z a b
            calc A i j ⊠ ((V i a ⊠ Z a b) ⊠ V j b)
                = A i j ⊠ (V i a ⊠ (V j b ⊠ Z a b)) := by
                    rw [mul_assoc (V i a), mul_comm (Z a b) (V j b)]
              _ = (V i a ⊠ (A i j ⊠ V j b)) ⊠ Z a b := by
                    rw [← mul_assoc (A i j), mul_comm (A i j) (V i a),
                        mul_assoc (V i a), ← mul_assoc (A i j) (V j b),
                        ← mul_assoc (V i a) (A i j ⊠ V j b)]
      _ = sumFin (fun i => sumFin (fun b => sumFin (fun j => sumFin (fun a =>
            (V i a ⊠ (A i j ⊠ V j b)) ⊠ Z a b)))) := by
            apply sumFin_congr; intro i; exact sumFin_swap _
      _ = sumFin (fun b => sumFin (fun i => sumFin (fun j => sumFin (fun a =>
            (V i a ⊠ (A i j ⊠ V j b)) ⊠ Z a b)))) := sumFin_swap _
      _ = sumFin (fun b => sumFin (fun i => sumFin (fun a => sumFin (fun j =>
            (V i a ⊠ (A i j ⊠ V j b)) ⊠ Z a b)))) := by
            apply sumFin_congr; intro b; apply sumFin_congr; intro i; exact sumFin_swap _
      _ = sumFin (fun b => sumFin (fun a => sumFin (fun i => sumFin (fun j =>
            (V i a ⊠ (A i j ⊠ V j b)) ⊠ Z a b)))) := by
            apply sumFin_congr; intro b; exact sumFin_swap _
      _ = sumFin (fun a => sumFin (fun b => sumFin (fun i => sumFin (fun j =>
            (V i a ⊠ (A i j ⊠ V j b)) ⊠ Z a b)))) := sumFin_swap _
  rw [hlhs]
  apply sumFin_congr; intro a; apply sumFin_congr; intro b
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro i
  rw [sumFin_mul_right (fun j => V i a ⊠ (A i j ⊠ V j b)) (Z a b),
      sumFin_mul_left (V i a) (fun j => A i j ⊠ V j b)]

theorem quadForm_cong {m r : Nat}
    (V : Fin m → Fin r → K) (Z : Fin r → Fin r → K) (x : Fin m → K) :
    quadForm (matMul (matMul V Z) (matTrans V)) x = quadForm Z (matVec (matTrans V) x) := by
  unfold quadForm matMul matTrans matVec
  calc sumFin (fun i => sumFin (fun j =>
          x i ⊠ (sumFin (fun b => sumFin (fun a => V i a ⊠ Z a b) ⊠ V j b) ⊠ x j)))
      = sumFin (fun i => sumFin (fun j => sumFin (fun b => sumFin (fun a =>
          (V i a ⊠ x i) ⊠ (Z a b ⊠ (V j b ⊠ x j)))))) := by
          apply sumFin_congr; intro i; apply sumFin_congr; intro j
          rw [← sumFin_mul_right, ← sumFin_mul_left]
          apply sumFin_congr; intro b
          rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_left]
          apply sumFin_congr; intro a
          -- x i * (((V i a * Z a b) * V j b) * x j) = (V i a * x i) * (Z a b * (V j b * x j))
          calc x i ⊠ (((V i a ⊠ Z a b) ⊠ V j b) ⊠ x j)
              = x i ⊠ (V i a ⊠ (Z a b ⊠ (V j b ⊠ x j))) := by
                  rw [mul_assoc (V i a ⊠ Z a b), mul_assoc (V i a)]
            _ = (V i a ⊠ x i) ⊠ (Z a b ⊠ (V j b ⊠ x j)) := by
                  rw [← mul_assoc (x i), mul_comm (x i) (V i a)]
    _ = sumFin (fun i => sumFin (fun b => sumFin (fun j => sumFin (fun a =>
          (V i a ⊠ x i) ⊠ (Z a b ⊠ (V j b ⊠ x j)))))) := by
          apply sumFin_congr; intro i; exact sumFin_swap _
    _ = sumFin (fun b => sumFin (fun i => sumFin (fun j => sumFin (fun a =>
          (V i a ⊠ x i) ⊠ (Z a b ⊠ (V j b ⊠ x j)))))) := sumFin_swap _
    _ = sumFin (fun b => sumFin (fun i => sumFin (fun a => sumFin (fun j =>
          (V i a ⊠ x i) ⊠ (Z a b ⊠ (V j b ⊠ x j)))))) := by
          apply sumFin_congr; intro b; apply sumFin_congr; intro i; exact sumFin_swap _
    _ = sumFin (fun b => sumFin (fun a => sumFin (fun i => sumFin (fun j =>
          (V i a ⊠ x i) ⊠ (Z a b ⊠ (V j b ⊠ x j)))))) := by
          apply sumFin_congr; intro b; exact sumFin_swap _
    _ = sumFin (fun a => sumFin (fun b => sumFin (fun i => sumFin (fun j =>
          (V i a ⊠ x i) ⊠ (Z a b ⊠ (V j b ⊠ x j)))))) := sumFin_swap _
    _ = sumFin (fun a => sumFin (fun b =>
          sumFin (fun i => V i a ⊠ x i) ⊠ (Z a b ⊠ sumFin (fun j => V j b ⊠ x j)))) := by
          apply sumFin_congr; intro a; apply sumFin_congr; intro b
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro i
          rw [← sumFin_mul_left, ← sumFin_mul_left]

theorem isPSD_cong {m r : Nat}
    (V : Fin m → Fin r → K) {Z : Fin r → Fin r → K} (hZ : IsPSD Z) :
    IsPSD (matMul (matMul V Z) (matTrans V)) := by
  intro x
  rw [quadForm_cong]
  exact hZ (matVec (matTrans V) x)

theorem isSymMat_cong {m r : Nat}
    (V : Fin m → Fin r → K) {Z : Fin r → Fin r → K} (hZ : IsSymMat Z) :
    IsSymMat (matMul (matMul V Z) (matTrans V)) := by
  intro i j
  unfold matMul matTrans
  rw [sumFin_congr (fun b => by rw [← sumFin_mul_right])]
  rw [sumFin_swap]
  apply sumFin_congr; intro a
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro b
  rw [hZ a b]
  calc (V i a ⊠ Z b a) ⊠ V j b
      = V i a ⊠ (Z b a ⊠ V j b) := mul_assoc _ _ _
    _ = (V j b ⊠ Z b a) ⊠ V i a := by rw [mul_comm (Z b a) (V j b), mul_comm (V i a)]

/-! ## Core Zero-Sqrt Pivoted LDL^T Soundness Theorems -/

/-- Exact quadratic-form identity for pivoted `P^T M P = L diag(D) L^T`:
    `x^T M x = ∑_t D_t * (∑_i L_{i,t} x_{π(i)})^2`. -/
theorem ldl_quadForm_eq {n : Nat}
    (M L : Fin n → Fin n → K) (D : Fin n → K)
    (π πinv : Fin n → Fin n)
    (hL : ∀ i, πinv (π i) = i) (hR : ∀ j, π (πinv j) = j)
    (hFac : ∀ i j : Fin n, M (π i) (π j) = sumFin (fun t => (L i t ⊠ D t) ⊠ L j t))
    (x : Fin n → K) :
    quadForm M x =
      sumFin (fun t => D t ⊠ (sumFin (fun i => L i t ⊠ x (π i)) ⊠
                               sumFin (fun j => L j t ⊠ x (π j)))) := by
  unfold quadForm
  -- Re-index both i and j along π
  rw [← sumFin_bijective (fun i => sumFin (fun j => x i ⊠ (M i j ⊠ x j))) π πinv hL hR]
  rw [sumFin_congr (fun i =>
    (sumFin_bijective (fun j => x (π i) ⊠ (M (π i) j ⊠ x j)) π πinv hL hR).symm)]
  -- Substitute M (π i) (π j) = ∑_t (L i t * D t) * L j t
  calc sumFin (fun i => sumFin (fun j => x (π i) ⊠ (M (π i) (π j) ⊠ x (π j))))
      = sumFin (fun i => sumFin (fun j => sumFin (fun t =>
          D t ⊠ ((L i t ⊠ x (π i)) ⊠ (L j t ⊠ x (π j)))))) := by
          apply sumFin_congr; intro i; apply sumFin_congr; intro j
          rw [hFac i j, ← sumFin_mul_right, ← sumFin_mul_left]
          apply sumFin_congr; intro t
          calc x (π i) ⊠ (((L i t ⊠ D t) ⊠ L j t) ⊠ x (π j))
              = x (π i) ⊠ ((D t ⊠ L i t) ⊠ (L j t ⊠ x (π j))) := by
                  rw [mul_comm (L i t) (D t), mul_assoc (D t ⊠ L i t)]
            _ = (D t ⊠ (L i t ⊠ x (π i))) ⊠ (L j t ⊠ x (π j)) := by
                  rw [← mul_assoc (x (π i)), ← mul_assoc (x (π i)) (D t),
                      mul_comm (x (π i)) (D t), mul_assoc (D t), mul_comm (x (π i)) (L i t)]
            _ = D t ⊠ ((L i t ⊠ x (π i)) ⊠ (L j t ⊠ x (π j))) := mul_assoc _ _ _
    _ = sumFin (fun i => sumFin (fun t => sumFin (fun j =>
          D t ⊠ ((L i t ⊠ x (π i)) ⊠ (L j t ⊠ x (π j)))))) := by
          apply sumFin_congr; intro i; exact sumFin_swap _
    _ = sumFin (fun t => sumFin (fun i => sumFin (fun j =>
          D t ⊠ ((L i t ⊠ x (π i)) ⊠ (L j t ⊠ x (π j)))))) := sumFin_swap _
    _ = sumFin (fun t => D t ⊠ (sumFin (fun i => L i t ⊠ x (π i)) ⊠
                                 sumFin (fun j => L j t ⊠ x (π j)))) := by
          apply sumFin_congr; intro t
          rw [sumFin_congr (fun i => sumFin_mul_left (D t) (fun j => (L i t ⊠ x (π i)) ⊠ (L j t ⊠ x (π j))))]
          rw [sumFin_mul_left (D t)]
          congr 1
          rw [sumFin_congr (fun i => sumFin_mul_left (L i t ⊠ x (π i)) (fun j => L j t ⊠ x (π j)))]
          exact sumFin_mul_right (fun i => L i t ⊠ x (π i)) (sumFin (fun j => L j t ⊠ x (π j)))

/-- Theorem 1a: Pivoted `LDL^T` with `D ≥ 0` certifies `IsPSD M` (zero square roots). -/
theorem ldl_psd_of_factor {n : Nat}
    (M L : Fin n → Fin n → K) (D : Fin n → K)
    (π πinv : Fin n → Fin n)
    (hL : ∀ i, πinv (π i) = i) (hR : ∀ j, π (πinv j) = j)
    (hD : ∀ t : Fin n, z ≼ D t)
    (hFac : ∀ i j : Fin n, M (π i) (π j) = sumFin (fun t => (L i t ⊠ D t) ⊠ L j t)) :
    IsPSD M := by
  intro x
  rw [ldl_quadForm_eq M L D π πinv hL hR hFac x]
  exact sumFin_nonneg (fun t => mul_nonneg (hD t) (sq_nonneg _))

/-- Theorem 1b: Unit lower-triangular `L` has trivial transposed kernel (`L^T y = 0 → y = 0`). -/
theorem unit_lower_tri_trans_inj {n : Nat}
    (L : Fin n → Fin n → K)
    (hDiag : ∀ i : Fin n, L i i = o)
    (hUpper : ∀ i j : Fin n, i.val < j.val → L i j = z)
    (y : Fin n → K)
    (hZero : ∀ t : Fin n, sumFin (fun i => L i t ⊠ y i) = z) :
    ∀ i : Fin n, y i = z := by
  -- Strong backward induction on `d = n - 1 - i.val`
  have hInd : ∀ d : Nat, ∀ i : Fin n, n - 1 - i.val ≤ d → y i = z := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hLast : ∀ j : Fin n, j ≠ i → L j i ⊠ y j = z := by
        intro j hj
        have hlt : j.val < i.val := by
          have : i.val = n - 1 := by omega
          have hjne : j.val ≠ i.val := fun h => hj (Fin.ext h)
          omega
        rw [hUpper j i hlt, zero_mul]
      have hSum : sumFin (fun j : Fin n => L j i ⊠ y j) = y i := by
        have h1 := sumFin_single i (y i)
        rw [← h1]
        apply sumFin_congr; intro j
        by_cases hj : j = i
        · subst hj; simp [hDiag, one_mul]
        · simp [hj, hLast j hj]
      rw [← hSum]
      exact hZero i
    | succ d ih =>
      intro i hi
      have hOther : ∀ j : Fin n, j ≠ i → L j i ⊠ y j = z := by
        intro j hj
        have hjne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        by_cases hlt : j.val < i.val
        · rw [hUpper j i hlt, zero_mul]
        · have hgt : i.val < j.val := by omega
          have hyj : y j = z := ih j (by omega)
          rw [hyj, mul_zero]
      have hSum : sumFin (fun j : Fin n => L j i ⊠ y j) = y i := by
        have h1 := sumFin_single i (y i)
        rw [← h1]
        apply sumFin_congr; intro j
        by_cases hj : j = i
        · subst hj; simp [hDiag, one_mul]
        · simp [hj, hOther j hj]
      rw [← hSum]
      exact hZero i
  intro i
  exact hInd (n - 1) i (by omega)

/-- Theorem 1c: Pivoted `LDL^T` with unit lower-triangular `L` and `D > 0`
    certifies strict positive definiteness `IsPD M` (zero square roots). -/
theorem ldl_pd_of_factor {n : Nat}
    (M L : Fin n → Fin n → K) (D : Fin n → K)
    (π πinv : Fin n → Fin n)
    (hL : ∀ i, πinv (π i) = i) (hR : ∀ j, π (πinv j) = j)
    (hDiag : ∀ i : Fin n, L i i = o)
    (hUpper : ∀ i j : Fin n, i.val < j.val → L i j = z)
    (hD : ∀ t : Fin n, z ≺ D t)
    (hFac : ∀ i j : Fin n, M (π i) (π j) = sumFin (fun t => (L i t ⊠ D t) ⊠ L j t)) :
    IsPD M := by
  intro x hx
  rw [ldl_quadForm_eq M L D π πinv hL hR hFac x]
  apply sumFin_pos_of_exists_pos
  · intro t; exact mul_nonneg (hD t).1 (sq_nonneg _)
  · by_cases hall : ∀ t : Fin n, sumFin (fun i => L i t ⊠ x (π i)) = z
    · exfalso
      have hy0 := unit_lower_tri_trans_inj L hDiag hUpper (fun i => x (π i)) hall
      rcases hx with ⟨k, hk⟩
      have h0 := hy0 (πinv k)
      rw [hR k] at h0
      exact hk h0
    · -- Extract witnessing index t with non-zero linear combination
      have hex : ∃ t : Fin n, sumFin (fun i => L i t ⊠ x (π i)) ≠ z := by
        refine Classical.byContradiction (fun hnone => hall (fun t =>
          Classical.byContradiction (fun hne => hnone ⟨t, hne⟩)))
      rcases hex with ⟨t, ht⟩
      exact ⟨t, mul_pos (hD t) (sq_pos ht)⟩

/-- Theorem 1d: Trace inner product `<W, X> = ∑_t D_t * quadForm X (v_t) ≥ 0`
    for ANY `W` with `LDL^T` PSD witness and ANY PSD matrix `X` —
    ZERO spectral decomposition of `X` required! -/
theorem ldl_symInner_eq {n : Nat}
    (W L : Fin n → Fin n → K) (D : Fin n → K)
    (π πinv : Fin n → Fin n)
    (_hL : ∀ i, πinv (π i) = i) (hR : ∀ j, π (πinv j) = j)
    (hFac : ∀ i j : Fin n, W (π i) (π j) = sumFin (fun t => (L i t ⊠ D t) ⊠ L j t))
    (X : Fin n → Fin n → K) :
    symInner W X = sumFin (fun t => D t ⊠ quadForm X (fun k => L (πinv k) t)) := by
  unfold symInner quadForm
  have hW : ∀ r c : Fin n, W r c = sumFin (fun t => (L (πinv r) t ⊠ D t) ⊠ L (πinv c) t) := by
    intro r c
    have h := hFac (πinv r) (πinv c)
    rw [hR r, hR c] at h
    exact h
  calc sumFin (fun r => sumFin (fun c => W r c ⊠ X r c))
      = sumFin (fun r => sumFin (fun c => sumFin (fun t =>
          D t ⊠ (L (πinv r) t ⊠ (X r c ⊠ L (πinv c) t))))) := by
          apply sumFin_congr; intro r; apply sumFin_congr; intro c
          rw [hW r c, ← sumFin_mul_right]
          apply sumFin_congr; intro t
          calc ((L (πinv r) t ⊠ D t) ⊠ L (πinv c) t) ⊠ X r c
              = (D t ⊠ L (πinv r) t) ⊠ (X r c ⊠ L (πinv c) t) := by
                  rw [mul_comm (L (πinv r) t) (D t), mul_assoc (D t ⊠ L (πinv r) t),
                      mul_comm (L (πinv c) t) (X r c)]
            _ = D t ⊠ (L (πinv r) t ⊠ (X r c ⊠ L (πinv c) t)) := mul_assoc _ _ _
    _ = sumFin (fun r => sumFin (fun t => sumFin (fun c =>
          D t ⊠ (L (πinv r) t ⊠ (X r c ⊠ L (πinv c) t))))) := by
          apply sumFin_congr; intro r; exact sumFin_swap _
    _ = sumFin (fun t => sumFin (fun r => sumFin (fun c =>
          D t ⊠ (L (πinv r) t ⊠ (X r c ⊠ L (πinv c) t))))) := sumFin_swap _
    _ = sumFin (fun t => D t ⊠ sumFin (fun r => sumFin (fun c =>
          L (πinv r) t ⊠ (X r c ⊠ L (πinv c) t)))) := by
          apply sumFin_congr; intro t
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro r
          exact sumFin_mul_left (D t) _

theorem ldl_symInner_nonneg {n : Nat}
    (W L : Fin n → Fin n → K) (D : Fin n → K)
    (π πinv : Fin n → Fin n)
    (hL : ∀ i, πinv (π i) = i) (hR : ∀ j, π (πinv j) = j)
    (hD : ∀ t : Fin n, z ≼ D t)
    (hFac : ∀ i j : Fin n, W (π i) (π j) = sumFin (fun t => (L i t ⊠ D t) ⊠ L j t))
    {X : Fin n → Fin n → K} (hX : IsPSD X) :
    z ≼ symInner W X := by
  rw [ldl_symInner_eq W L D π πinv hL hR hFac X]
  exact sumFin_nonneg (fun t => mul_nonneg (hD t) (hX _))

/-- Theorem 1e (PSD Nullspace Lemma for Pataki/Ramana Facial Reduction):
    If `Z` is symmetric PSD and `u^T Z u = 0`, then `Z u = 0` (i.e., `v^T Z u = 0` for all `v`).
    Unified zero-case-split proof via `t = -a / (v^T Z v + 1)`. -/
theorem psd_null_bilin {n : Nat}
    {Z : Fin n → Fin n → K} (hSym : IsSymMat Z) (hPSD : IsPSD Z)
    {u : Fin n → K} (hu : quadForm Z u = z) (v : Fin n → K) :
    bilinForm Z v u = z := by
  let a := bilinForm Z v u
  let c := quadForm Z v
  have hc : z ≼ c := hPSD v
  -- For any t : K, quadForm Z (u + t v) = 2 t a + t^2 c
  have hexpand : ∀ t : K,
      quadForm Z (fun i => u i ⊞ (t ⊠ v i)) =
      ((t ⊠ a) ⊞ (t ⊠ a)) ⊞ ((t ⊠ t) ⊠ c) := by
    intro t
    have hvu_uv : bilinForm Z u v = a := by
      unfold bilinForm
      rw [sumFin_swap]
      apply sumFin_congr; intro j; apply sumFin_congr; intro i
      rw [hSym i j, mul_comm (u i), mul_assoc, mul_comm (v j) (u i), ← mul_assoc,
          mul_comm (Z j i ⊠ u i) (v j)]
    have hstep : ∀ i j : Fin n,
        (u i ⊞ (t ⊠ v i)) ⊠ (Z i j ⊠ (u j ⊞ (t ⊠ v j))) =
        (u i ⊠ (Z i j ⊠ u j)) ⊞
        ((t ⊠ (u i ⊠ (Z i j ⊠ v j))) ⊞
        ((t ⊠ (v i ⊠ (Z i j ⊠ u j))) ⊞
        ((t ⊠ t) ⊠ (v i ⊠ (Z i j ⊠ v j))))) := by
      intro i j
      rw [left_distrib (Z i j), right_distrib, left_distrib, left_distrib]
      have p1 : u i ⊠ (Z i j ⊠ (t ⊠ v j)) = t ⊠ (u i ⊠ (Z i j ⊠ v j)) := by
        rw [← mul_assoc (Z i j), mul_comm (Z i j) t, mul_assoc t (Z i j),
            ← mul_assoc (u i) t, mul_comm (u i) t, mul_assoc t (u i)]
      have p2 : (t ⊠ v i) ⊠ (Z i j ⊠ u j) = t ⊠ (v i ⊠ (Z i j ⊠ u j)) := mul_assoc _ _ _
      have p3 : (t ⊠ v i) ⊠ (Z i j ⊠ (t ⊠ v j)) = (t ⊠ t) ⊠ (v i ⊠ (Z i j ⊠ v j)) := by
        rw [← mul_assoc (Z i j), mul_comm (Z i j) t, mul_assoc t (Z i j),
            mul_assoc t (v i), ← mul_assoc (v i) t, mul_comm (v i) t,
            mul_assoc t (v i), ← mul_assoc t t]
      rw [p1, p2, p3, add_assoc]
    unfold quadForm
    rw [sumFin_congr (fun i => sumFin_congr (fun j => hstep i j))]
    rw [sumFin_congr (fun i => by rw [sumFin_add, sumFin_add, sumFin_add]),
        sumFin_add, sumFin_add, sumFin_add]
    rw [sumFin_congr (fun i => sumFin_mul_left t _), sumFin_mul_left]
    rw [sumFin_congr (fun i => sumFin_mul_left t _), sumFin_mul_left]
    rw [sumFin_congr (fun i => sumFin_mul_left (t ⊠ t) _), sumFin_mul_left]
    change quadForm Z u ⊞ ((t ⊠ bilinForm Z u v) ⊞ ((t ⊠ a) ⊞ ((t ⊠ t) ⊠ c))) = _
    rw [hu, zero_add, hvu_uv, ← add_assoc]
  refine Classical.byContradiction (fun ha => ?_)
  let d := c ⊞ o
  have hd_pos : z ≺ d := add_pos_of_nonneg_of_pos hc zero_lt_one
  have hd_ne : d ≠ z := Ne.symm hd_pos.2
  let t := (⊝a) ⊘ d
  have hge : z ≼ ((t ⊠ a) ⊞ (t ⊠ a)) ⊞ ((t ⊠ t) ⊠ c) := by
    rw [← hexpand t]; exact hPSD _
  -- Multiply by d^2 > 0:
  have hdd_pos : z ≺ d ⊠ d := mul_pos hd_pos hd_pos
  have hge' := mul_le_mul_of_nonneg_left hdd_pos.1 hge
  rw [mul_zero] at hge'
  have htd : t ⊠ d = ⊝a := div_mul_cancel hd_ne
  have hlhs : (d ⊠ d) ⊠ (((t ⊠ a) ⊞ (t ⊠ a)) ⊞ ((t ⊠ t) ⊠ c)) =
      ⊝((a ⊠ a) ⊠ (c ⊞ (o ⊞ o))) := by
    rw [left_distrib, left_distrib]
    have t1 : (d ⊠ d) ⊠ (t ⊠ a) = ⊝((a ⊠ a) ⊠ d) := by
      calc (d ⊠ d) ⊠ (t ⊠ a)
          = ((t ⊠ d) ⊠ a) ⊠ d := by
              rw [mul_comm (d ⊠ d) (t ⊠ a), ← mul_assoc, mul_assoc t a d,
                  mul_comm a d, ← mul_assoc t d a]
        _ = ((⊝a) ⊠ a) ⊠ d := by rw [htd]
        _ = ⊝((a ⊠ a) ⊠ d) := by rw [neg_mul, neg_mul]
    have t2 : (d ⊠ d) ⊠ ((t ⊠ t) ⊠ c) = (a ⊠ a) ⊠ c := by
      calc (d ⊠ d) ⊠ ((t ⊠ t) ⊠ c)
          = ((t ⊠ d) ⊠ (t ⊠ d)) ⊠ c := by
              rw [← mul_assoc (d ⊠ d), mul_comm (d ⊠ d) (t ⊠ t)]
              congr 1
              rw [mul_assoc, ← mul_assoc t d d, mul_comm t d, mul_assoc d t d, ← mul_assoc, mul_comm d t]
        _ = ((⊝a) ⊠ (⊝a)) ⊠ c := by rw [htd]
        _ = (a ⊠ a) ⊠ c := by rw [neg_mul_neg]
    rw [t1, t2]
    -- -((a^2) * (c + 1)) + -((a^2) * (c + 1)) + (a^2) * c = -((a^2) * (c + 2))
    apply add_right_cancel (c := (a ⊠ a) ⊠ (c ⊞ (o ⊞ o)))
    rw [neg_add]
    have hsplit : (a ⊠ a) ⊠ (c ⊞ (o ⊞ o)) = ((a ⊠ a) ⊠ c) ⊞ (((a ⊠ a) ⊠ o) ⊞ ((a ⊠ a) ⊠ o)) := by
      rw [left_distrib, left_distrib]
    have hdexp : (a ⊠ a) ⊠ d = ((a ⊠ a) ⊠ c) ⊞ ((a ⊠ a) ⊠ o) := left_distrib _ _ _
    rw [hdexp, hsplit]
    let p := (a ⊠ a) ⊠ c
    let q := (a ⊠ a) ⊠ o
    change (((⊝(p ⊞ q)) ⊞ (⊝(p ⊞ q))) ⊞ p) ⊞ (p ⊞ (q ⊞ q)) = z
    rw [neg_add_rev]
    -- ((⊝p ⊞ ⊝q) ⊞ (⊝p ⊞ ⊝q) ⊞ p) ⊞ (p ⊞ (q ⊞ q)) = z
    calc (((⊝p ⊞ ⊝q) ⊞ (⊝p ⊞ ⊝q)) ⊞ p) ⊞ (p ⊞ (q ⊞ q))
        = ((((⊝p ⊞ ⊝q) ⊞ (⊝p ⊞ ⊝q)) ⊞ p) ⊞ p) ⊞ (q ⊞ q) := by
            rw [← add_assoc (((⊝p ⊞ ⊝q) ⊞ (⊝p ⊞ ⊝q)) ⊞ p) p (q ⊞ q)]
      _ = ((⊝p ⊞ p) ⊞ (⊝p ⊞ p)) ⊞ ((⊝q ⊞ q) ⊞ (⊝q ⊞ q)) := by
            have r1 : ((⊝p ⊞ ⊝q) ⊞ (⊝p ⊞ ⊝q)) = (⊝p ⊞ ⊝p) ⊞ (⊝q ⊞ ⊝q) := by
              rw [add_assoc (⊝p), ← add_assoc (⊝q) (⊝p), add_comm (⊝q) (⊝p),
                  add_assoc (⊝p) (⊝q), ← add_assoc (⊝p) (⊝p)]
            rw [r1]
            have r2 : (((⊝p ⊞ ⊝p) ⊞ (⊝q ⊞ ⊝q)) ⊞ p) ⊞ p = ((⊝p ⊞ ⊝p) ⊞ (p ⊞ p)) ⊞ (⊝q ⊞ ⊝q) := by
              rw [add_assoc ((⊝p ⊞ ⊝p) ⊞ (⊝q ⊞ ⊝q)),
                  add_assoc (⊝p ⊞ ⊝p), add_comm (⊝q ⊞ ⊝q) (p ⊞ p), ← add_assoc]
            rw [r2, add_assoc]
            congr 1
            · rw [add_assoc (⊝p) (⊝p), ← add_assoc (⊝p) p p, add_comm (⊝p) p,
                  add_assoc p (⊝p) p, add_comm p (⊝p), ← add_assoc]
            · rw [add_assoc (⊝q) (⊝q), ← add_assoc (⊝q) q q, add_comm (⊝q) q,
                  add_assoc q (⊝q) q, add_comm q (⊝q), ← add_assoc]
      _ = z := by rw [neg_add, zero_add, zero_add, neg_add, zero_add]
  rw [hlhs] at hge'
  have hpos : z ≺ (a ⊠ a) ⊠ (c ⊞ (o ⊞ o)) :=
    mul_pos (sq_pos ha) (add_pos_of_nonneg_of_pos hc (add_pos zero_lt_one zero_lt_one))
  have hle0 : (a ⊠ a) ⊠ (c ⊞ (o ⊞ o)) ≼ z := by
    have h1 := neg_le_neg hge'
    rw [neg_neg, neg_zero] at h1
    exact h1
  exact not_le_of_lt hpos hle0

theorem psd_null_matVec {n : Nat}
    {Z : Fin n → Fin n → K} (hSym : IsSymMat Z) (hPSD : IsPSD Z)
    {u : Fin n → K} (hu : quadForm Z u = z) :
    ∀ i : Fin n, sumFin (fun j => Z i j ⊠ u j) = z := by
  intro i
  have h := psd_null_bilin hSym hPSD hu (fun k => if k = i then o else z)
  unfold bilinForm at h
  have hsimp : sumFin (fun r => sumFin (fun c => (if r = i then o else z) ⊠ (Z r c ⊠ u c))) =
               sumFin (fun c => Z i c ⊠ u c) := by
    have hinner : ∀ r : Fin n,
        sumFin (fun c => (if r = i then o else z) ⊠ (Z r c ⊠ u c)) =
        if r = i then sumFin (fun c => Z i c ⊠ u c) else z := by
      intro r
      by_cases hr : r = i
      · subst hr; simp [one_mul]
      · simp [hr, zero_mul, sumFin_const_zero]
    rw [sumFin_congr hinner]
    exact sumFin_single i _
  rw [hsimp] at h
  exact h

end MatrixTheory

/-! ## Pure-Kernel Reflection Checkers for `LDLCert` -/

/-- Exact rational pivoted `LDL^T` certificate.
    Optional `LD` and `entrySum` witnesses enable zero-GCD, zero-blowup kernel
    checking even on 156×156 matrices with 1,000-bit pivots. -/
structure LDLCert where
  perm     : List Nat
  permInv  : List Nat
  L        : List (List Q)
  D        : List Q
  LD       : Option (List (List Q)) := none
  entrySum : Option (List (List SumWitness)) := none
  deriving Repr, DecidableEq

namespace LDLCert

def checkPerm (n : Nat) (perm permInv : List Nat) : Bool :=
  allFin n (fun i =>
    let p := listGetNat perm i.val
    let q := listGetNat permInv i.val
    decide (p < n) && decide (q < n) &&
    decide (listGetNat permInv p = i.val) &&
    decide (listGetNat perm q = i.val))

theorem checkPerm_sound {n : Nat} {perm permInv : List Nat}
    (h : checkPerm n perm permInv = true) :
    ∃ (π πinv : Fin n → Fin n),
      (∀ i, (π i).val = listGetNat perm i.val) ∧
      (∀ i, (πinv i).val = listGetNat permInv i.val) ∧
      (∀ i, πinv (π i) = i) ∧ (∀ j, π (πinv j) = j) := by
  have hall := allFin_sound h
  have hp_lt : ∀ i : Fin n, listGetNat perm i.val < n := fun i => by
    have hi := hall i; simp [Bool.and_eq_true] at hi; exact hi.1.1.1
  have hq_lt : ∀ i : Fin n, listGetNat permInv i.val < n := fun i => by
    have hi := hall i; simp [Bool.and_eq_true] at hi; exact hi.1.1.2
  refine ⟨fun i => ⟨listGetNat perm i.val, hp_lt i⟩,
          fun i => ⟨listGetNat permInv i.val, hq_lt i⟩,
          fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro i
    have hi := hall i; simp [Bool.and_eq_true] at hi
    exact Fin.ext hi.1.2
  · intro j
    have hj := hall j; simp [Bool.and_eq_true] at hj
    exact Fin.ext hj.2

def checkSymMatQ (n : Nat) (M : List (List Q)) : Bool :=
  allFin n (fun i => allFin n (fun j =>
    Q.eqb (matGetQ M i.val j.val) (matGetQ M j.val i.val)))

theorem checkSymMatQ_sound {K : Type u} [OrderedField K] {n : Nat} {M : List (List Q)}
    (h : checkSymMatQ n M = true) :
    IsSymMat (matOfListQ (K := K) n M) := by
  intro i j
  have hij := allFin_sound (allFin_sound h i) j
  exact ofQ_eq_of_eqb hij

def checkUnitLowerTri (n : Nat) (L : List (List Q)) : Bool :=
  allFin n (fun i =>
    Q.eqb (matGetQ L i.val i.val) Q.one &&
    allFin n (fun j =>
      if i.val < j.val then Q.isZero (matGetQ L i.val j.val) else true))

theorem checkUnitLowerTri_sound {K : Type u} [OrderedField K] {n : Nat} {L : List (List Q)}
    (h : checkUnitLowerTri n L = true) :
    (∀ i : Fin n, matOfListQ (K := K) n L i i = o) ∧
    (∀ i j : Fin n, i.val < j.val → matOfListQ (K := K) n L i j = z) := by
  have hall := allFin_sound h
  constructor
  · intro i
    have hi := hall i; simp [Bool.and_eq_true] at hi
    rw [← ofQ_one]; exact ofQ_eq_of_eqb hi.1
  · intro i j hlt
    have hi := hall i; simp [Bool.and_eq_true] at hi
    have hij := allFin_sound hi.2 j
    simp [hlt] at hij
    exact ofQ_eq_zero_of_isZero hij

def getSumWitness (wOpt : Option (List (List SumWitness))) (i j : Nat) : SumWitness :=
  match wOpt with
  | none => SumWitness.direct
  | some rows =>
    match rows[i]? with
    | none => SumWitness.direct
    | some row =>
      match row[j]? with
      | none => SumWitness.direct
      | some w => w

def checkLDWitness (n : Nat) (L : List (List Q)) (D : List Q) (ldMat : List (List Q)) : Bool :=
  allFin n (fun i => allFin n (fun t =>
    Q.eqb (Q.mul (matGetQ L i.val t.val) (listGetQ D t.val)) (matGetQ ldMat i.val t.val)))

def checkFactorEntries (n : Nat) (M : List (List Q)) (cert : LDLCert) : Bool :=
  match cert.LD with
  | none =>
    allFin n (fun i => allFin n (fun j =>
      let pi := listGetNat cert.perm i.val
      let pj := listGetNat cert.perm j.val
      let terms := finList n (fun t =>
        Q.mul (Q.mul (matGetQ cert.L i.val t.val) (listGetQ cert.D t.val))
              (matGetQ cert.L j.val t.val))
      checkSumWith terms (matGetQ M pi pj) (getSumWitness cert.entrySum i.val j.val)))
  | some ldMat =>
    checkLDWitness n cert.L cert.D ldMat &&
    allFin n (fun i => allFin n (fun j =>
      let pi := listGetNat cert.perm i.val
      let pj := listGetNat cert.perm j.val
      let terms := finList n (fun t =>
        Q.mul (matGetQ ldMat i.val t.val) (matGetQ cert.L j.val t.val))
      checkSumWith terms (matGetQ M pi pj) (getSumWitness cert.entrySum i.val j.val)))

theorem checkFactorEntries_sound {K : Type u} [OrderedField K]
    {n : Nat} {M : List (List Q)} {cert : LDLCert}
    {π : Fin n → Fin n} (hπ : ∀ i, (π i).val = listGetNat cert.perm i.val)
    (h : checkFactorEntries n M cert = true) :
    ∀ i j : Fin n,
      matOfListQ (K := K) n M (π i) (π j) =
      sumFin (fun t => (matOfListQ (K := K) n cert.L i t ⊠ vecOfListQ n cert.D t) ⊠
                        matOfListQ (K := K) n cert.L j t) := by
  unfold checkFactorEntries at h
  cases hLD : cert.LD with
  | none =>
    rw [hLD] at h
    intro i j
    have hij := allFin_sound (allFin_sound h i) j
    have hs := checkSumWith_sound (K := K) _ _ _ hij
    rw [sumListQ_finList] at hs
    unfold matOfListQ vecOfListQ
    rw [hπ i, hπ j, ← hs]
    apply sumFin_congr; intro t
    rw [ofQ_mul, ofQ_mul]
  | some ldMat =>
    rw [hLD] at h
    simp only [Bool.and_eq_true] at h
    have hld := h.1
    have hfac := h.2
    intro i j
    have hij := allFin_sound (allFin_sound hfac i) j
    have hs := checkSumWith_sound (K := K) _ _ _ hij
    rw [sumListQ_finList] at hs
    unfold matOfListQ vecOfListQ
    rw [hπ i, hπ j, ← hs]
    apply sumFin_congr; intro t
    have hlt : ofQ (K := K) (matGetQ ldMat i.val t.val) =
        ofQ (matGetQ cert.L i.val t.val) ⊠ ofQ (listGetQ cert.D t.val) := by
      have heq := allFin_sound (allFin_sound hld i) t
      rw [← ofQ_mul]
      exact (ofQ_eq_of_eqb heq).symm
    rw [ofQ_mul, hlt]

/-- Full pure-kernel PSD checker for `M` via `LDLCert`. -/
def checkPSD (n : Nat) (M : List (List Q)) (cert : LDLCert) : Bool :=
  checkSymMatQ n M &&
  checkPerm n cert.perm cert.permInv &&
  allFin n (fun t => Q.nonnegb (listGetQ cert.D t.val)) &&
  checkFactorEntries n M cert

/-- Full pure-kernel strict PD checker for `M` via `LDLCert`. -/
def checkPD (n : Nat) (M : List (List Q)) (cert : LDLCert) : Bool :=
  checkSymMatQ n M &&
  checkPerm n cert.perm cert.permInv &&
  checkUnitLowerTri n cert.L &&
  allFin n (fun t => Q.posb (listGetQ cert.D t.val)) &&
  checkFactorEntries n M cert

theorem checkPSD_sound {K : Type u} [OrderedField K]
    (n : Nat) (M : List (List Q)) (cert : LDLCert)
    (h : checkPSD n M cert = true) :
    IsSymMat (matOfListQ (K := K) n M) ∧ IsPSD (matOfListQ (K := K) n M) := by
  unfold checkPSD at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hSym, hPerm⟩, hD⟩, hFac⟩
  rcases checkPerm_sound hPerm with ⟨π, πinv, hπ, _, hL, hR⟩
  refine ⟨checkSymMatQ_sound hSym, ?_⟩
  exact ldl_psd_of_factor _ (matOfListQ n cert.L) (vecOfListQ n cert.D) π πinv hL hR
    (fun t => ofQ_nonneg_of_nonnegb (allFin_sound hD t))
    (checkFactorEntries_sound hπ hFac)

theorem checkPD_sound {K : Type u} [OrderedField K]
    (n : Nat) (M : List (List Q)) (cert : LDLCert)
    (h : checkPD n M cert = true) :
    IsSymMat (matOfListQ (K := K) n M) ∧ IsPD (matOfListQ (K := K) n M) := by
  unfold checkPD at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hSym, hPerm⟩, hTri⟩, hD⟩, hFac⟩
  rcases checkPerm_sound hPerm with ⟨π, πinv, hπ, _, hL, hR⟩
  rcases checkUnitLowerTri_sound (K := K) hTri with ⟨hDiag, hUpper⟩
  refine ⟨checkSymMatQ_sound hSym, ?_⟩
  exact ldl_pd_of_factor _ (matOfListQ n cert.L) (vecOfListQ n cert.D) π πinv hL hR
    hDiag hUpper
    (fun t => ofQ_pos_of_posb (allFin_sound hD t))
    (checkFactorEntries_sound hπ hFac)

theorem checkPSD_symInner_nonneg {K : Type u} [OrderedField K]
    (n : Nat) (W : List (List Q)) (cert : LDLCert)
    (h : checkPSD n W cert = true)
    {X : Fin n → Fin n → K} (hX : IsPSD X) :
    z ≼ symInner (matOfListQ (K := K) n W) X := by
  unfold checkPSD at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨_, hPerm⟩, hD⟩, hFac⟩
  rcases checkPerm_sound hPerm with ⟨π, πinv, hπ, _, hL, hR⟩
  exact ldl_symInner_nonneg _ (matOfListQ n cert.L) (vecOfListQ n cert.D) π πinv hL hR
    (fun t => ofQ_nonneg_of_nonnegb (allFin_sound hD t))
    (checkFactorEntries_sound hπ hFac) hX

end LDLCert
end FacetEx
