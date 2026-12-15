/-
FacetExLean/SDP.lean
====================
Zero-trust pure-kernel Semidefinite Programming soundness (`FacetEx-SDP-Cert-v1`):
  1. `CERTIFIED_DUAL_BOUND`  : Exact multi-block weak duality (`p* ≥ b^T y`).
  2. `EXACT_OPTIMAL`         : Exact primal+dual global optimality (`gap == 0`).
  3. `EXACT_FR_OPTIMALITY`   : Exact Pataki/Ramana facial-reduction chain optimality.
  4. `EXACT_FR_INFEASIBILITY`: Exact Pataki/Ramana facial-reduction chain infeasibility.

All theorems are polymorphic over ANY ordered field `K` (`ℚ`, `ℝ`, ...),
with ZERO spectral theorem, ZERO square roots, ZERO `sorry`, ZERO `native_decide`.
-/
import FacetExLean.LDL

namespace FacetEx
open OF

section SDPTheory

variable {K : Type u} [OrderedField K]

/-- Single-block SDP weak duality:
    If `S = C - ∑_i y_i A_i` has an `LDL^T` PSD witness, then every PSD `X`
    satisfying `<A_i, X> = b_i` satisfies `b^T y ≤ <C, X>`. -/
theorem sdp_single_weak_duality {m n : Nat}
    (A : Fin m → Fin n → Fin n → K) (b : Fin m → K) (C : Fin n → Fin n → K)
    (y : Fin m → K) (S : Fin n → Fin n → K)
    (hS_eq : ∀ r c : Fin n, S r c = C r c ⊟ sumFin (fun i => y i ⊠ A i r c))
    (hS_inner : ∀ X : Fin n → Fin n → K, IsPSD X → z ≼ symInner S X)
    (X : Fin n → Fin n → K) (hPSD : IsPSD X)
    (hFeas : ∀ i : Fin m, symInner (A i) X = b i) :
    sumFin (fun i => b i ⊠ y i) ≼ symInner C X := by
  have hnonneg : z ≼ symInner S X := hS_inner X hPSD
  have hrew : symInner S X = symInner C X ⊟ sumFin (fun i => b i ⊠ y i) := by
    unfold symInner
    rw [sumFin_congr (fun r => sumFin_congr (fun c => by rw [hS_eq r c, sub_mul]))]
    rw [sumFin_congr (fun r => sumFin_sub _ _), sumFin_sub]
    congr 1
    calc sumFin (fun r => sumFin (fun c => sumFin (fun i => y i ⊠ A i r c) ⊠ X r c))
        = sumFin (fun r => sumFin (fun c => sumFin (fun i => y i ⊠ (A i r c ⊠ X r c)))) := by
            apply sumFin_congr; intro r; apply sumFin_congr; intro c
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro i
            exact mul_assoc (y i) (A i r c) (X r c)
      _ = sumFin (fun r => sumFin (fun i => sumFin (fun c => y i ⊠ (A i r c ⊠ X r c)))) := by
            apply sumFin_congr; intro r; exact sumFin_swap _
      _ = sumFin (fun i => sumFin (fun r => sumFin (fun c => y i ⊠ (A i r c ⊠ X r c)))) :=
            sumFin_swap _
      _ = sumFin (fun i => b i ⊠ y i) := by
            apply sumFin_congr; intro i
            rw [sumFin_congr (fun r => sumFin_mul_left (y i) (fun c => A i r c ⊠ X r c)),
                sumFin_mul_left (y i)]
            change y i ⊠ symInner (A i) X = b i ⊠ y i
            rw [hFeas i, mul_comm]
  rw [hrew] at hnonneg
  exact le_of_sub_nonneg hnonneg

/-- Rectangular matrix multiplication helper `matMul_assoc` and `matMul_id_left`. -/
theorem matMul_assoc {a b c d : Nat}
    (P : Fin a → Fin b → K) (Qmat : Fin b → Fin c → K) (R : Fin c → Fin d → K) :
    matMul (matMul P Qmat) R = matMul P (matMul Qmat R) := by
  funext i l
  unfold matMul
  calc sumFin (fun k => sumFin (fun j => P i j ⊠ Qmat j k) ⊠ R k l)
      = sumFin (fun k => sumFin (fun j => P i j ⊠ (Qmat j k ⊠ R k l))) := by
          apply sumFin_congr; intro k
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro j
          exact mul_assoc (P i j) (Qmat j k) (R k l)
    _ = sumFin (fun j => sumFin (fun k => P i j ⊠ (Qmat j k ⊠ R k l))) := sumFin_swap _
    _ = sumFin (fun j => P i j ⊠ sumFin (fun k => Qmat j k ⊠ R k l)) := by
          apply sumFin_congr; intro j
          exact sumFin_mul_left (P i j) _

theorem matTrans_matMul {a b c : Nat}
    (P : Fin a → Fin b → K) (Qmat : Fin b → Fin c → K) :
    matTrans (matMul P Qmat) = matMul (matTrans Qmat) (matTrans P) := by
  funext i j
  unfold matTrans matMul
  apply sumFin_congr; intro k
  exact mul_comm (P j k) (Qmat k i)

theorem matMul_id_left {a b : Nat} (M : Fin a → Fin b → K) :
    matMul (fun i j : Fin a => if i = j then o else z) M = M := by
  funext i j
  unfold matMul
  have hfun : (fun t : Fin a => (if i = t then o else z) ⊠ M t j) =
              (fun t : Fin a => if t = i then M i j else z) := by
    funext t
    by_cases h : t = i
    · subst h; simp [one_mul]
    · simp [h, Ne.symm h, zero_mul]
  rw [hfun, sumFin_single]

theorem matMul_id_right {a b : Nat} (M : Fin a → Fin b → K) :
    matMul M (fun i j : Fin b => if i = j then o else z) = M := by
  funext i j
  unfold matMul
  have hfun : (fun t : Fin b => M i t ⊠ (if t = j then o else z)) =
              (fun t : Fin b => if t = j then M i j else z) := by
    funext t
    by_cases h : t = j
    · subst h; simp [mul_one]
    · simp [h, mul_zero]
  rw [hfun, sumFin_single]

/-- One Pataki/Ramana Facial Reduction step over ANY ordered field `K`:
    Given `W = V^T (∑_i y_i A_i) V = P L diag(D) L^T P^T` with `D ≥ 0` and `b^T y = 0`,
    and an invertible change-of-basis pair `(B, Binv)` with `B * Binv = I_r` whose
    row `t` of `Binv` is `u_t(k) = L_{π⁻¹(k), t}` for every positive pivot `D_t > 0`,
    and kernel column selector `zeroIdx : Fin r' → Fin r` covering all zero-pivot indices:
    EVERY feasible `X = V Z V^T` (`Z` sym PSD) collapses into `X = (V Kmat) Z' (V Kmat)^T`
    with `Z'` sym PSD, where `Kmat` selects the zero-pivot columns of `B`! -/
theorem fr_step_face_collapse {m n r r' : Nat}
    (A : Fin m → Fin n → Fin n → K) (b : Fin m → K)
    (V : Fin n → Fin r → K) (y : Fin m → K)
    (hby : sumFin (fun i => b i ⊠ y i) = z)
    (L : Fin r → Fin r → K) (D : Fin r → K) (π πinv : Fin r → Fin r)
    (hL : ∀ i, πinv (π i) = i) (hR : ∀ j, π (πinv j) = j)
    (hD : ∀ t, z ≼ D t)
    (hW_fac : ∀ i j : Fin r,
      matCong V (fun p q => sumFin (fun s => y s ⊠ A s p q)) (π i) (π j) =
      sumFin (fun t => (L i t ⊠ D t) ⊠ L j t))
    (B Binv : Fin r → Fin r → K)
    (hBBinv : matMul B Binv = fun i j => if i = j then o else z)
    (hBinv_row : ∀ t : Fin r, D t ≠ z → ∀ k : Fin r, Binv t k = L (πinv k) t)
    (zeroIdx : Fin r' → Fin r)
    (hZeroCover : ∀ t : Fin r, D t = z → ∃ j : Fin r', zeroIdx j = t)
    (hZeroInj : ∀ j1 j2 : Fin r', zeroIdx j1 = zeroIdx j2 → j1 = j2)
    (Kmat : Fin r → Fin r' → K)
    (hKmat : ∀ p : Fin r, ∀ j : Fin r', Kmat p j = B p (zeroIdx j))
    (X : Fin n → Fin n → K)
    (hFeas : ∀ s : Fin m, symInner (A s) X = b s)
    (Z : Fin r → Fin r → K) (hZsym : IsSymMat Z) (hZpsd : IsPSD Z)
    (hXeq : X = matMul (matMul V Z) (matTrans V)) :
    ∃ Z' : Fin r' → Fin r' → K,
      IsSymMat Z' ∧ IsPSD Z' ∧
      X = matMul (matMul (matMul V Kmat) Z') (matTrans (matMul V Kmat)) := by
  -- 1. Show <W, Z> = 0
  let Ay : Fin n → Fin n → K := fun p q => sumFin (fun s => y s ⊠ A s p q)
  have hWZ_zero : symInner (matCong V Ay) Z = z := by
    rw [← symInner_cong_adj Ay V Z, ← hXeq]
    unfold symInner Ay
    calc sumFin (fun p => sumFin (fun q => sumFin (fun s => y s ⊠ A s p q) ⊠ X p q))
        = sumFin (fun p => sumFin (fun q => sumFin (fun s => y s ⊠ (A s p q ⊠ X p q)))) := by
            apply sumFin_congr; intro p; apply sumFin_congr; intro q
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro s; exact mul_assoc _ _ _
      _ = sumFin (fun p => sumFin (fun s => sumFin (fun q => y s ⊠ (A s p q ⊠ X p q)))) := by
            apply sumFin_congr; intro p; exact sumFin_swap _
      _ = sumFin (fun s => sumFin (fun p => sumFin (fun q => y s ⊠ (A s p q ⊠ X p q)))) :=
            sumFin_swap _
      _ = sumFin (fun s => b s ⊠ y s) := by
            apply sumFin_congr; intro s
            rw [sumFin_congr (fun p => sumFin_mul_left (y s) (fun q => A s p q ⊠ X p q)),
                sumFin_mul_left (y s)]
            change y s ⊠ symInner (A s) X = b s ⊠ y s
            rw [hFeas s, mul_comm]
      _ = z := hby
  -- 2. By ldl_symInner_eq, ∑_t D_t * quadForm Z u_t = 0 => for D_t ≠ 0, quadForm Z u_t = 0
  rw [ldl_symInner_eq (matCong V Ay) L D π πinv hL hR hW_fac Z] at hWZ_zero
  have hEach0 := sumFin_eq_zero_of_nonneg (fun t => mul_nonneg (hD t) (hZpsd _)) hWZ_zero
  -- 3. Define Zhat := Binv Z Binv^T (sym PSD), show Zhat t c = 0 whenever D t ≠ 0 or D c ≠ 0
  let Zhat : Fin r → Fin r → K := matMul (matMul Binv Z) (matTrans Binv)
  have hZhat_sym : IsSymMat Zhat := isSymMat_cong Binv hZsym
  have hZhat_psd : IsPSD Zhat := isPSD_cong Binv hZpsd
  have hZhat_zero_row : ∀ t c : Fin r, D t ≠ z → Zhat t c = z := by
    intro t c hDt
    have hq0 : quadForm Z (fun k => L (πinv k) t) = z := by
      have ht := hEach0 t
      exact mul_left_cancel hDt (by rw [ht, mul_zero])
    -- Zhat t c = ∑_p (∑_k Binv t k * Z k p) * Binv c p = ∑_p (∑_k Z p k * u_t k) * Binv c p = 0!
    unfold Zhat matMul matTrans
    have hinner : ∀ p : Fin r, sumFin (fun k => Binv t k ⊠ Z k p) = z := by
      intro p
      have hnull := psd_null_matVec hZsym hZpsd hq0 p
      rw [← hnull]
      apply sumFin_congr; intro k
      rw [hBinv_row t hDt k, hZsym p k, mul_comm]
    rw [sumFin_congr (fun p => by rw [hinner p, zero_mul])]
    exact sumFin_const_zero r
  have hZhat_zero_col : ∀ t c : Fin r, D c ≠ z → Zhat t c = z := by
    intro t c hDc
    rw [hZhat_sym t c]
    exact hZhat_zero_row c t hDc
  -- 4. Restrict Zhat to zero-pivot indices: Z' j1 j2 := Zhat (zeroIdx j1) (zeroIdx j2)
  let Z' : Fin r' → Fin r' → K := fun j1 j2 => Zhat (zeroIdx j1) (zeroIdx j2)
  have hZ'_sym : IsSymMat Z' := fun j1 j2 => hZhat_sym (zeroIdx j1) (zeroIdx j2)
  have hZ'_psd : IsPSD Z' := by
    intro w
    -- Embed w : Fin r' → K into w_full : Fin r → K supported on image of zeroIdx
    -- Even simpler: let E : Fin r → Fin r' → K := fun t j => if zeroIdx j = t then o else z
    -- Wait: E^T Zhat E = Z'! Let's prove quadForm Z' w = quadForm Zhat (fun t => ∑_j (if zeroIdx j = t then w j else 0))!
    let wfull : Fin r → K := fun t => sumFin (fun j : Fin r' => if zeroIdx j = t then w j else z)
    have hqeq : quadForm Z' w = quadForm Zhat wfull := by
      unfold quadForm Z' wfull
      symm
      calc sumFin (fun t1 => sumFin (fun t2 =>
              sumFin (fun j1 => if zeroIdx j1 = t1 then w j1 else z) ⊠
              (Zhat t1 t2 ⊠ sumFin (fun j2 => if zeroIdx j2 = t2 then w j2 else z))))
          = sumFin (fun t1 => sumFin (fun t2 => sumFin (fun j1 => sumFin (fun j2 =>
              (if zeroIdx j1 = t1 then w j1 else z) ⊠
              (Zhat t1 t2 ⊠ (if zeroIdx j2 = t2 then w j2 else z)))))) := by
              apply sumFin_congr; intro t1; apply sumFin_congr; intro t2
              rw [← sumFin_mul_right]
              apply sumFin_congr; intro j1
              rw [← sumFin_mul_left, ← sumFin_mul_left]
        _ = sumFin (fun t1 => sumFin (fun j1 => sumFin (fun t2 => sumFin (fun j2 =>
              (if zeroIdx j1 = t1 then w j1 else z) ⊠
              (Zhat t1 t2 ⊠ (if zeroIdx j2 = t2 then w j2 else z)))))) := by
              apply sumFin_congr; intro t1; exact sumFin_swap _
        _ = sumFin (fun j1 => sumFin (fun t1 => sumFin (fun t2 => sumFin (fun j2 =>
              (if zeroIdx j1 = t1 then w j1 else z) ⊠
              (Zhat t1 t2 ⊠ (if zeroIdx j2 = t2 then w j2 else z)))))) := sumFin_swap _
        _ = sumFin (fun j1 => sumFin (fun t1 => sumFin (fun j2 => sumFin (fun t2 =>
              (if zeroIdx j1 = t1 then w j1 else z) ⊠
              (Zhat t1 t2 ⊠ (if zeroIdx j2 = t2 then w j2 else z)))))) := by
              apply sumFin_congr; intro j1; apply sumFin_congr; intro t1; exact sumFin_swap _
        _ = sumFin (fun j1 => sumFin (fun j2 => sumFin (fun t1 => sumFin (fun t2 =>
              (if zeroIdx j1 = t1 then w j1 else z) ⊠
              (Zhat t1 t2 ⊠ (if zeroIdx j2 = t2 then w j2 else z)))))) := by
              apply sumFin_congr; intro j1; exact sumFin_swap _
        _ = sumFin (fun j1 => sumFin (fun j2 => w j1 ⊠ (Zhat (zeroIdx j1) (zeroIdx j2) ⊠ w j2))) := by
              apply sumFin_congr; intro j1; apply sumFin_congr; intro j2
              have hinner : ∀ t1 : Fin r,
                  sumFin (fun t2 => (if zeroIdx j1 = t1 then w j1 else z) ⊠
                    (Zhat t1 t2 ⊠ (if zeroIdx j2 = t2 then w j2 else z))) =
                  if t1 = zeroIdx j1 then w j1 ⊠ (Zhat (zeroIdx j1) (zeroIdx j2) ⊠ w j2) else z := by
                intro t1
                by_cases h1 : t1 = zeroIdx j1
                · subst h1
                  have hfun : (fun t2 : Fin r => (if zeroIdx j1 = zeroIdx j1 then w j1 else z) ⊠
                      (Zhat (zeroIdx j1) t2 ⊠ (if zeroIdx j2 = t2 then w j2 else z))) =
                      (fun t2 : Fin r => if t2 = zeroIdx j2 then w j1 ⊠ (Zhat (zeroIdx j1) (zeroIdx j2) ⊠ w j2) else z) := by
                    funext t2
                    by_cases h2 : t2 = zeroIdx j2
                    · subst h2; simp
                    · simp [h2, Ne.symm h2, mul_zero]
                  rw [hfun, sumFin_single]; simp
                · have hfun : (fun t2 : Fin r => (if zeroIdx j1 = t1 then w j1 else z) ⊠
                      (Zhat t1 t2 ⊠ (if zeroIdx j2 = t2 then w j2 else z))) = fun _ => z := by
                    funext t2; simp [Ne.symm h1, zero_mul]
                  rw [hfun, sumFin_const_zero]; simp [h1]
              rw [sumFin_congr hinner, sumFin_single]
    rw [hqeq]
    exact hZhat_psd wfull
  -- 5. Show Z = B Zhat B^T = Kmat Z' Kmat^T!
  have hZ_eq : Z = matMul (matMul Kmat Z') (matTrans Kmat) := by
    have hZ_B : Z = matMul (matMul B Zhat) (matTrans B) := by
      unfold Zhat
      -- B (Binv Z Binv^T) B^T = (B Binv) Z (B Binv)^T = I Z I = Z
      have h1 : matMul B (matMul (matMul Binv Z) (matTrans Binv)) =
                matMul Z (matTrans Binv) := by
        rw [← matMul_assoc B (matMul Binv Z), ← matMul_assoc B Binv Z, hBBinv, matMul_id_left]
      rw [h1, matMul_assoc Z (matTrans Binv) (matTrans B), ← matTrans_matMul B Binv, hBBinv]
      have hIdT : matTrans (fun i j : Fin r => if i = j then (o : K) else z) =
                  fun i j : Fin r => if i = j then o else z := by
        funext i j; unfold matTrans
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hIdT, matMul_id_right]
    rw [hZ_B]
    funext p q
    unfold matMul matTrans Z'
    -- Need: ∑_c (∑_t B p t * Zhat t c) * B q c = ∑_j2 (∑_j1 Kmat p j1 * Zhat (zeroIdx j1) (zeroIdx j2)) * Kmat q j2
    -- Helper: sum over Fin r of f t where (D t ≠ 0 → f t = 0) equals sum over Fin r' of f (zeroIdx j)!
    have hcollapse : ∀ f : Fin r → K, (∀ t, D t ≠ z → f t = z) →
        sumFin f = sumFin (fun j : Fin r' => f (zeroIdx j)) := by
      intro f hf
      calc sumFin f
          = sumFin (fun t => sumFin (fun j : Fin r' => if zeroIdx j = t then f t else z)) := by
              apply sumFin_congr; intro t
              by_cases hDt : D t = z
              · rcases hZeroCover t hDt with ⟨j0, hj0⟩
                have hfun : (fun j : Fin r' => if zeroIdx j = t then f t else z) =
                            (fun j : Fin r' => if j = j0 then f t else z) := by
                  funext j
                  by_cases hj : j = j0
                  · subst hj; simp [hj0]
                  · have hne : zeroIdx j ≠ t := fun h => hj (hZeroInj j j0 (h.trans hj0.symm))
                    simp [hj, hne]
                rw [hfun, sumFin_single]
              · have hft := hf t hDt
                have hfun : (fun j : Fin r' => if zeroIdx j = t then f t else z) = fun _ => z := by
                  funext j; rw [hft]; split <;> rfl
                rw [hfun, sumFin_const_zero, hft]
        _ = sumFin (fun j : Fin r' => sumFin (fun t => if zeroIdx j = t then f t else z)) := sumFin_swap _
        _ = sumFin (fun j : Fin r' => f (zeroIdx j)) := by
              apply sumFin_congr; intro j
              have hfun : (fun t : Fin r => if zeroIdx j = t then f t else z) =
                          (fun t : Fin r => if t = zeroIdx j then f (zeroIdx j) else z) := by
                funext t
                by_cases h : t = zeroIdx j
                · subst h; simp
                · simp [h, Ne.symm h]
              rw [hfun, sumFin_single]
    rw [hcollapse (fun c => sumFin (fun t => B p t ⊠ Zhat t c) ⊠ B q c) (fun c hDc => by
      have h0 : sumFin (fun t => B p t ⊠ Zhat t c) = z := by
        rw [sumFin_congr (fun t => by rw [hZhat_zero_col t c hDc, mul_zero])]
        exact sumFin_const_zero r
      rw [h0, zero_mul])]
    apply sumFin_congr; intro j2
    rw [hKmat q j2]
    congr 1
    rw [hcollapse (fun t => B p t ⊠ Zhat t (zeroIdx j2)) (fun t hDt => by
      rw [hZhat_zero_row t (zeroIdx j2) hDt, mul_zero])]
    apply sumFin_congr; intro j1
    rw [hKmat p j1]
  refine ⟨Z', hZ'_sym, hZ'_psd, ?_⟩
  rw [hXeq, hZ_eq]
  rw [← matMul_assoc V (matMul Kmat Z') (matTrans Kmat),
      ← matMul_assoc V Kmat Z',
      matMul_assoc (matMul (matMul V Kmat) Z') (matTrans Kmat) (matTrans V),
      ← matTrans_matMul V Kmat]

end SDPTheory

/-! ## Pure-Kernel Reflection Checkers for `FacetEx-SDP-Cert-v1` -/

/-- Check matrix product `A * B = C` (with optional `SumWitness`es). -/
def checkMatMulQ (a b c : Nat) (A B C : List (List Q))
    (wOpt : Option (List (List SumWitness)) := none) : Bool :=
  allFin a (fun i => allFin c (fun j =>
    let terms := finList b (fun k => Q.mul (matGetQ A i.val k.val) (matGetQ B k.val j.val))
    checkSumWith terms (matGetQ C i.val j.val) (LDLCert.getSumWitness wOpt i.val j.val)))

theorem checkMatMulQ_sound {K : Type u} [OrderedField K]
    {a b c : Nat} {A B C : List (List Q)} {wOpt : Option (List (List SumWitness))}
    (h : checkMatMulQ a b c A B C wOpt = true) :
    matMul (fun i : Fin a => fun k : Fin b => ofQ (K := K) (matGetQ A i.val k.val))
           (fun k : Fin b => fun j : Fin c => ofQ (K := K) (matGetQ B k.val j.val)) =
    (fun i : Fin a => fun j : Fin c => ofQ (K := K) (matGetQ C i.val j.val)) := by
  funext i j
  have hij := allFin_sound (allFin_sound h i) j
  have hs := checkSumWith_sound (K := K) _ _ _ hij
  rw [sumListQ_finList] at hs
  unfold matMul
  rw [← hs]
  apply sumFin_congr; intro k
  exact (ofQ_mul _ _).symm

/-- Single-block SDP certificate (`CERTIFIED_DUAL_BOUND` or `EXACT_OPTIMAL`). -/
structure SDPSingleCert where
  m          : Nat
  n          : Nat
  y          : List Q
  Smat       : List (List Q)
  Sldl       : LDLCert
  dualBound  : Q
  slackSums  : Option (List (List SumWitness)) := none
  dualObjSum : SumWitness := SumWitness.direct
  -- Optional primal witness for EXACT_OPTIMAL
  Xmat       : Option (List (List Q)) := none
  Xldl       : Option LDLCert := none
  feasSums   : Option (List SumWitness) := none
  primalObjSum : SumWitness := SumWitness.direct
  deriving Repr, DecidableEq

namespace SDPSingleCert

def checkDualSlack (m n : Nat) (A : List (List (List Q))) (C : List (List Q))
    (y : List Q) (Smat : List (List Q)) (wOpt : Option (List (List SumWitness))) : Bool :=
  allFin n (fun r => allFin n (fun c =>
    -- S[r, c] + ∑_i y_i * A[i][r, c] = C[r, c]
    let terms := matGetQ Smat r.val c.val ::
      finList m (fun i =>
        let Ai := match A[i.val]? with | some M => M | none => []
        Q.mul (listGetQ y i.val) (matGetQ Ai r.val c.val))
    checkSumWith terms (matGetQ C r.val c.val) (LDLCert.getSumWitness wOpt r.val c.val)))

def checkDualBound (A : List (List (List Q))) (b : List Q) (C : List (List Q))
    (cert : SDPSingleCert) : Bool :=
  checkDualSlack cert.m cert.n A C cert.y cert.Smat cert.slackSums &&
  LDLCert.checkPSD cert.n cert.Smat cert.Sldl &&
  checkSumWith (finList cert.m (fun i => Q.mul (listGetQ b i.val) (listGetQ cert.y i.val)))
               cert.dualBound cert.dualObjSum

/-- Row-by-row inner product equality check (strictly `O(n)` kernel recursion depth!). -/
def checkSymInnerEq (n : Nat) (A X : List (List Q)) (target : Q) (w : SumWitness) : Bool :=
  let rowSums := finList n (fun r =>
    sumListQRaw (finList n (fun c => Q.mul (matGetQ A r.val c.val) (matGetQ X r.val c.val))))
  checkSumWith rowSums target w

def checkExactOptimal (A : List (List (List Q))) (b : List Q) (C : List (List Q))
    (cert : SDPSingleCert) : Bool :=
  checkDualBound A b C cert &&
  match cert.Xmat, cert.Xldl with
  | some X, some xldl =>
    LDLCert.checkPSD cert.n X xldl &&
    allFin cert.m (fun i =>
      let Ai := match A[i.val]? with | some M => M | none => []
      let sw := match cert.feasSums with
        | none => SumWitness.direct
        | some xs => match xs[i.val]? with | none => SumWitness.direct | some w => w
      checkSymInnerEq cert.n Ai X (listGetQ b i.val) sw) &&
    checkSymInnerEq cert.n C X cert.dualBound cert.primalObjSum
  | _, _ => false

theorem checkDualSlack_sound {K : Type u} [OrderedField K]
    {m n : Nat} {A : List (List (List Q))} {C : List (List Q)}
    {y : List Q} {Smat : List (List Q)} {wOpt : Option (List (List SumWitness))}
    (h : checkDualSlack m n A C y Smat wOpt = true) :
    ∀ r c : Fin n,
      matOfListQ (K := K) n Smat r c =
      matOfListQ (K := K) n C r c ⊟
      sumFin (fun i : Fin m =>
        vecOfListQ m y i ⊠
        matOfListQ n (match A[i.val]? with | some M => M | none => []) r c) := by
  intro r c
  have hrc := allFin_sound (allFin_sound h r) c
  have hs := checkSumWith_sound (K := K) _ _ _ hrc
  simp only [sumListQ, sumListQ_finList] at hs
  have hrew : sumFin (fun i : Fin m => ofQ (K := K) (Q.mul (listGetQ y i.val)
      (matGetQ (match A[i.val]? with | some M => M | none => []) r.val c.val))) =
      sumFin (fun i : Fin m => vecOfListQ m y i ⊠
        matOfListQ n (match A[i.val]? with | some M => M | none => []) r c) :=
    sumFin_congr (fun i => ofQ_mul _ _)
  rw [hrew] at hs
  apply add_right_cancel (c := sumFin (fun i : Fin m => vecOfListQ (K := K) m y i ⊠
      matOfListQ n (match A[i.val]? with | some M => M | none => []) r c))
  rw [sub_add_cancel]
  exact hs

/-- Master Soundness Theorem for `FacetEx-SDP-Cert-v1` (`CERTIFIED_DUAL_BOUND`):
    Proves `dualBound ≤ <C, X>` for EVERY primal-feasible PSD matrix `X` over ANY ordered field `K`! -/
theorem checkDualBound_sound {K : Type u} [OrderedField K]
    (A : List (List (List Q))) (b : List Q) (C : List (List Q))
    (cert : SDPSingleCert)
    (h : checkDualBound A b C cert = true)
    (X : Fin cert.n → Fin cert.n → K) (hPSD : IsPSD X)
    (hFeas : ∀ i : Fin cert.m,
      symInner (matOfListQ cert.n (match A[i.val]? with | some M => M | none => [])) X =
      vecOfListQ cert.m b i) :
    ofQ cert.dualBound ≼ symInner (matOfListQ cert.n C) X := by
  unfold checkDualBound at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hSlack, hSpsd⟩, hDualObj⟩
  have hby : sumFin (fun i : Fin cert.m => vecOfListQ (K := K) cert.m b i ⊠ vecOfListQ cert.m cert.y i) =
             ofQ cert.dualBound := by
    have hs := checkSumWith_sound (K := K) _ _ _ hDualObj
    rw [sumListQ_finList] at hs
    rw [← hs]
    exact sumFin_congr (fun i => (ofQ_mul _ _).symm)
  rw [← hby]
  exact sdp_single_weak_duality
    (fun i => matOfListQ cert.n (match A[i.val]? with | some M => M | none => []))
    (vecOfListQ cert.m b) (matOfListQ cert.n C) (vecOfListQ cert.m cert.y)
    (matOfListQ cert.n cert.Smat)
    (checkDualSlack_sound hSlack)
    (fun X' hX' => LDLCert.checkPSD_symInner_nonneg cert.n cert.Smat cert.Sldl hSpsd hX')
    X hPSD hFeas

theorem checkSymInnerEq_sound {K : Type u} [OrderedField K]
    {n : Nat} {A X : List (List Q)} {target : Q} {w : SumWitness}
    (h : checkSymInnerEq n A X target w = true) :
    symInner (matOfListQ (K := K) n A) (matOfListQ n X) = ofQ target := by
  have hs := checkSumWith_sound (K := K) _ _ _ h
  rw [sumListQ_finList] at hs
  unfold symInner matOfListQ
  rw [← hs]
  apply sumFin_congr; intro r
  rw [ofQ_sumListQRaw, sumListQ_finList]
  exact sumFin_congr (fun c => (ofQ_mul _ _).symm)

/-- Master Soundness Theorem for `FacetEx-SDP-Cert-v1` (`EXACT_OPTIMAL`):
    Proves BOTH global optimality (`∀ X feasible PSD, dualBound ≤ <C, X>`) AND
    exact attainment by the primal witness `Xmat` (`gap == 0`) over ANY ordered field `K`! -/
theorem checkExactOptimal_sound {K : Type u} [OrderedField K]
    (A : List (List (List Q))) (b : List Q) (C : List (List Q))
    (cert : SDPSingleCert)
    (h : checkExactOptimal A b C cert = true) :
    (∀ X : Fin cert.n → Fin cert.n → K, IsPSD X →
      (∀ i : Fin cert.m,
        symInner (matOfListQ cert.n (match A[i.val]? with | some M => M | none => [])) X =
        vecOfListQ cert.m b i) →
      ofQ cert.dualBound ≼ symInner (matOfListQ cert.n C) X) ∧
    (∃ Xstar : Fin cert.n → Fin cert.n → K,
      IsSymMat Xstar ∧ IsPSD Xstar ∧
      (∀ i : Fin cert.m,
        symInner (matOfListQ cert.n (match A[i.val]? with | some M => M | none => [])) Xstar =
        vecOfListQ cert.m b i) ∧
      symInner (matOfListQ cert.n C) Xstar = ofQ cert.dualBound) := by
  unfold checkExactOptimal at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun X hPSD hFeas => checkDualBound_sound A b C cert h.1 X hPSD hFeas, ?_⟩
  cases hX : cert.Xmat with
  | none => simp [hX] at h
  | some Xq =>
    cases hXl : cert.Xldl with
    | none => simp [hX, hXl] at h
    | some xldl =>
      have h2 := h.2
      simp only [hX, hXl, Bool.and_eq_true] at h2
      rcases LDLCert.checkPSD_sound (K := K) cert.n Xq xldl h2.1.1 with ⟨hSym, hPsd⟩
      refine ⟨matOfListQ cert.n Xq, hSym, hPsd, ?_, checkSymInnerEq_sound h2.2⟩
      intro i
      exact checkSymInnerEq_sound (allFin_sound h2.1.2 i)

end SDPSingleCert

/-! ## Pataki / Ramana Facial Reduction Certificate (`EXACT_FR_OPTIMALITY` / `EXACT_FR_INFEASIBILITY`) -/

structure FRStepCert where
  rIn      : Nat
  rOut     : Nat
  y        : List Q
  Ay       : List (List Q)
  W        : List (List Q)
  ldl      : LDLCert
  B        : List (List Q)
  Binv     : List (List Q)
  zeroIdx  : List Nat
  Kmat     : List (List Q)
  Vnext    : List (List Q)
  deriving Repr, DecidableEq

structure SDPFRCert where
  m            : Nat
  n            : Nat
  steps        : List FRStepCert
  Vfinal       : List (List Q)
  rFinal       : Nat
  -- Terminal optimality witness
  reducedX     : Option (List (List Q)) := none
  reducedXldl  : Option LDLCert := none
  Xfull        : Option (List (List Q)) := none
  reducedY     : List Q
  Sfull        : List (List Q)
  Sred         : List (List Q)
  SredLdl      : Option LDLCert := none
  optVal       : Q
  deriving Repr, DecidableEq

namespace SDPFRCert

def checkIdMatQ (r : Nat) (M : List (List Q)) : Bool :=
  allFin r (fun i => allFin r (fun j =>
    Q.eqb (matGetQ M i.val j.val) (if i.val == j.val then Q.one else Q.zero)))

def matTransQ (a b : Nat) (M : List (List Q)) : List (List Q) :=
  (List.range b).map (fun i => (List.range a).map (fun j => matGetQ M j i))

def checkCongQ (n r : Nat) (V M W : List (List Q)) : Bool :=
  -- Check V^T * (M * V) = W via direct intermediate matrix MV = M * V!
  let MV := (List.range n).map (fun i => (List.range r).map (fun j =>
    sumListQRaw (finList n (fun k => Q.mul (matGetQ M i k.val) (matGetQ V k.val j)))))
  checkMatMulQ r n r (matTransQ n r V) MV W

def checkLinearCombQ (m n : Nat) (A : List (List (List Q))) (y : List Q) (Ay : List (List Q)) : Bool :=
  allFin n (fun p => allFin n (fun q =>
    let terms := finList m (fun s =>
      let As := match A[s.val]? with | some M => M | none => []
      Q.mul (listGetQ y s.val) (matGetQ As p.val q.val))
    Q.eqb (sumListQRaw terms) (matGetQ Ay p.val q.val)))

def checkFRStep (m n : Nat) (A : List (List (List Q))) (b : List Q)
    (Vcur : List (List Q)) (rCur : Nat) (st : FRStepCert) : Bool :=
  decide (st.rIn = rCur) &&
  Q.eqb (sumListQRaw (finList m (fun i => Q.mul (listGetQ b i.val) (listGetQ st.y i.val)))) Q.zero &&
  checkLinearCombQ m n A st.y st.Ay &&
  checkCongQ n st.rIn Vcur st.Ay st.W &&
  LDLCert.checkPSD st.rIn st.W st.ldl &&
  -- Check B * Binv = I_{rIn}
  allFin st.rIn (fun i => allFin st.rIn (fun j =>
    let prod := sumListQRaw (finList st.rIn (fun k =>
      Q.mul (matGetQ st.B i.val k.val) (matGetQ st.Binv k.val j.val)))
    Q.eqb prod (if i.val == j.val then Q.one else Q.zero))) &&
  -- Check row t of Binv equals L_{permInv[k], t} whenever D[t] != 0
  allFin st.rIn (fun t =>
    if Q.isZero (listGetQ st.ldl.D t.val) then true
    else allFin st.rIn (fun k =>
      let pk := listGetNat st.ldl.permInv k.val
      Q.eqb (matGetQ st.Binv t.val k.val) (matGetQ st.ldl.L pk t.val))) &&
  -- Check zeroIdx covers all zero pivots and is injective, and Kmat selects those columns of B
  allFin st.rOut (fun j => decide (listGetNat st.zeroIdx j.val < st.rIn)) &&
  allFin st.rOut (fun j1 => allFin st.rOut (fun j2 =>
    if j1.val == j2.val then true
    else decide (listGetNat st.zeroIdx j1.val ≠ listGetNat st.zeroIdx j2.val))) &&
  allFin st.rIn (fun t =>
    if Q.isZero (listGetQ st.ldl.D t.val) then
      (List.range st.rOut).any (fun j => decide (listGetNat st.zeroIdx j = t.val))
    else true) &&
  allFin st.rIn (fun p => allFin st.rOut (fun j =>
    Q.eqb (matGetQ st.Kmat p.val j.val) (matGetQ st.B p.val (listGetNat st.zeroIdx j.val)))) &&
  checkMatMulQ n st.rIn st.rOut Vcur st.Kmat st.Vnext

def checkFRChain (m n : Nat) (A : List (List (List Q))) (b : List Q)
    (Vcur : List (List Q)) (rCur : Nat) (steps : List FRStepCert)
    (Vfinal : List (List Q)) (rFinal : Nat) : Bool :=
  match steps with
  | [] =>
    decide (rCur = rFinal) &&
    allFin n (fun i => allFin rFinal (fun j => Q.eqb (matGetQ Vcur i.val j.val) (matGetQ Vfinal i.val j.val)))
  | st :: rest =>
    checkFRStep m n A b Vcur rCur st &&
    checkFRChain m n A b st.Vnext st.rOut rest Vfinal rFinal

def idMatQ (n : Nat) : List (List Q) :=
  (List.range n).map (fun i => (List.range n).map (fun j => if i == j then Q.one else Q.zero))

def checkFROptimality (A : List (List (List Q))) (b : List Q) (C : List (List Q))
    (cert : SDPFRCert) : Bool :=
  checkFRChain cert.m cert.n A b (idMatQ cert.n) cert.n cert.steps cert.Vfinal cert.rFinal &&
  SDPSingleCert.checkDualSlack cert.m cert.n A C cert.reducedY cert.Sfull none &&
  checkCongQ cert.n cert.rFinal cert.Vfinal cert.Sfull cert.Sred &&
  (match cert.SredLdl with
   | some ldl => LDLCert.checkPSD cert.rFinal cert.Sred ldl
   | none => decide (cert.rFinal = 0)) &&
  Q.eqb (sumListQRaw (finList cert.m (fun i => Q.mul (listGetQ b i.val) (listGetQ cert.reducedY i.val))))
        cert.optVal &&
  (match cert.reducedX, cert.reducedXldl, cert.Xfull with
   | some Xr, some xldl, some Xf =>
     LDLCert.checkPSD cert.rFinal Xr xldl &&
     -- Check Xf = Vfinal * Xr * Vfinal^T
     (let VX := (List.range cert.n).map (fun i => (List.range cert.rFinal).map (fun j =>
        sumListQRaw (finList cert.rFinal (fun k => Q.mul (matGetQ cert.Vfinal i k.val) (matGetQ Xr k.val j)))))
      checkMatMulQ cert.n cert.rFinal cert.n VX (matTransQ cert.n cert.rFinal cert.Vfinal) Xf) &&
     allFin cert.m (fun i =>
       let Ai := match A[i.val]? with | some M => M | none => []
       SDPSingleCert.checkSymInnerEq cert.n Ai Xf (listGetQ b i.val) SumWitness.direct) &&
     SDPSingleCert.checkSymInnerEq cert.n C Xf cert.optVal SumWitness.direct
   | _, _, _ => false)

-- Helper index lemmas for List.range / matGetQ
theorem listGetQ_map_range (n : Nat) (f : Nat → Q) (j : Nat) (hj : j < n) :
    listGetQ ((List.range n).map f) j = f j := by
  have hlist : ∀ {α : Type} (xs : List α) (g : α → Q) (k : Nat) (hk : k < xs.length),
      listGetQ (xs.map g) k = g (xs[k]'hk) := by
    intro α xs g k hk
    induction xs generalizing k with
    | nil => cases hk
    | cons a as ih =>
      cases k with
      | zero => rfl
      | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
  rw [hlist (List.range n) f j (by simp [hj])]
  simp [List.getElem_range]

theorem matGetQ_map_range (a b : Nat) (f : Nat → Nat → Q) (i j : Nat) (hi : i < a) (hj : j < b) :
    matGetQ ((List.range a).map (fun r => (List.range b).map (fun c => f r c))) i j = f i j := by
  have hmat : ∀ (rows : List (List Q)) (r c : Nat) (hr : r < rows.length),
      matGetQ rows r c = listGetQ (rows[r]'hr) c := by
    intro rows r c hr
    induction rows generalizing r with
    | nil => cases hr
    | cons x xs ih =>
      cases r with
      | zero => rfl
      | succ r' => exact ih r' (Nat.lt_of_succ_lt_succ hr)
  rw [hmat _ i j (by simp [hi])]
  simp only [List.getElem_map, List.getElem_range]
  exact listGetQ_map_range b (f i) j hj

theorem checkCongQ_sound {K : Type u} [OrderedField K]
    {n r : Nat} {V M W : List (List Q)} (h : checkCongQ n r V M W = true) :
    matCong (fun i : Fin n => fun j : Fin r => ofQ (K := K) (matGetQ V i.val j.val))
            (matOfListQ n M) =
    matOfListQ r W := by
  have hmul := checkMatMulQ_sound (K := K) h
  funext i j
  have hij := congrFun (congrFun hmul i) j
  unfold matCong matMul matTrans matOfListQ
  rw [← hij]
  unfold matMul
  apply sumFin_congr; intro k
  dsimp only
  unfold matTransQ
  rw [matGetQ_map_range r n (fun r' c' => matGetQ V c' r') i.val k.val i.isLt k.isLt]
  congr 1
  rw [matGetQ_map_range n r _ k.val j.val k.isLt j.isLt]
  rw [ofQ_sumListQRaw, sumListQ_finList]
  apply sumFin_congr; intro t
  exact (ofQ_mul _ _).symm

theorem checkFRStep_sound {K : Type u} [OrderedField K]
    {m n rCur : Nat} {A : List (List (List Q))} {b : List Q}
    {Vcur : List (List Q)} {st : FRStepCert}
    (h : checkFRStep m n A b Vcur rCur st = true)
    (X : Fin n → Fin n → K)
    (hFeas : ∀ s : Fin m,
      symInner (matOfListQ n (match A[s.val]? with | some M => M | none => [])) X =
      vecOfListQ m b s)
    (Z : Fin rCur → Fin rCur → K) (hZsym : IsSymMat Z) (hZpsd : IsPSD Z)
    (hXeq : X = matMul (matMul (fun i : Fin n => fun j : Fin rCur => ofQ (matGetQ Vcur i.val j.val)) Z)
                       (matTrans (fun i : Fin n => fun j : Fin rCur => ofQ (matGetQ Vcur i.val j.val)))) :
    ∃ Z' : Fin st.rOut → Fin st.rOut → K,
      IsSymMat Z' ∧ IsPSD Z' ∧
      X = matMul (matMul (fun i : Fin n => fun j : Fin st.rOut => ofQ (matGetQ st.Vnext i.val j.val)) Z')
                 (matTrans (fun i : Fin n => fun j : Fin st.rOut => ofQ (matGetQ st.Vnext i.val j.val))) := by
  unfold checkFRStep at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrEq, hbyQ⟩, hLin⟩, hCong⟩, hWpsd⟩, hBB⟩, hBinvR⟩, hZlt⟩, hZinj⟩, hZcov⟩, hKm⟩, hVnext⟩
  have hr : st.rIn = rCur := of_decide_eq_true hrEq
  subst hr
  -- Extract LDL components from hWpsd
  unfold LDLCert.checkPSD at hWpsd
  simp only [Bool.and_eq_true] at hWpsd
  rcases hWpsd with ⟨⟨⟨_, hPerm⟩, hDnn⟩, hFac⟩
  rcases LDLCert.checkPerm_sound hPerm with ⟨π, πinv, hπ, hπinv, hL, hR⟩
  -- Build hypotheses for fr_step_face_collapse
  have hby : sumFin (fun i : Fin m => vecOfListQ (K := K) m b i ⊠ vecOfListQ m st.y i) = z := by
    have h0 := ofQ_eq_of_eqb (K := K) hbyQ
    rw [ofQ_sumListQRaw, sumListQ_finList, ofQ_zero] at h0
    rw [← h0]
    exact sumFin_congr (fun i => (ofQ_mul _ _).symm)
  have hAyEq : (fun p q : Fin n => sumFin (fun s : Fin m =>
      vecOfListQ (K := K) m st.y s ⊠
      matOfListQ n (match A[s.val]? with | some M => M | none => []) p q)) =
      matOfListQ n st.Ay := by
    funext p q
    have hpq := allFin_sound (allFin_sound hLin p) q
    have heq := ofQ_eq_of_eqb (K := K) hpq
    rw [ofQ_sumListQRaw, sumListQ_finList] at heq
    unfold matOfListQ vecOfListQ
    rw [← heq]
    exact sumFin_congr (fun s => (ofQ_mul _ _).symm)
  have hW_cong := checkCongQ_sound (K := K) hCong
  have hW_fac : ∀ i j : Fin st.rIn,
      matCong (fun p : Fin n => fun q : Fin st.rIn => ofQ (K := K) (matGetQ Vcur p.val q.val))
              (fun p q => sumFin (fun s : Fin m => vecOfListQ m st.y s ⊠
                matOfListQ n (match A[s.val]? with | some M => M | none => []) p q)) (π i) (π j) =
      sumFin (fun t => (matOfListQ st.rIn st.ldl.L i t ⊠ vecOfListQ st.rIn st.ldl.D t) ⊠
                        matOfListQ st.rIn st.ldl.L j t) := by
    intro i j
    rw [hAyEq, hW_cong]
    exact LDLCert.checkFactorEntries_sound hπ hFac i j
  have hBBinv : matMul (matOfListQ (K := K) st.rIn st.B) (matOfListQ st.rIn st.Binv) =
                fun i j => if i = j then o else z := by
    funext i j
    have hij := allFin_sound (allFin_sound hBB i) j
    have heq := ofQ_eq_of_eqb (K := K) hij
    rw [ofQ_sumListQRaw, sumListQ_finList] at heq
    unfold matMul matOfListQ
    have hlhs : sumFin (fun k : Fin st.rIn => ofQ (K := K) (matGetQ st.B i.val k.val) ⊠
        ofQ (matGetQ st.Binv k.val j.val)) =
        sumFin (fun k : Fin st.rIn => ofQ (Q.mul (matGetQ st.B i.val k.val) (matGetQ st.Binv k.val j.val))) :=
      sumFin_congr (fun k => (ofQ_mul _ _).symm)
    rw [hlhs, heq]
    by_cases h1 : i = j
    · subst h1; simp [ofQ_one]
    · have hne : (i.val == j.val) = false := beq_false_of_ne (fun hv => h1 (Fin.ext hv))
      simp [h1, hne, ofQ_zero]
  have hBinv_row : ∀ t : Fin st.rIn, vecOfListQ (K := K) st.rIn st.ldl.D t ≠ z →
      ∀ k : Fin st.rIn, matOfListQ (K := K) st.rIn st.Binv t k =
        matOfListQ st.rIn st.ldl.L (πinv k) t := by
    intro t hDt k
    have ht := allFin_sound hBinvR t
    cases hz : Q.isZero (listGetQ st.ldl.D t.val) with
    | true => exact False.elim (hDt (ofQ_eq_zero_of_isZero hz))
    | false =>
      simp only [hz, Bool.false_eq_true, ↓reduceIte] at ht
      have hk := allFin_sound ht k
      unfold matOfListQ
      rw [hπinv k]
      exact ofQ_eq_of_eqb hk
  let zeroIdxF : Fin st.rOut → Fin st.rIn := fun j =>
    ⟨listGetNat st.zeroIdx j.val, of_decide_eq_true (allFin_sound hZlt j)⟩
  have hZeroCover : ∀ t : Fin st.rIn, vecOfListQ (K := K) st.rIn st.ldl.D t = z →
      ∃ j : Fin st.rOut, zeroIdxF j = t := by
    intro t hDt
    have hz : Q.isZero (listGetQ st.ldl.D t.val) = true := by
      -- If D[t].num ≠ 0 then ofQ D[t] ≠ 0!
      unfold Q.isZero
      refine decide_eq_true ?_
      refine Classical.byContradiction (fun hne => ?_)
      have hnn := of_decide_eq_true (allFin_sound hDnn t)
      have hpos : (0 : Int) < (listGetQ st.ldl.D t.val).num := by omega
      have hKpos := ofQ_pos_of_posb (K := K) (a := listGetQ st.ldl.D t.val) (decide_eq_true hpos)
      exact hKpos.2 hDt.symm
    have ht := allFin_sound hZcov t
    simp only [hz, ↓reduceIte, List.any_eq_true, List.mem_range] at ht
    rcases ht with ⟨j, hjlt, hjeq⟩
    exact ⟨⟨j, hjlt⟩, Fin.ext (of_decide_eq_true hjeq)⟩
  have hZeroInj : ∀ j1 j2 : Fin st.rOut, zeroIdxF j1 = zeroIdxF j2 → j1 = j2 := by
    intro j1 j2 heq
    refine Classical.byContradiction (fun hne => ?_)
    have hval : j1.val ≠ j2.val := fun hv => hne (Fin.ext hv)
    have hb : (j1.val == j2.val) = false := beq_false_of_ne hval
    have hchk := allFin_sound (allFin_sound hZinj j1) j2
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hchk
    exact (of_decide_eq_true hchk) (congrArg Fin.val heq)
  have hKmat : ∀ p : Fin st.rIn, ∀ j : Fin st.rOut,
      ofQ (K := K) (matGetQ st.Kmat p.val j.val) =
      matOfListQ st.rIn st.B p (zeroIdxF j) := by
    intro p j
    exact ofQ_eq_of_eqb (allFin_sound (allFin_sound hKm p) j)
  have hVeq := checkMatMulQ_sound (K := K) hVnext
  rcases fr_step_face_collapse
      (fun s => matOfListQ n (match A[s.val]? with | some M => M | none => []))
      (vecOfListQ m b)
      (fun p q => ofQ (matGetQ Vcur p.val q.val))
      (vecOfListQ m st.y) hby
      (matOfListQ st.rIn st.ldl.L) (vecOfListQ st.rIn st.ldl.D) π πinv hL hR
      (fun t => ofQ_nonneg_of_nonnegb (allFin_sound hDnn t))
      hW_fac (matOfListQ st.rIn st.B) (matOfListQ st.rIn st.Binv) hBBinv hBinv_row
      zeroIdxF hZeroCover hZeroInj
      (fun p j => ofQ (matGetQ st.Kmat p.val j.val)) hKmat
      X hFeas Z hZsym hZpsd hXeq with ⟨Z', hZ's, hZ'p, hXZ'⟩
  refine ⟨Z', hZ's, hZ'p, ?_⟩
  rw [hVeq] at hXZ'
  exact hXZ'

theorem checkFRChain_sound {K : Type u} [OrderedField K]
    {m n : Nat} {A : List (List (List Q))} {b : List Q}
    (steps : List FRStepCert)
    (Vcur : List (List Q)) (rCur : Nat) (Vfinal : List (List Q)) (rFinal : Nat)
    (h : checkFRChain m n A b Vcur rCur steps Vfinal rFinal = true)
    (X : Fin n → Fin n → K)
    (hFeas : ∀ s : Fin m,
      symInner (matOfListQ n (match A[s.val]? with | some M => M | none => [])) X =
      vecOfListQ m b s)
    (Z : Fin rCur → Fin rCur → K) (hZsym : IsSymMat Z) (hZpsd : IsPSD Z)
    (hXeq : X = matMul (matMul (fun i : Fin n => fun j : Fin rCur => ofQ (matGetQ Vcur i.val j.val)) Z)
                       (matTrans (fun i : Fin n => fun j : Fin rCur => ofQ (matGetQ Vcur i.val j.val)))) :
    ∃ Zf : Fin rFinal → Fin rFinal → K,
      IsSymMat Zf ∧ IsPSD Zf ∧
      X = matMul (matMul (fun i : Fin n => fun j : Fin rFinal => ofQ (matGetQ Vfinal i.val j.val)) Zf)
                 (matTrans (fun i : Fin n => fun j : Fin rFinal => ofQ (matGetQ Vfinal i.val j.val))) := by
  induction steps generalizing Vcur rCur with
  | nil =>
    unfold checkFRChain at h
    simp only [Bool.and_eq_true] at h
    have hr : rCur = rFinal := of_decide_eq_true h.1
    subst hr
    have hVeq : (fun i : Fin n => fun j : Fin rCur => ofQ (K := K) (matGetQ Vcur i.val j.val)) =
                (fun i : Fin n => fun j : Fin rCur => ofQ (K := K) (matGetQ Vfinal i.val j.val)) := by
      funext i j
      exact ofQ_eq_of_eqb (allFin_sound (allFin_sound h.2 i) j)
    rw [hVeq] at hXeq
    exact ⟨Z, hZsym, hZpsd, hXeq⟩
  | cons st rest ih =>
    unfold checkFRChain at h
    simp only [Bool.and_eq_true] at h
    rcases checkFRStep_sound h.1 X hFeas Z hZsym hZpsd hXeq with ⟨Z', hZ's, hZ'p, hXZ'⟩
    exact ih st.Vnext st.rOut h.2 Z' hZ's hZ'p hXZ'

/-- Master Soundness Theorem for `FacetEx-SDP-Cert-v1` (`EXACT_FR_OPTIMALITY`):
    Proves BOTH global optimality across ALL primal-feasible PSD `X` (even under Pataki
    singularity degree `d_sing > 0` where standard Slater/dual fails!) AND exact primal attainment! -/
theorem checkFROptimality_sound {K : Type u} [OrderedField K]
    (A : List (List (List Q))) (b : List Q) (C : List (List Q))
    (cert : SDPFRCert)
    (h : checkFROptimality A b C cert = true) :
    (∀ X : Fin cert.n → Fin cert.n → K, IsSymMat X → IsPSD X →
      (∀ i : Fin cert.m,
        symInner (matOfListQ cert.n (match A[i.val]? with | some M => M | none => [])) X =
        vecOfListQ cert.m b i) →
      ofQ cert.optVal ≼ symInner (matOfListQ cert.n C) X) ∧
    (∃ Xstar : Fin cert.n → Fin cert.n → K,
      IsSymMat Xstar ∧ IsPSD Xstar ∧
      (∀ i : Fin cert.m,
        symInner (matOfListQ cert.n (match A[i.val]? with | some M => M | none => [])) Xstar =
        vecOfListQ cert.m b i) ∧
      symInner (matOfListQ cert.n C) Xstar = ofQ cert.optVal) := by
  unfold checkFROptimality at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hChain, hSlack⟩, hScong⟩, hSredPsd⟩, hOptBy⟩, hPrimal⟩
  let Vf : Fin cert.n → Fin cert.rFinal → K := fun i j => ofQ (matGetQ cert.Vfinal i.val j.val)
  constructor
  · intro X hXsym hXpsd hFeas
    -- 1. Base case: X = I_n X I_n^T
    have hId : (fun i j : Fin cert.n => ofQ (K := K) (matGetQ (idMatQ cert.n) i.val j.val)) =
               fun i j => if i = j then o else z := by
      funext i j
      unfold idMatQ
      rw [matGetQ_map_range cert.n cert.n _ i.val j.val i.isLt j.isLt]
      by_cases hij : i = j
      · subst hij; simp [ofQ_one]
      · have hb : (i.val == j.val) = false := beq_false_of_ne (fun hv => hij (Fin.ext hv))
        simp [hij, hb, ofQ_zero]
    have hXid : X = matMul (matMul (fun i j : Fin cert.n => ofQ (matGetQ (idMatQ cert.n) i.val j.val)) X)
                           (matTrans (fun i j : Fin cert.n => ofQ (matGetQ (idMatQ cert.n) i.val j.val))) := by
      rw [hId, matMul_id_left]
      have hIdT : matTrans (fun i j : Fin cert.n => if i = j then (o : K) else z) =
                  fun i j : Fin cert.n => if i = j then o else z := by
        funext i j; unfold matTrans
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [hIdT, matMul_id_right]
    rcases checkFRChain_sound cert.steps (idMatQ cert.n) cert.n cert.Vfinal cert.rFinal
        hChain X hFeas X hXsym hXpsd hXid with ⟨Zf, _, hZfpsd, hXZf⟩
    -- 2. Compute <C, X> - b^T y_r = <S_full, X> = <V_f^T S_full V_f, Zf> = <S_red, Zf> ≥ 0!
    have hby : sumFin (fun i : Fin cert.m => vecOfListQ (K := K) cert.m b i ⊠ vecOfListQ cert.m cert.reducedY i) =
               ofQ cert.optVal := by
      have h0 := ofQ_eq_of_eqb (K := K) hOptBy
      rw [ofQ_sumListQRaw, sumListQ_finList] at h0
      rw [← h0]
      exact sumFin_congr (fun i => (ofQ_mul _ _).symm)
    rw [← hby]
    have hSinner : z ≼ symInner (matOfListQ cert.n cert.Sfull) X := by
      rw [hXZf, symInner_cong_adj (matOfListQ cert.n cert.Sfull) Vf Zf]
      have hcong := checkCongQ_sound (K := K) hScong
      change z ≼ symInner (matCong Vf (matOfListQ cert.n cert.Sfull)) Zf
      rw [hcong]
      cases hSl : cert.SredLdl with
      | some ldl =>
        rw [hSl] at hSredPsd
        exact LDLCert.checkPSD_symInner_nonneg cert.rFinal cert.Sred ldl hSredPsd hZfpsd
      | none =>
        rw [hSl] at hSredPsd
        have hr0 : cert.rFinal = 0 := of_decide_eq_true hSredPsd
        have hzero : symInner (matOfListQ (K := K) cert.rFinal cert.Sred) Zf = z := by
          unfold symInner
          have hrow : ∀ i : Fin cert.rFinal, False := fun i => Nat.not_lt_zero i.val (hr0 ▸ i.isLt)
          rw [sumFin_congr (fun i => False.elim (hrow i)), sumFin_const_zero]
        rw [hzero]; exact le_refl z
    -- Reuse sdp_single_weak_duality algebra via S_full = C - ∑ y_i A_i:
    have hSrew : symInner (matOfListQ (K := K) cert.n cert.Sfull) X =
        symInner (matOfListQ cert.n C) X ⊟
        sumFin (fun i : Fin cert.m => vecOfListQ cert.m b i ⊠ vecOfListQ cert.m cert.reducedY i) := by
      have hSlk := SDPSingleCert.checkDualSlack_sound (K := K) hSlack
      unfold symInner
      rw [sumFin_congr (fun r => sumFin_congr (fun c => by rw [hSlk r c, sub_mul]))]
      rw [sumFin_congr (fun r => sumFin_sub _ _), sumFin_sub]
      congr 1
      calc sumFin (fun r => sumFin (fun c =>
              sumFin (fun i : Fin cert.m => vecOfListQ cert.m cert.reducedY i ⊠
                matOfListQ cert.n (match A[i.val]? with | some M => M | none => []) r c) ⊠ X r c))
          = sumFin (fun r => sumFin (fun c => sumFin (fun i : Fin cert.m =>
              vecOfListQ cert.m cert.reducedY i ⊠
              (matOfListQ cert.n (match A[i.val]? with | some M => M | none => []) r c ⊠ X r c)))) := by
              apply sumFin_congr; intro r; apply sumFin_congr; intro c
              rw [← sumFin_mul_right]
              apply sumFin_congr; intro i; exact mul_assoc _ _ _
        _ = sumFin (fun r => sumFin (fun i => sumFin (fun c =>
              vecOfListQ cert.m cert.reducedY i ⊠
              (matOfListQ cert.n (match A[i.val]? with | some M => M | none => []) r c ⊠ X r c)))) := by
              apply sumFin_congr; intro r; exact sumFin_swap _
        _ = sumFin (fun i => sumFin (fun r => sumFin (fun c =>
              vecOfListQ cert.m cert.reducedY i ⊠
              (matOfListQ cert.n (match A[i.val]? with | some M => M | none => []) r c ⊠ X r c)))) :=
              sumFin_swap _
        _ = sumFin (fun i => vecOfListQ cert.m b i ⊠ vecOfListQ cert.m cert.reducedY i) := by
              apply sumFin_congr; intro i
              rw [sumFin_congr (fun r => sumFin_mul_left (vecOfListQ cert.m cert.reducedY i) _),
                  sumFin_mul_left (vecOfListQ cert.m cert.reducedY i)]
              change vecOfListQ cert.m cert.reducedY i ⊠
                symInner (matOfListQ cert.n (match A[i.val]? with | some M => M | none => [])) X = _
              rw [hFeas i, mul_comm]
    rw [hSrew] at hSinner
    exact le_of_sub_nonneg hSinner
  · -- Primal witness Xfull = Vfinal * Xr * Vfinal^T is sym PSD, feasible, achieves optVal
    cases hXr : cert.reducedX with
    | none => simp [hXr] at hPrimal
    | some Xr =>
      cases hXrl : cert.reducedXldl with
      | none => simp [hXr, hXrl] at hPrimal
      | some xldl =>
        cases hXf : cert.Xfull with
        | none => simp [hXr, hXrl, hXf] at hPrimal
        | some Xf =>
          simp only [hXr, hXrl, hXf, Bool.and_eq_true] at hPrimal
          rcases hPrimal with ⟨⟨⟨hXrPsd, hXfEq⟩, hXfFeas⟩, hXfObj⟩
          rcases LDLCert.checkPSD_sound (K := K) cert.rFinal Xr xldl hXrPsd with ⟨hXrS, hXrP⟩
          have hXfMat : matOfListQ (K := K) cert.n Xf = matMul (matMul Vf (matOfListQ cert.rFinal Xr)) (matTrans Vf) := by
            have hmul := checkMatMulQ_sound (K := K) hXfEq
            funext i j
            have hij := congrFun (congrFun hmul i) j
            unfold matOfListQ
            rw [← hij]
            unfold matMul matTrans Vf
            apply sumFin_congr; intro k
            dsimp only
            unfold matTransQ
            rw [matGetQ_map_range cert.n cert.rFinal _ i.val k.val i.isLt k.isLt,
                matGetQ_map_range cert.rFinal cert.n (fun r' c' => matGetQ cert.Vfinal c' r') k.val j.val k.isLt j.isLt]
            congr 1
            rw [ofQ_sumListQRaw, sumListQ_finList]
            apply sumFin_congr; intro t
            exact ofQ_mul (K := K) _ _
          refine ⟨matOfListQ cert.n Xf, ?_, ?_, ?_, SDPSingleCert.checkSymInnerEq_sound hXfObj⟩
          · rw [hXfMat]; exact isSymMat_cong Vf hXrS
          · rw [hXfMat]; exact isPSD_cong Vf hXrP
          · intro i
            exact SDPSingleCert.checkSymInnerEq_sound (allFin_sound hXfFeas i)

/-- Pure-kernel checker for `EXACT_FR_INFEASIBILITY` (Pataki facial reduction + reduced Farkas). -/
def checkFRInfeasibility (A : List (List (List Q))) (b : List Q)
    (cert : SDPFRCert) : Bool :=
  checkFRChain cert.m cert.n A b (idMatQ cert.n) cert.n cert.steps cert.Vfinal cert.rFinal &&
  checkLinearCombQ cert.m cert.n A cert.reducedY cert.Sfull &&
  checkCongQ cert.n cert.rFinal cert.Vfinal cert.Sfull cert.Sred &&
  (match cert.SredLdl with
   | some ldl => LDLCert.checkPSD cert.rFinal cert.Sred ldl
   | none => decide (cert.rFinal = 0)) &&
  Q.negb (sumListQRaw (finList cert.m (fun i => Q.mul (listGetQ b i.val) (listGetQ cert.reducedY i.val))))

/-- Master Soundness Theorem for `FacetEx-SDP-Cert-v1` (`EXACT_FR_INFEASIBILITY`):
    Proves NO symmetric PSD matrix `X` satisfies `<A_i, X> = b_i` over ANY ordered field `K`! -/
theorem checkFRInfeasibility_sound {K : Type u} [OrderedField K]
    (A : List (List (List Q))) (b : List Q)
    (cert : SDPFRCert)
    (h : checkFRInfeasibility A b cert = true) :
    ¬ ∃ X : Fin cert.n → Fin cert.n → K,
        IsSymMat X ∧ IsPSD X ∧
        (∀ i : Fin cert.m,
          symInner (matOfListQ cert.n (match A[i.val]? with | some M => M | none => [])) X =
          vecOfListQ cert.m b i) := by
  unfold checkFRInfeasibility at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hChain, hLin⟩, hCong⟩, hSredPsd⟩, hByNeg⟩
  intro ⟨X, hXsym, hXpsd, hFeas⟩
  let Vf : Fin cert.n → Fin cert.rFinal → K := fun i j => ofQ (matGetQ cert.Vfinal i.val j.val)
  have hId : (fun i j : Fin cert.n => ofQ (K := K) (matGetQ (idMatQ cert.n) i.val j.val)) =
             fun i j => if i = j then o else z := by
    funext i j; unfold idMatQ
    rw [matGetQ_map_range cert.n cert.n _ i.val j.val i.isLt j.isLt]
    by_cases hij : i = j
    · subst hij; simp [ofQ_one]
    · have hb : (i.val == j.val) = false := beq_false_of_ne (fun hv => hij (Fin.ext hv))
      simp [hij, hb, ofQ_zero]
  have hXid : X = matMul (matMul (fun i j : Fin cert.n => ofQ (matGetQ (idMatQ cert.n) i.val j.val)) X)
                         (matTrans (fun i j : Fin cert.n => ofQ (matGetQ (idMatQ cert.n) i.val j.val))) := by
    rw [hId, matMul_id_left]
    have hIdT : matTrans (fun i j : Fin cert.n => if i = j then (o : K) else z) =
                fun i j : Fin cert.n => if i = j then o else z := by
      funext i j; unfold matTrans
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [hIdT, matMul_id_right]
  rcases checkFRChain_sound cert.steps (idMatQ cert.n) cert.n cert.Vfinal cert.rFinal
      hChain X hFeas X hXsym hXpsd hXid with ⟨Zf, _, hZfpsd, hXZf⟩
  have hGe : z ≼ symInner (matOfListQ cert.n cert.Sfull) X := by
    rw [hXZf, symInner_cong_adj (matOfListQ cert.n cert.Sfull) Vf Zf]
    have hcong := checkCongQ_sound (K := K) hCong
    change z ≼ symInner (matCong Vf (matOfListQ cert.n cert.Sfull)) Zf
    rw [hcong]
    cases hSl : cert.SredLdl with
    | some ldl =>
      rw [hSl] at hSredPsd
      exact LDLCert.checkPSD_symInner_nonneg cert.rFinal cert.Sred ldl hSredPsd hZfpsd
    | none =>
      rw [hSl] at hSredPsd
      have hr0 : cert.rFinal = 0 := of_decide_eq_true hSredPsd
      have hzero : symInner (matOfListQ (K := K) cert.rFinal cert.Sred) Zf = z := by
        unfold symInner
        have hrow : ∀ i : Fin cert.rFinal, False := fun i => Nat.not_lt_zero i.val (hr0 ▸ i.isLt)
        rw [sumFin_congr (fun i => False.elim (hrow i)), sumFin_const_zero]
      rw [hzero]; exact le_refl z
  have hAyEq : (fun p q : Fin cert.n => sumFin (fun s : Fin cert.m =>
      vecOfListQ (K := K) cert.m cert.reducedY s ⊠
      matOfListQ cert.n (match A[s.val]? with | some M => M | none => []) p q)) =
      matOfListQ cert.n cert.Sfull := by
    funext p q
    have hpq := allFin_sound (allFin_sound hLin p) q
    have heq := ofQ_eq_of_eqb (K := K) hpq
    rw [ofQ_sumListQRaw, sumListQ_finList] at heq
    unfold matOfListQ vecOfListQ
    rw [← heq]
    exact sumFin_congr (fun s => (ofQ_mul _ _).symm)
  have hEqBy : symInner (matOfListQ (K := K) cert.n cert.Sfull) X =
      sumFin (fun i : Fin cert.m => vecOfListQ cert.m b i ⊠ vecOfListQ cert.m cert.reducedY i) := by
    rw [← hAyEq]
    unfold symInner
    calc sumFin (fun p => sumFin (fun q =>
            sumFin (fun s : Fin cert.m => vecOfListQ cert.m cert.reducedY s ⊠
              matOfListQ cert.n (match A[s.val]? with | some M => M | none => []) p q) ⊠ X p q))
        = sumFin (fun p => sumFin (fun q => sumFin (fun s : Fin cert.m =>
            vecOfListQ cert.m cert.reducedY s ⊠
            (matOfListQ cert.n (match A[s.val]? with | some M => M | none => []) p q ⊠ X p q)))) := by
            apply sumFin_congr; intro p; apply sumFin_congr; intro q
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro s; exact mul_assoc _ _ _
      _ = sumFin (fun p => sumFin (fun s : Fin cert.m => sumFin (fun q =>
            vecOfListQ cert.m cert.reducedY s ⊠
            (matOfListQ cert.n (match A[s.val]? with | some M => M | none => []) p q ⊠ X p q)))) := by
            apply sumFin_congr; intro p; exact sumFin_swap _
      _ = sumFin (fun s : Fin cert.m => sumFin (fun p => sumFin (fun q =>
            vecOfListQ cert.m cert.reducedY s ⊠
            (matOfListQ cert.n (match A[s.val]? with | some M => M | none => []) p q ⊠ X p q)))) :=
            sumFin_swap _
      _ = sumFin (fun s : Fin cert.m => vecOfListQ cert.m b s ⊠ vecOfListQ cert.m cert.reducedY s) := by
            apply sumFin_congr; intro s
            rw [sumFin_congr (fun p => sumFin_mul_left (vecOfListQ cert.m cert.reducedY s) _),
                sumFin_mul_left (vecOfListQ cert.m cert.reducedY s)]
            change vecOfListQ cert.m cert.reducedY s ⊠
              symInner (matOfListQ cert.n (match A[s.val]? with | some M => M | none => [])) X = _
            rw [hFeas s, mul_comm]
  have hLt0 : sumFin (fun i : Fin cert.m => vecOfListQ (K := K) cert.m b i ⊠ vecOfListQ cert.m cert.reducedY i) ≺ z := by
    have h0 := ofQ_neg_of_negb (K := K) hByNeg
    rw [ofQ_sumListQRaw, sumListQ_finList] at h0
    have hcongr : sumFin (fun i : Fin cert.m => vecOfListQ (K := K) cert.m b i ⊠ vecOfListQ cert.m cert.reducedY i) =
                  sumFin (fun i : Fin cert.m => ofQ (Q.mul (listGetQ b i.val) (listGetQ cert.reducedY i.val))) :=
      sumFin_congr (fun i => (ofQ_mul _ _).symm)
    rw [hcongr]
    exact h0
  rw [hEqBy] at hGe
  exact not_le_of_lt hLt0 hGe

end SDPFRCert
end FacetEx
