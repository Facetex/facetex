/-
FacetExLean/SOCP.lean
=====================
Pure-kernel zero-square-root soundness theorems for Exact Rational Second-Order Cone
Programming (`FacetEx-SOCP-Cert-v1`), valid over ANY ordered field `[OrderedField K]`:
  min  c^T x   s.t.  A x = b,  x ∈ ℝ_+^{n_lin} × L_{k_1} × ... × L_{k_q}

where Lorentz-cone membership `v ∈ L_k` is purely polynomial (`v_0 ≥ 0 ∧ ∑_{r≥1} v_r^2 ≤ v_0^2`,
ZERO square roots!). Self-duality `x ∈ K ∧ s ∈ K → 0 ≤ x^T s` follows from Cauchy-Schwarz
(`Algebra.cauchy_schwarz`) over ANY ordered field `K`.

Covers both exact SOCP outcomes:
  - `SOCPOptCert.checkOptimal_sound`     : Certified primal+dual bracket `[dObj, pObj]`
                                           (with exact `gap = 0` when `dObj = pObj`)
  - `SOCPInfeasCert.checkInfeasible_sound` : Exact conic Farkas proof (`-A^T y ∈ K, b^T y > 0`)

Zero Mathlib, zero `sorry`, zero `native_decide`.
-/
import FacetExLean.Algebra
import FacetExLean.LP

namespace FacetEx
open OF

/-! ## Zero-Square-Root Lorentz & Product Cone Self-Duality -/

def sumConeDims : List Nat → Nat
  | [] => 0
  | k :: ks => k + sumConeDims ks

section ConeTheory

variable {K : Type u} [OrderedField K]

/-- Ordered-field square monotonicity: `0 ≤ a ∧ 0 ≤ b ∧ a^2 ≤ b^2 → a ≤ b`. -/
theorem le_of_sq_le_sq_of_nonneg {a b : K} (_ha : z ≼ a) (hb : z ≼ b) (hsq : a ⊠ a ≼ b ⊠ b) :
    a ≼ b := by
  cases le_total a b with
  | inl h => exact h
  | inr hba =>
    -- If b ≤ a and b ≠ a, then b < a and 0 ≤ b < a => b^2 ≤ b*a < a^2, contradiction!
    by_cases heq : a = b
    · rw [heq]; exact le_refl b
    · have hlt : b ≺ a := ⟨hba, fun h => heq h.symm⟩
      have ha_pos : z ≺ a := lt_of_le_of_lt hb hlt
      have h1 : b ⊠ b ≼ b ⊠ a := mul_le_mul_of_nonneg_left hb hba
      have h2 : b ⊠ a ≺ a ⊠ a := mul_lt_mul_of_pos_right ha_pos hlt
      exact False.elim (not_le_of_lt (lt_of_le_of_lt h1 h2) hsq)

/-- Zero-sqrt Lorentz self-duality over ANY ordered field `K`:
    If `x_0 ≥ 0, s_0 ≥ 0, ∑ u_i^2 ≤ x_0^2, ∑ v_i^2 ≤ s_0^2`, then `0 ≤ x_0 s_0 + ∑ u_i v_i`. -/
theorem lorentz_self_dual {m : Nat} (x0 s0 : K) (u v : Fin m → K)
    (hx0 : z ≼ x0) (hs0 : z ≼ s0)
    (hxu : sumFin (fun r => u r ⊠ u r) ≼ x0 ⊠ x0)
    (hsv : sumFin (fun r => v r ⊠ v r) ≼ s0 ⊠ s0) :
    z ≼ (x0 ⊠ s0) ⊞ sumFin (fun r => u r ⊠ v r) := by
  let p : K := sumFin (fun r => u r ⊠ v r)
  cases le_total z p with
  | inl hp =>
    exact add_nonneg (mul_nonneg hx0 hs0) hp
  | inr hp =>
    -- p ≤ 0 => 0 ≤ -p; by Cauchy-Schwarz, (-p)^2 = p^2 ≤ (∑ u^2)(∑ v^2) ≤ x0^2 s0^2 = (x0 s0)^2
    have hnp : z ≼ ⊝p := neg_nonneg_of_nonpos hp
    have hxs : z ≼ x0 ⊠ s0 := mul_nonneg hx0 hs0
    have hcs : p ⊠ p ≼ sumFin (fun r => u r ⊠ u r) ⊠ sumFin (fun r => v r ⊠ v r) :=
      cauchy_schwarz u v
    have hsu_nn : z ≼ sumFin (fun r => u r ⊠ u r) := sumFin_nonneg (fun r => sq_nonneg (u r))
    have hsv_nn : z ≼ sumFin (fun r => v r ⊠ v r) := sumFin_nonneg (fun r => sq_nonneg (v r))
    have hprod : sumFin (fun r => u r ⊠ u r) ⊠ sumFin (fun r => v r ⊠ v r) ≼
        (x0 ⊠ x0) ⊠ (s0 ⊠ s0) :=
      le_trans (mul_le_mul_of_nonneg_right hsv_nn hxu)
               (mul_le_mul_of_nonneg_left (sq_nonneg x0) hsv)
    have hsq_eq : (x0 ⊠ x0) ⊠ (s0 ⊠ s0) = (x0 ⊠ s0) ⊠ (x0 ⊠ s0) := by
      calc (x0 ⊠ x0) ⊠ (s0 ⊠ s0)
          = x0 ⊠ (x0 ⊠ (s0 ⊠ s0)) := mul_assoc _ _ _
        _ = x0 ⊠ ((x0 ⊠ s0) ⊠ s0) := by rw [← mul_assoc x0 s0 s0]
        _ = x0 ⊠ (s0 ⊠ (x0 ⊠ s0)) := by rw [mul_comm (x0 ⊠ s0) s0]
        _ = (x0 ⊠ s0) ⊠ (x0 ⊠ s0) := (mul_assoc _ _ _).symm
    have hsq : (⊝p) ⊠ (⊝p) ≼ (x0 ⊠ s0) ⊠ (x0 ⊠ s0) := by
      rw [neg_mul_neg, ← hsq_eq]
      exact le_trans hcs hprod
    have hle : ⊝p ≼ x0 ⊠ s0 := le_of_sq_le_sq_of_nonneg hnp hxs hsq
    have hadd := add_le_add_right p hle
    rw [neg_add] at hadd
    exact hadd

/-- Slice summation `∑_{i=0}^{len-1} f(off + i)`. -/
def sumRange {n : Nat} (off len : Nat) (hBound : off + len ≤ n) (f : Fin n → K) : K :=
  sumFin (fun i : Fin len => f ⟨off + i.val, by omega⟩)

theorem sumRange_full {n : Nat} (f : Fin n → K) :
    sumRange 0 n (by omega) f = sumFin f := by
  unfold sumRange
  apply sumFin_congr; intro i
  congr 1; exact Fin.ext (Nat.zero_add i.val)

theorem sumRange_split {n : Nat} (off a b : Nat) (h : off + (a + b) ≤ n) (f : Fin n → K) :
    sumRange off (a + b) h f =
      sumRange off a (by omega) f ⊞ sumRange (off + a) b (by omega) f := by
  induction b with
  | zero =>
    unfold sumRange
    rw [sumFin_zero, add_zero]
    apply sumFin_congr; intro i; rfl
  | succ b' ih =>
    have hsub := ih (by omega)
    unfold sumRange at hsub ⊢
    rw [sumFin_succ, sumFin_succ, ← add_assoc]
    have h1 : (sumFin fun i : Fin (a + b') => f ⟨off + i.castSucc.val, by omega⟩) =
        (sumFin fun i : Fin a => f ⟨off + i.val, by omega⟩) ⊞
        (sumFin fun i : Fin b' => f ⟨off + a + i.castSucc.val, by omega⟩) :=
      (sumFin_congr (fun _ => rfl)).trans hsub
    have h2 : f ⟨off + (Fin.last (a + b')).val, by omega⟩ =
        f ⟨off + a + (Fin.last b').val, by omega⟩ :=
      congrArg f (Fin.ext (by simp [Fin.last]; omega))
    exact congr (congrArg add h1) h2

/-- Slice Lorentz-cone membership at offset `off` with dimension `k`. -/
def InLorentzSlice (off k : Nat) {n : Nat} (x : Fin n → K) : Prop :=
  match k with
  | 0 => True
  | m + 1 =>
    ∀ (h0 : off < n) (hEnd : off + (m + 1) ≤ n),
      let t := x ⟨off, h0⟩
      z ≼ t ∧
      sumFin (fun r : Fin m =>
        let xr := x ⟨off + 1 + r.val, by omega⟩
        xr ⊠ xr) ≼ t ⊠ t

/-- Product of Lorentz cones starting at `off`. -/
def InConeList (off : Nat) : List Nat → {n : Nat} → (Fin n → K) → Prop
  | [], _, _ => True
  | k :: ks, _, x => InLorentzSlice off k x ∧ InConeList (off + k) ks x

/-- Full SOCP product-cone membership `x ∈ ℝ_+^{nLin} × ∏ L_{k_q}`. -/
def InProductCone (nLin : Nat) (coneDims : List Nat) {n : Nat} (x : Fin n → K) : Prop :=
  (nLin + sumConeDims coneDims = n) ∧
  (∀ j : Fin n, j.val < nLin → z ≼ x j) ∧
  InConeList nLin coneDims x

theorem coneList_self_dual {n : Nat} (off : Nat) (coneDims : List Nat)
    (hEnd : off + sumConeDims coneDims ≤ n)
    (x s : Fin n → K)
    (hx : InConeList off coneDims x) (hs : InConeList off coneDims s) :
    z ≼ sumRange off (sumConeDims coneDims) hEnd (fun j => x j ⊠ s j) := by
  induction coneDims generalizing off with
  | nil =>
    unfold sumConeDims sumRange
    rw [sumFin_zero]
    exact le_refl z
  | cons k ks ih =>
    rcases hx with ⟨hxk, hxks⟩
    rcases hs with ⟨hsk, hsks⟩
    have hsplit := sumRange_split off k (sumConeDims ks) hEnd (fun j => x j ⊠ s j)
    change z ≼ sumRange off (k + sumConeDims ks) hEnd (fun j => x j ⊠ s j)
    rw [hsplit]
    apply add_nonneg
    · cases k with
      | zero =>
        unfold sumRange; rw [sumFin_zero]; exact le_refl z
      | succ m =>
        have h0 : off < n := by unfold sumConeDims at hEnd; omega
        have hkEnd : off + (m + 1) ≤ n := by unfold sumConeDims at hEnd; omega
        have hx0 := hxk h0 hkEnd
        have hs0 := hsk h0 hkEnd
        unfold sumRange
        rw [sumFin_succ_front]
        dsimp only
        have hhead : x ⟨off + 0, by omega⟩ ⊠ s ⟨off + 0, by omega⟩ = x ⟨off, h0⟩ ⊠ s ⟨off, h0⟩ := by
          congr 1 <;> exact congrArg _ (Fin.ext (Nat.add_zero off))
        rw [hhead]
        have htail :
            sumFin (fun i : Fin m => x ⟨off + i.succ.val, by omega⟩ ⊠ s ⟨off + i.succ.val, by omega⟩) =
            sumFin (fun r : Fin m => x ⟨off + 1 + r.val, by omega⟩ ⊠ s ⟨off + 1 + r.val, by omega⟩) := by
          apply sumFin_congr; intro r
          have heq : off + r.succ.val = off + 1 + r.val := by simp [Fin.succ]; omega
          congr 1 <;> exact congrArg _ (Fin.ext heq)
        rw [htail]
        exact lorentz_self_dual (x ⟨off, h0⟩) (s ⟨off, h0⟩)
          (fun r : Fin m => x ⟨off + 1 + r.val, by omega⟩)
          (fun r : Fin m => s ⟨off + 1 + r.val, by omega⟩)
          hx0.1 hs0.1 hx0.2 hs0.2
    · exact ih (off + k) (by unfold sumConeDims at hEnd; omega) hxks hsks

/-- Product cone self-duality: `x ∈ K ∧ s ∈ K → 0 ≤ x^T s` over ANY ordered field `K`. -/
theorem productCone_self_dual {n : Nat} (nLin : Nat) (coneDims : List Nat)
    (x s : Fin n → K)
    (hx : InProductCone nLin coneDims x) (hs : InProductCone nLin coneDims s) :
    z ≼ dotFin x s := by
  rcases hx with ⟨hDim, hxLin, hxCones⟩
  rcases hs with ⟨_, hsLin, hsCones⟩
  unfold dotFin
  rw [← sumRange_full (fun j => x j ⊠ s j)]
  have hBound : 0 + (nLin + sumConeDims coneDims) ≤ n := by omega
  have heq : sumRange 0 n (by omega) (fun j => x j ⊠ s j) =
      sumRange 0 (nLin + sumConeDims coneDims) hBound (fun j => x j ⊠ s j) := by
    subst hDim; rfl
  rw [heq, sumRange_split 0 nLin (sumConeDims coneDims) hBound]
  apply add_nonneg
  · unfold sumRange
    apply sumFin_nonneg; intro i
    have hi : 0 + i.val < nLin := by have := i.isLt; omega
    exact mul_nonneg (hxLin ⟨0 + i.val, by omega⟩ hi)
                     (hsLin ⟨0 + i.val, by omega⟩ hi)
  · have hEnd : nLin + sumConeDims coneDims ≤ n := by omega
    have hshift : sumRange (0 + nLin) (sumConeDims coneDims) (by omega) (fun j => x j ⊠ s j) =
        sumRange nLin (sumConeDims coneDims) hEnd (fun j => x j ⊠ s j) := by
      unfold sumRange
      apply sumFin_congr; intro i
      have hi : (⟨0 + nLin + i.val, by omega⟩ : Fin n) = ⟨nLin + i.val, by omega⟩ :=
        Fin.ext (by simp)
      rw [hi]
    rw [hshift]
    exact coneList_self_dual nLin coneDims hEnd x s hxCones hsCones

/-- Primal SOCP feasibility: `A x = b` and `x ∈ K`. -/
def IsSOCPFeasible (m n nLin : Nat) (coneDims : List Nat)
    (Arows : SparseMatQ) (b : List Q) (x : Fin n → K) : Prop :=
  (∀ i : Fin m, matVec (sparseMat m n Arows) x i = vecOfListQ m b i) ∧
  InProductCone nLin coneDims x

end ConeTheory

/-! ## Pure-Kernel Zero-Sqrt Cone Checkers with `SumWitness` Support -/

structure ConeCheckWitness where
  sqSum : Q
  sumW : SumWitness := SumWitness.direct

def checkConeListAux (off : Nat) (v : List Q) : List Nat → List ConeCheckWitness → Bool
  | [], _ => true
  | k :: ks, ws =>
    match k with
    | 0 => checkConeListAux off v ks ws
    | m + 1 =>
      let t := listGetQ v off
      let terms := finList m (fun r =>
        let xr := listGetQ v (off + 1 + r.val)
        Q.mul xr xr)
      let okHead :=
        match ws with
        | [] => Q.nonnegb t && Q.leb (sumListQRaw terms) (Q.mul t t)
        | w :: _ => Q.nonnegb t && checkSumWith terms w.sqSum w.sumW && Q.leb w.sqSum (Q.mul t t)
      let restWs := match ws with | [] => [] | _ :: tl => tl
      okHead && checkConeListAux (off + (m + 1)) v ks restWs

theorem checkConeListAux_sound {K : Type u} [OrderedField K]
    (n off : Nat) (v : List Q) (dims : List Nat) (ws : List ConeCheckWitness)
    (h : checkConeListAux off v dims ws = true) :
    InConeList (K := K) off dims (vecOfListQ n v) := by
  induction dims generalizing off ws with
  | nil => trivial
  | cons k ks ih =>
    cases k with
    | zero =>
      simp only [checkConeListAux] at h
      exact ⟨trivial, ih off ws h⟩
    | succ m =>
      simp only [checkConeListAux, Bool.and_eq_true] at h
      rcases h with ⟨hHead, hTail⟩
      constructor
      · intro h0 hEnd
        cases ws with
        | nil =>
          simp only [Bool.and_eq_true] at hHead
          refine ⟨ofQ_nonneg_of_nonnegb hHead.1, ?_⟩
          have hle := ofQ_le_of_leb (K := K) hHead.2
          rw [ofQ_sumListQRaw, sumListQ_finList, ofQ_mul] at hle
          have hcongr :
              sumFin (fun r : Fin m =>
                ofQ (K := K) (Q.mul (listGetQ v (off + 1 + r.val)) (listGetQ v (off + 1 + r.val)))) =
              sumFin (fun r : Fin m =>
                vecOfListQ (K := K) n v ⟨off + 1 + r.val, by omega⟩ ⊠
                vecOfListQ n v ⟨off + 1 + r.val, by omega⟩) := by
            apply sumFin_congr; intro r
            rw [ofQ_mul]; rfl
          rw [← hcongr]
          exact hle
        | cons w restWs =>
          simp only [Bool.and_eq_true] at hHead
          rcases hHead with ⟨⟨ht, hSum⟩, hLe⟩
          refine ⟨ofQ_nonneg_of_nonnegb ht, ?_⟩
          have hs := checkSumWith_sound (K := K) _ w.sqSum w.sumW hSum
          rw [sumListQ_finList] at hs
          have hle := ofQ_le_of_leb (K := K) hLe
          rw [ofQ_mul, ← hs] at hle
          have hcongr :
              sumFin (fun r : Fin m =>
                ofQ (K := K) (Q.mul (listGetQ v (off + 1 + r.val)) (listGetQ v (off + 1 + r.val)))) =
              sumFin (fun r : Fin m =>
                vecOfListQ (K := K) n v ⟨off + 1 + r.val, by omega⟩ ⊠
                vecOfListQ n v ⟨off + 1 + r.val, by omega⟩) := by
            apply sumFin_congr; intro r
            rw [ofQ_mul]; rfl
          rw [← hcongr]
          exact hle
      · exact ih (off + (m + 1)) _ hTail

def checkInProductCone (n nLin : Nat) (coneDims : List Nat) (v : List Q)
    (ws : List ConeCheckWitness) : Bool :=
  decide (nLin + sumConeDims coneDims = n) &&
  allFin nLin (fun j => Q.nonnegb (listGetQ v j.val)) &&
  checkConeListAux nLin v coneDims ws

theorem checkInProductCone_sound {K : Type u} [OrderedField K]
    (n nLin : Nat) (coneDims : List Nat) (v : List Q) (ws : List ConeCheckWitness)
    (h : checkInProductCone n nLin coneDims v ws = true) :
    InProductCone (K := K) nLin coneDims (vecOfListQ n v) := by
  simp only [checkInProductCone, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hDim, hLin⟩, hCones⟩
  refine ⟨hDim, ?_, checkConeListAux_sound n nLin v coneDims ws hCones⟩
  intro j hj
  have h1 := allFin_sound hLin ⟨j.val, hj⟩
  exact ofQ_nonneg_of_nonnegb h1

/-! ### 1. Exact SOCP Primal+Dual Bracket & Optimality (`OPTIMAL`) -/

structure SOCPOptCert where
  m : Nat
  n : Nat
  nLin : Nat
  coneDims : List Nat
  x : List Q
  y : List Q
  s : List Q
  aty : List Q
  pObj : Q
  dObj : Q
  xCones : List ConeCheckWitness := []
  sCones : List ConeCheckWitness := []
  axSums : Option (List SumWitness) := none
  atySums : Option (List SumWitness) := none
  pObjSum : SumWitness := SumWitness.direct
  dObjSum : SumWitness := SumWitness.direct

def SOCPOptCert.checkOptimal (Arows : SparseMatQ) (b c : List Q) (cert : SOCPOptCert) : Bool :=
  checkInProductCone cert.n cert.nLin cert.coneDims cert.x cert.xCones &&
  checkInProductCone cert.n cert.nLin cert.coneDims cert.s cert.sCones &&
  checkSparseMatVec cert.m cert.n Arows cert.x b cert.axSums &&
  checkSparseMatTransVec cert.m cert.n Arows cert.y cert.aty cert.atySums &&
  allFin cert.n (fun j =>
    Q.eqb (Q.add (listGetQ cert.aty j.val) (listGetQ cert.s j.val)) (listGetQ c j.val)) &&
  checkDotEq cert.n c cert.x cert.pObj cert.pObjSum &&
  checkDotEq cert.m b cert.y cert.dObj cert.dObjSum &&
  Q.leb cert.dObj cert.pObj

/-- Theorem SOCP-1: Pure-kernel certified SOCP PRIMAL+DUAL OPTIMALITY BRACKET `[dObj, pObj]`
    over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    1. `x*` is SOCP-feasible with `c^T x* = pObj` (exact upper bound on `p*`),
    2. Every SOCP-feasible `x'` satisfies `dObj ≤ c^T x'` (exact lower bound on `p*`),
    3. `dObj ≤ pObj` (exact optimality `p* = dObj = pObj` whenever `dObj = pObj`). -/
theorem SOCPOptCert.checkOptimal_sound {K : Type u} [OrderedField K]
    (Arows : SparseMatQ) (b c : List Q) (cert : SOCPOptCert)
    (hOk : SOCPOptCert.checkOptimal Arows b c cert = true) :
    (IsSOCPFeasible (K := K) cert.m cert.n cert.nLin cert.coneDims Arows b (vecOfListQ cert.n cert.x) ∧
      dotFin (vecOfListQ (K := K) cert.n c) (vecOfListQ cert.n cert.x) = ofQ cert.pObj) ∧
    (∀ x' : Fin cert.n → K,
      IsSOCPFeasible cert.m cert.n cert.nLin cert.coneDims Arows b x' →
      ofQ cert.dObj ≼ dotFin (vecOfListQ cert.n c) x') ∧
    (ofQ (K := K) cert.dObj ≼ ofQ cert.pObj) := by
  simp only [SOCPOptCert.checkOptimal, Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨hKx, hKs⟩, hAx⟩, hAty⟩, hStat⟩, hPobj⟩, hDobj⟩, hLe⟩
  have hxCone := checkInProductCone_sound (K := K) cert.n cert.nLin cert.coneDims cert.x cert.xCones hKx
  have hsCone := checkInProductCone_sound (K := K) cert.n cert.nLin cert.coneDims cert.s cert.sCones hKs
  have hxAx := checkSparseMatVec_sound (K := K) cert.m cert.n Arows cert.x b cert.axSums hAx
  have hAtyEq := checkSparseMatTransVec_sound (K := K) cert.m cert.n Arows cert.y cert.aty cert.atySums hAty
  have hPobjEq := checkDotEq_sound (K := K) cert.n c cert.x cert.pObj cert.pObjSum hPobj
  have hDobjEq := checkDotEq_sound (K := K) cert.m b cert.y cert.dObj cert.dObjSum hDobj
  refine ⟨⟨⟨hxAx, hxCone⟩, hPobjEq⟩, ?_, ofQ_le_of_leb hLe⟩
  intro x' ⟨hx'Ax, hx'Cone⟩
  have hcEq : ∀ j : Fin cert.n,
      vecOfListQ (K := K) cert.n c j =
      matVec (matTrans (sparseMat cert.m cert.n Arows)) (vecOfListQ cert.m cert.y) j ⊞
      vecOfListQ cert.n cert.s j := by
    intro j
    have hst := ofQ_eq_of_eqb (K := K) (allFin_sound hStat j)
    rw [ofQ_add (K := K)] at hst
    rw [hAtyEq j]
    exact hst.symm
  rw [dotFin_congr_left hcEq, dotFin_add_left, ← dotFin_matVec_adj]
  have hyAx : dotFin (vecOfListQ (K := K) cert.m cert.y) (matVec (sparseMat cert.m cert.n Arows) x') =
      ofQ cert.dObj := by
    rw [dotFin_congr_right hx'Ax, dotFin_comm, hDobjEq]
  rw [hyAx]
  have hsx : z ≼ dotFin (vecOfListQ (K := K) cert.n cert.s) x' := by
    rw [dotFin_comm]
    exact productCone_self_dual cert.nLin cert.coneDims x' (vecOfListQ cert.n cert.s) hx'Cone hsCone
  have hadd := add_le_add_left (ofQ (K := K) cert.dObj) hsx
  rw [add_zero] at hadd
  exact hadd

/-! ### 2. Exact Conic Farkas SOCP Infeasibility (`INFEASIBLE`) -/

structure SOCPInfeasCert where
  m : Nat
  n : Nat
  nLin : Nat
  coneDims : List Nat
  y : List Q
  s : List Q
  aty : List Q
  byVal : Q
  sCones : List ConeCheckWitness := []
  atySums : Option (List SumWitness) := none
  bySum : SumWitness := SumWitness.direct

def SOCPInfeasCert.checkInfeasible (Arows : SparseMatQ) (b : List Q) (cert : SOCPInfeasCert) : Bool :=
  checkSparseMatTransVec cert.m cert.n Arows cert.y cert.aty cert.atySums &&
  allFin cert.n (fun j => Q.eqb (listGetQ cert.s j.val) (Q.neg (listGetQ cert.aty j.val))) &&
  checkInProductCone cert.n cert.nLin cert.coneDims cert.s cert.sCones &&
  checkDotEq cert.m b cert.y cert.byVal cert.bySum &&
  Q.posb cert.byVal

/-- Theorem SOCP-2: Pure-kernel certified CONIC FARKAS SOCP INFEASIBILITY over ANY ordered field `K`. -/
theorem SOCPInfeasCert.checkInfeasible_sound {K : Type u} [OrderedField K]
    (Arows : SparseMatQ) (b : List Q) (cert : SOCPInfeasCert)
    (hOk : SOCPInfeasCert.checkInfeasible Arows b cert = true) :
    ¬ ∃ x : Fin cert.n → K,
      IsSOCPFeasible cert.m cert.n cert.nLin cert.coneDims Arows b x := by
  simp only [SOCPInfeasCert.checkInfeasible, Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨⟨hAty, hSneg⟩, hKs⟩, hBy⟩, hPos⟩
  have hAtyEq := checkSparseMatTransVec_sound (K := K) cert.m cert.n Arows cert.y cert.aty cert.atySums hAty
  have hsCone := checkInProductCone_sound (K := K) cert.n cert.nLin cert.coneDims cert.s cert.sCones hKs
  have hByEq := checkDotEq_sound (K := K) cert.m b cert.y cert.byVal cert.bySum hBy
  have hByPos : z ≺ ofQ (K := K) cert.byVal := ofQ_pos_of_posb hPos
  rintro ⟨x, hxAx, hxCone⟩
  have hsx_nonneg : z ≼ dotFin (vecOfListQ (K := K) cert.n cert.s) x := by
    rw [dotFin_comm]
    exact productCone_self_dual cert.nLin cert.coneDims x (vecOfListQ cert.n cert.s) hxCone hsCone
  have hsEq : ∀ j : Fin cert.n,
      vecOfListQ (K := K) cert.n cert.s j =
      ⊝(matVec (matTrans (sparseMat cert.m cert.n Arows)) (vecOfListQ cert.m cert.y) j) := by
    intro j
    have h1 := ofQ_eq_of_eqb (K := K) (allFin_sound hSneg j)
    rw [ofQ_neg (K := K)] at h1
    rw [hAtyEq j]
    exact h1
  have hsx_neg : dotFin (vecOfListQ (K := K) cert.n cert.s) x = ⊝(ofQ (K := K) cert.byVal) := by
    rw [dotFin_congr_left hsEq, dotFin_neg_left, ← dotFin_matVec_adj,
        dotFin_congr_right hxAx, dotFin_comm, hByEq]
  rw [hsx_neg] at hsx_nonneg
  have hle0 : ofQ (K := K) cert.byVal ≼ z := by
    have h1 := neg_le_neg hsx_nonneg
    rw [neg_neg, neg_zero] at h1
    exact h1
  exact not_le_of_lt hByPos hle0

end FacetEx
