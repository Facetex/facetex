/-
FacetExLean/PolytopePSD.lean
============================
Zero-trust pure-kernel Polytope / Simplex PSD-Exclusion soundness
(`FacetEx-PolytopePSD-Cert-v1`), supporting BOTH rank-1 (`w w^T`) and
general higher-rank PSD spectraplex witnesses (`W >= 0` via `LDLCert`).
Valid over ANY ordered field `K` (`ℚ`, `ℝ`, ...) with ZERO square roots!
-/
import FacetExLean.LDL

namespace FacetEx
open OF

section IntervalHelpers

/-- Unpack an upper-triangular flat list of length `n*(n+1)/2` into a full `n × n` symmetric matrix. -/
def upperTriIndex (n i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  -- offset of row a is a*n - a*(a-1)/2 = (a * (2*n - a + 1)) / 2 ... wait:
  -- sum_{r=0}^{a-1} (n - r) = a * n - a * (a - 1) / 2
  a * n - (a * (a - 1)) / 2 + (b - a)

def unpackUpper (n : Nat) (arr : List Q) : List (List Q) :=
  (List.range n).map (fun i =>
    (List.range n).map (fun j => listGetQ arr (upperTriIndex n i j)))

/-- Entrywise interval matrix enclosure: `M_lo ≤ M ≤ M_hi`. -/
def InIntervalBox {K : Type u} [OrderedField K] {n : Nat}
    (Mlo Mhi : List (List Q)) (M : Fin n → Fin n → K) : Prop :=
  ∀ i j : Fin n,
    ofQ (matGetQ Mlo i.val j.val) ≼ M i j ∧ M i j ≼ ofQ (matGetQ Mhi i.val j.val)

/-- Convex combination of `V` symmetric `d × d` matrices with weights `lam`. -/
def convexCombMat {K : Type u} [OrderedField K] {V d : Nat}
    (lam : Fin V → K) (S : Fin V → Fin d → Fin d → K) : Fin d → Fin d → K :=
  fun i j => sumFin (fun k => lam k ⊠ S k i j)

theorem symInner_convexCombMat {K : Type u} [OrderedField K] {V d : Nat}
    (W : Fin d → Fin d → K) (lam : Fin V → K) (S : Fin V → Fin d → Fin d → K) :
    symInner W (convexCombMat lam S) = sumFin (fun k => lam k ⊠ symInner W (S k)) := by
  unfold symInner convexCombMat
  calc sumFin (fun i => sumFin (fun j => W i j ⊠ sumFin (fun k => lam k ⊠ S k i j)))
      = sumFin (fun i => sumFin (fun j => sumFin (fun k => lam k ⊠ (W i j ⊠ S k i j)))) := by
          apply sumFin_congr; intro i; apply sumFin_congr; intro j
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro k
          rw [← mul_assoc, mul_comm (W i j) (lam k), mul_assoc]
    _ = sumFin (fun i => sumFin (fun k => sumFin (fun j => lam k ⊠ (W i j ⊠ S k i j)))) := by
          apply sumFin_congr; intro i; exact sumFin_swap _
    _ = sumFin (fun k => sumFin (fun i => sumFin (fun j => lam k ⊠ (W i j ⊠ S k i j)))) :=
          sumFin_swap _
    _ = sumFin (fun k => lam k ⊠ sumFin (fun i => sumFin (fun j => W i j ⊠ S k i j))) := by
          apply sumFin_congr; intro k
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro i
          exact sumFin_mul_left (lam k) _

def intervalEntryUB (w lo hi : Q) : Q :=
  if Q.nonnegb w then Q.mul w hi else Q.mul w lo

theorem intervalEntryUB_sound {K : Type u} [OrderedField K]
    (w lo hi : Q) (s : K)
    (hlo : ofQ lo ≼ s) (hhi : s ≼ ofQ hi) :
    ofQ w ⊠ s ≼ ofQ (intervalEntryUB w lo hi) := by
  unfold intervalEntryUB
  cases hw : Q.nonnegb w
  · simp only [Bool.false_eq_true, ↓reduceIte, ofQ_mul]
    have hwn : w.num < (0 : Int) := by
      unfold Q.nonnegb at hw
      simp [decide_eq_false_iff_not] at hw
      omega
    have hwle : ofQ (K := K) w ≼ z := (ofQ_neg_of_negb (by unfold Q.negb; exact decide_eq_true hwn)).1
    exact mul_le_mul_of_nonpos_left hwle hlo
  · simp only [↓reduceIte, ofQ_mul]
    have hwge : z ≼ ofQ (K := K) w := ofQ_nonneg_of_nonnegb hw
    exact mul_le_mul_of_nonneg_left hwge hhi

end IntervalHelpers

/-! ## `FacetEx-PolytopePSD-Cert-v1` Structure & Pure-Kernel Soundness -/

inductive PolytopeWitness where
  | rank1 (w : List Q) : PolytopeWitness
  | psdMatrix (W : List (List Q)) (ldl : LDLCert) : PolytopeWitness
  deriving Repr, DecidableEq

structure PolytopePSDCert where
  d            : Nat
  nVerts       : Nat
  witness      : PolytopeWitness
  vertexUBs    : List Q
  vertexSums   : Option (List SumWitness) := none
  maxUB        : Q
  deriving Repr, DecidableEq

namespace PolytopePSDCert

def witnessMatQ (d : Nat) : PolytopeWitness → List (List Q)
  | PolytopeWitness.rank1 w =>
    (List.range d).map (fun i =>
      (List.range d).map (fun j => Q.mul (listGetQ w i) (listGetQ w j)))
  | PolytopeWitness.psdMatrix W _ => W

def getVertSum (opt : Option (List SumWitness)) (k : Nat) : SumWitness :=
  match opt with
  | none => SumWitness.direct
  | some xs =>
    match xs[k]? with
    | none => SumWitness.direct
    | some sw => sw

def checkWitnessPSD (d : Nat) : PolytopeWitness → Bool
  | PolytopeWitness.rank1 _ => true
  | PolytopeWitness.psdMatrix W ldl => LDLCert.checkPSD d W ldl

def vertexEntryTerms (d : Nat) (W Slo Shi : List (List Q)) : List Q :=
  (finList d (fun i => finList d (fun j =>
    intervalEntryUB (matGetQ W i.val j.val) (matGetQ Slo i.val j.val) (matGetQ Shi i.val j.val)))).flatten

def checkPolytope (SloVerts ShiVerts : List (List (List Q))) (cert : PolytopePSDCert) : Bool :=
  let d := cert.d
  let V := cert.nVerts
  let W := witnessMatQ d cert.witness
  checkWitnessPSD d cert.witness &&
  Q.negb cert.maxUB &&
  allFin V (fun k =>
    match SloVerts[k.val]?, ShiVerts[k.val]? with
    | some Slo, some Shi =>
      let uk := listGetQ cert.vertexUBs k.val
      checkSumWith (vertexEntryTerms d W Slo Shi) uk (getVertSum cert.vertexSums k.val) &&
      Q.leb uk cert.maxUB
    | _, _ => false)

theorem sumListQ_flatten_finList {K : Type u} [OrderedField K] {m n : Nat}
    (f : Fin m → Fin n → Q) :
    sumListQ (K := K) (finList m (fun i => finList n (fun j => f i j))).flatten =
    sumFin (fun i => sumFin (fun j => ofQ (f i j))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold finList
    rw [List.flatten_cons, sumListQ_append, sumListQ_finList, ih, sumFin_succ_front]

theorem checkWitnessPSD_symInner_nonneg {K : Type u} [OrderedField K]
    (d : Nat) (w : PolytopeWitness) (h : checkWitnessPSD d w = true)
    {X : Fin d → Fin d → K} (hX : IsPSD X) :
    z ≼ symInner (matOfListQ (K := K) d (witnessMatQ d w)) X := by
  cases w with
  | rank1 wv =>
    have hEq : matOfListQ (K := K) d (witnessMatQ d (PolytopeWitness.rank1 wv)) =
               fun i j => vecOfListQ d wv i ⊠ vecOfListQ d wv j := by
      funext i j
      unfold matOfListQ witnessMatQ vecOfListQ
      have hget : matGetQ ((List.range d).map (fun r =>
          (List.range d).map (fun c => Q.mul (listGetQ wv r) (listGetQ wv c)))) i.val j.val =
          Q.mul (listGetQ wv i.val) (listGetQ wv j.val) := by
        -- Clean index lemma via listGetQ / matGetQ on List.range map
        have hlist : ∀ {α : Type} (xs : List α) (f : α → Q) (k : Nat) (hk : k < xs.length),
            listGetQ (xs.map f) k = f (xs[k]'hk) := by
          intro α xs f k hk
          induction xs generalizing k with
          | nil => cases hk
          | cons a as ih =>
            cases k with
            | zero => rfl
            | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
        have hmat : ∀ (rows : List (List Q)) (r c : Nat) (hr : r < rows.length),
            matGetQ rows r c = listGetQ (rows[r]'hr) c := by
          intro rows r c hr
          induction rows generalizing r with
          | nil => cases hr
          | cons a as ih =>
            cases r with
            | zero => rfl
            | succ r' => exact ih r' (Nat.lt_of_succ_lt_succ hr)
        have hlen : ((List.range d).map (fun r =>
            (List.range d).map (fun c => Q.mul (listGetQ wv r) (listGetQ wv c)))).length = d := by
          simp
        rw [hmat _ i.val j.val (by rw [hlen]; exact i.isLt)]
        simp only [List.getElem_map, List.getElem_range]
        rw [hlist (List.range d) _ j.val (by simp [j.isLt])]
        simp [List.getElem_range]
      rw [hget, ofQ_mul]
    rw [hEq, symInner_rank1]
    exact hX (vecOfListQ d wv)
  | psdMatrix W ldl =>
    exact LDLCert.checkPSD_symInner_nonneg d W ldl h hX

/-- Master Soundness Theorem for `FacetEx-PolytopePSD-Cert-v1`:
    Proves `conv(⋃_k [S_lo^(k), S_hi^(k)]) ∩ S_+^d = ∅` over ANY ordered field `K` (`ℚ`, `ℝ`, ...)! -/
theorem checkPolytope_sound {K : Type u} [OrderedField K]
    (SloVerts ShiVerts : List (List (List Q))) (cert : PolytopePSDCert)
    (h : checkPolytope SloVerts ShiVerts cert = true)
    (lam : Fin cert.nVerts → K)
    (hNonneg : ∀ k, z ≼ lam k) (hSum : sumFin lam = o)
    (S : Fin cert.nVerts → Fin cert.d → Fin cert.d → K)
    (hBox : ∀ k : Fin cert.nVerts,
      ∀ Slo Shi, SloVerts[k.val]? = some Slo → ShiVerts[k.val]? = some Shi →
      InIntervalBox Slo Shi (S k)) :
    ¬ IsPSD (convexCombMat lam S) := by
  unfold checkPolytope at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hW, hMaxNeg⟩, hVerts⟩
  intro hPSD
  let Wk : Fin cert.d → Fin cert.d → K := matOfListQ cert.d (witnessMatQ cert.d cert.witness)
  -- 1. Since convexCombMat lam S is PSD and W is PSD, <W, conv(S)> ≥ 0
  have hGe : z ≼ symInner Wk (convexCombMat lam S) :=
    checkWitnessPSD_symInner_nonneg cert.d cert.witness hW hPSD
  -- 2. For every vertex k, <W, S k> ≤ maxUB
  have hVertLe : ∀ k : Fin cert.nVerts, symInner Wk (S k) ≼ ofQ cert.maxUB := by
    intro k
    have hk := allFin_sound hVerts k
    cases hlo : SloVerts[k.val]? with
    | none => simp [hlo] at hk
    | some Slo =>
      cases hhi : ShiVerts[k.val]? with
      | none => simp [hlo, hhi] at hk
      | some Shi =>
        simp only [hlo, hhi, Bool.and_eq_true] at hk
        have hsum_eq := checkSumWith_sound (K := K) _ _ _ hk.1
        unfold vertexEntryTerms at hsum_eq
        rw [sumListQ_flatten_finList] at hsum_eq
        have hboxk := hBox k Slo Shi hlo hhi
        have hInnerLe : symInner Wk (S k) ≼ ofQ (listGetQ cert.vertexUBs k.val) := by
          rw [← hsum_eq]
          unfold symInner
          exact sumFin_le_sumFin (fun i => sumFin_le_sumFin (fun j =>
            intervalEntryUB_sound _ _ _ _ (hboxk i j).1 (hboxk i j).2))
        exact le_trans hInnerLe (ofQ_le_of_leb hk.2)
  -- 3. Therefore <W, conv(S)> = ∑_k lam_k <W, S_k> ≤ (∑_k lam_k) * maxUB = maxUB < 0
  have hLeMax : symInner Wk (convexCombMat lam S) ≼ ofQ cert.maxUB := by
    rw [symInner_convexCombMat]
    have h1 : sumFin (fun k => lam k ⊠ symInner Wk (S k)) ≼
              sumFin (fun k => lam k ⊠ ofQ cert.maxUB) :=
      sumFin_le_sumFin (fun k => mul_le_mul_of_nonneg_left (hNonneg k) (hVertLe k))
    rw [sumFin_mul_right, hSum, one_mul] at h1
    exact h1
  have hLt0 : symInner Wk (convexCombMat lam S) ≺ z :=
    lt_of_le_of_lt hLeMax (ofQ_neg_of_negb hMaxNeg)
  exact not_le_of_lt hLt0 hGe

end PolytopePSDCert
end FacetEx
