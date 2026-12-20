/-
FacetExLean/BinaryILP.lean
==========================
Pure-kernel soundness theorems for Exact 0-1 Binary / Mixed-Binary ILP
Branch-and-Cut Proof Certificates (`FacetEx-ILP-Cert-v1`), valid simultaneously
over ANY ordered field `[OrderedField K]` (`ℚ`, `ℝ`, ...):
  - `BinaryILPCert.checkOptimal_sound`    : Exact primal feasibility + global optimality
                                            via root CG cuts, LP-to-Mod-p row lifts, and
                                            complete recursive Branch-and-Cut proof tree
  - `BinaryILPCert.checkInfeasible_sound` : Exact global infeasibility over `K^n`

Zero Mathlib, zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/
import FacetExLean.HybridModP

namespace FacetEx
open OF

/-! ## Mixed-Binary ILP Feasibility & Bound-Tightening Helpers -/

section BinaryILPTheory

variable {K : Type u} [OrderedField K]

/-- Mixed-binary ILP feasibility over ANY ordered field `K`:
    - `x` satisfies the bounded LP `A x = b`, `lb ≤ x ≤ ub`,
    - Every variable `j ∈ binVars` is binary (`xInt j ∈ {0, 1}` and `x j = ofInt (xInt j)`),
    - `xInt` satisfies all modular linear congruences `mpSys` mod `p`. -/
def IsBinaryILPFeasible (m n : Nat) (Arows : SparseMatQ) (b : List Q)
    (lb ub : List (Option Q)) (binVars : List Nat)
    (p : Int) (mpSys : ModPSystem)
    (x : Fin n → K) (xInt : Fin n → Int) : Prop :=
  IsLPFeasible m n Arows b lb ub x ∧
  (∀ j : Fin n, memNat j.val binVars = true → (xInt j = 0 ∨ xInt j = 1) ∧ x j = ofInt (xInt j)) ∧
  SatModP p mpSys xInt

end BinaryILPTheory

/-- Update element `idx` of a `List (Option Q)` (no-op if `idx ≥ length`). -/
def listSetOptQ : List (Option Q) → Nat → Option Q → List (Option Q)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: listSetOptQ xs i v

theorem optGetQ_listSetOptQ (xs : List (Option Q)) (idx j : Nat) (v : Option Q)
    (hidx : idx < xs.length) :
    optGetQ (listSetOptQ xs idx v) j = if j = idx then v else optGetQ xs j := by
  induction xs generalizing idx j with
  | nil => cases hidx
  | cons x rest ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => simp [listSetOptQ, optGetQ]
      | succ j' => simp [listSetOptQ, optGetQ]
    | succ idx' =>
      cases j with
      | zero => simp [listSetOptQ, optGetQ]
      | succ j' =>
        simp only [listSetOptQ, optGetQ]
        have hidx' : idx' < rest.length := Nat.lt_of_succ_lt_succ hidx
        rw [ih idx' j' hidx']
        by_cases h : j' = idx'
        · subst h; simp
        · simp [h]

theorem listSetOptQ_length (xs : List (Option Q)) (idx : Nat) (v : Option Q) :
    (listSetOptQ xs idx v).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x rest ih =>
    cases idx with
    | zero => rfl
    | succ idx' => simp [listSetOptQ, ih]

def tightenLb (lb : List (Option Q)) (col : Nat) (v : Q) : List (Option Q) :=
  let nv := match optGetQ lb col with
    | none => some v
    | some old => some (if Q.ltb old v then v else old)
  listSetOptQ lb col nv

def tightenUb (ub : List (Option Q)) (col : Nat) (v : Q) : List (Option Q) :=
  let nv := match optGetQ ub col with
    | none => some v
    | some old => some (if Q.ltb v old then v else old)
  listSetOptQ ub col nv

theorem inBounds_tighten {K : Type u} [OrderedField K]
    {n : Nat} (lb ub : List (Option Q)) (col : Nat) (v : Q)
    (hLenL : lb.length = n) (hLenU : ub.length = n) (hcol : col < n)
    (x : Fin n → K) (hBnd : InBounds lb ub x) (hEq : x ⟨col, hcol⟩ = ofQ v) :
    InBounds (tightenLb lb col v) (tightenUb ub col v) x := by
  intro j
  have hbj := hBnd j
  unfold tightenLb tightenUb
  rw [optGetQ_listSetOptQ lb col j.val _ (by omega),
      optGetQ_listSetOptQ ub col j.val _ (by omega)]
  by_cases hj : j.val = col
  · simp only [hj, ↓reduceIte]
    have hxj : x j = ofQ v := by
      have hfin : j = ⟨col, hcol⟩ := Fin.ext hj
      rw [hfin, hEq]
    constructor
    · cases hl : optGetQ lb col with
      | none => rw [hxj]; exact le_refl _
      | some old =>
        cases hlt : Q.ltb old v
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          have h1 := hbj.1; rw [hj, hl] at h1; exact h1
        · simp only [hlt, ↓reduceIte, hxj]; exact le_refl _
    · cases hu : optGetQ ub col with
      | none => rw [hxj]; exact le_refl _
      | some old =>
        cases hlt : Q.ltb v old
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          have h2 := hbj.2; rw [hj, hu] at h2; exact h2
        · simp only [hlt, ↓reduceIte, hxj]; exact le_refl _
  · simp only [hj, ↓reduceIte]
    exact hbj

/-! ## LP Row Integer-to-Mod-p Lift Verification -/

def rowEntryQList (row : SparseRowQ) (j : Nat) : List Q :=
  match row with
  | [] => []
  | (c, v) :: rest => if c = j then v :: rowEntryQList rest j else rowEntryQList rest j

theorem sumListQ_rowEntryQList {K : Type u} [OrderedField K] (row : SparseRowQ) (j : Nat) :
    sumListQ (K := K) (rowEntryQList row j) = rowEntryQ row j := by
  induction row with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    unfold rowEntryQList rowEntryQ
    by_cases h : c = j
    · simp only [h, ↓reduceIte, sumListQ, ih]
    · simp only [h, ↓reduceIte, zero_add, ih]

structure LPIntLift where
  rowIdx   : Nat
  scale    : Int
  cInt     : List Int
  gammaInt : Int

def checkLPIntLift (m n : Nat) (Arows : SparseMatQ) (b : List Q)
    (binVars : List Nat) (lift : LPIntLift) : Bool :=
  let row := rowGet Arows lift.rowIdx
  decide (lift.rowIdx < m) &&
  row.all (fun p => decide (p.1 < n) && memNat p.1 binVars) &&
  allFin n (fun j =>
    let scaled := Q.mul (Q.ofInt lift.scale) (sumListQRaw (rowEntryQList row j.val))
    Q.eqb scaled (Q.ofInt (listGetInt lift.cInt j.val))) &&
  allFin n (fun j => decide (listGetInt lift.cInt j.val = 0) || memNat j.val binVars) &&
  Q.eqb (Q.mul (Q.ofInt lift.scale) (listGetQ b lift.rowIdx)) (Q.ofInt lift.gammaInt)

theorem checkLPIntLift_sound {K : Type u} [OrderedField K]
    (m n : Nat) (Arows : SparseMatQ) (b : List Q) (lb ub : List (Option Q))
    (binVars : List Nat) (p : Int) (mpSys : ModPSystem) (lift : LPIntLift)
    (hOk : checkLPIntLift m n Arows b binVars lift = true)
    (x : Fin n → K) (xInt : Fin n → Int)
    (hFeas : IsBinaryILPFeasible m n Arows b lb ub binVars p mpSys x xInt) :
    SatModP p (mpSys ++ [(denseIntToModPRow n lift.cInt, lift.gammaInt)]) xInt := by
  simp only [checkLPIntLift, Bool.and_eq_true, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨hri, _hRowBin⟩, hCoeff⟩, hCbin⟩, hRhs⟩
  have hRowEq : rowDotQ (K := K) (rowGet Arows lift.rowIdx) x = ofQ (listGetQ b lift.rowIdx) := by
    have hi := hFeas.1.1 ⟨lift.rowIdx, hri⟩
    rw [matVec_sparseMat] at hi
    exact hi
  have hScaled : ofInt (K := K) (dotFinInt (vecOfListInt n lift.cInt) xInt) =
      ofInt lift.scale ⊠ rowDotQ (rowGet Arows lift.rowIdx) x := by
    rw [ofInt_dotFinInt, ← sumFin_rowEntryQ_mul, ← sumFin_mul_left]
    unfold dotFin vecOfListInt
    apply sumFin_congr
    intro j
    have hcj := ofQ_eq_of_eqb (K := K) (allFin_sound hCoeff j)
    rw [ofQ_mul, ofQ_ofInt, ofQ_ofInt, ofQ_sumListQRaw, sumListQ_rowEntryQList] at hcj
    have hbj := allFin_sound hCbin j
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbj
    dsimp only
    cases hbj with
    | inl h0 =>
      rw [h0, ofInt_zero, zero_mul]
      rw [h0, ofInt_zero] at hcj
      rw [← mul_assoc, hcj, zero_mul]
    | inr hmem =>
      have hxj : x j = ofInt (xInt j) := (hFeas.2.1 j hmem).2
      rw [hxj, ← hcj, mul_assoc]
  have hRhsK : ofInt (K := K) lift.scale ⊠ ofQ (listGetQ b lift.rowIdx) = ofInt lift.gammaInt := by
    have h1 := ofQ_eq_of_eqb (K := K) hRhs
    rw [ofQ_mul, ofQ_ofInt, ofQ_ofInt] at h1
    exact h1
  rw [hRowEq, hRhsK] at hScaled
  have hZ : dotFinInt (vecOfListInt n lift.cInt) xInt = lift.gammaInt := ofInt_injective hScaled
  apply satModP_append_one hFeas.2.2
  rw [modPRowDot_denseIntToModPRow, hZ, Int.sub_self]
  exact Int.dvd_zero p

def applyLPIntLifts (m n : Nat) (Arows : SparseMatQ) (b : List Q)
    (binVars : List Nat) (mpSys : ModPSystem) : List LPIntLift → Option ModPSystem
  | [] => some mpSys
  | l :: ls =>
    if checkLPIntLift m n Arows b binVars l then
      applyLPIntLifts m n Arows b binVars (mpSys ++ [(denseIntToModPRow n l.cInt, l.gammaInt)]) ls
    else none

theorem applyLPIntLifts_sound {K : Type u} [OrderedField K]
    (m n : Nat) (Arows : SparseMatQ) (b : List Q) (lb ub : List (Option Q))
    (binVars : List Nat) (p : Int) (mpSys mpOut : ModPSystem) (lifts : List LPIntLift)
    (hOk : applyLPIntLifts m n Arows b binVars mpSys lifts = some mpOut)
    (x : Fin n → K) (xInt : Fin n → Int)
    (hFeas : IsBinaryILPFeasible m n Arows b lb ub binVars p mpSys x xInt) :
    IsBinaryILPFeasible m n Arows b lb ub binVars p mpOut x xInt := by
  induction lifts generalizing mpSys with
  | nil =>
    simp [applyLPIntLifts] at hOk
    subst hOk; exact hFeas
  | cons l ls ih =>
    unfold applyLPIntLifts at hOk
    cases hChk : checkLPIntLift m n Arows b binVars l
    · rw [hChk] at hOk; simp at hOk
    · rw [hChk] at hOk; simp only [↓reduceIte] at hOk
      have hMP' := checkLPIntLift_sound m n Arows b lb ub binVars p mpSys l hChk x xInt hFeas
      exact ih _ hOk ⟨hFeas.1, hFeas.2.1, hMP'⟩

theorem mem_of_memNat (x : Nat) (xs : List Nat) (h : memNat x xs = true) : x ∈ xs := by
  induction xs with
  | nil => simp [memNat] at h
  | cons y ys ih =>
    simp only [memNat, Bool.or_eq_true, decide_eq_true_eq] at h
    cases h with
    | inl heq => subst heq; exact List.Mem.head ys
    | inr htail => exact List.Mem.tail y (ih htail)

/-! ## Root Chvatal-Gomory Cut Verification & Slack Column Lifting -/

structure CGCutStep where
  aCut    : List Int
  betaCut : Int
  uW      : DualBoundWitness

def allSparseColsLt (n : Nat) (Arows : SparseMatQ) : Bool :=
  Arows.all (fun row => row.all (fun p => decide (p.1 < n)))

def allModPColsLt (n : Nat) (mpSys : ModPSystem) : Bool :=
  mpSys.all (fun r => r.1.all (fun p => decide (p.1 < n)))

def allNatLt (n : Nat) (xs : List Nat) : Bool :=
  xs.all (fun j => decide (j < n))

theorem allModPColsLt_applyLPIntLifts (m n : Nat) (Arows : SparseMatQ) (b : List Q)
    (binVars : List Nat) (mpSys mpOut : ModPSystem) (lifts : List LPIntLift)
    (hColsMP : allModPColsLt n mpSys = true)
    (hLift : applyLPIntLifts m n Arows b binVars mpSys lifts = some mpOut) :
    allModPColsLt n mpOut = true := by
  induction lifts generalizing mpSys with
  | nil => simp [applyLPIntLifts] at hLift; subst hLift; exact hColsMP
  | cons l ls ih =>
    unfold applyLPIntLifts at hLift
    cases hc : checkLPIntLift m n Arows b binVars l
    · rw [hc] at hLift; simp at hLift
    · rw [hc] at hLift; simp only [↓reduceIte] at hLift
      apply ih _ _ hLift
      unfold allModPColsLt at hColsMP ⊢
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      refine ⟨hColsMP, ?_⟩
      unfold denseIntToModPRow
      have hAux : ∀ (k : Nat) (f : Fin k → Nat × Int),
          (∀ i, (f i).1 < n) → (finList k f).all (fun p => decide (p.1 < n)) = true := by
        intro k f hf
        induction k with
        | zero => rfl
        | succ k ihk =>
          unfold finList; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hf ⟨0, Nat.zero_lt_succ k⟩, ihk (fun i => f i.succ) (fun i => hf i.succ)⟩
      exact hAux n _ (fun j => j.isLt)

theorem rowDotQ_snoc_of_colsLt {K : Type u} [OrderedField K]
    {n : Nat} (row : SparseRowQ) (x : Fin n → K) (sVal : K)
    (hCols : row.all (fun p => decide (p.1 < n)) = true) :
    rowDotQ row (fun j : Fin (n + 1) => if h : j.val < n then x ⟨j.val, h⟩ else sVal) =
      rowDotQ row x := by
  induction row with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hCols
    unfold rowDotQ
    have hlt1 : c < n + 1 := Nat.lt_succ_of_lt hCols.1
    simp only [hlt1, hCols.1, ↓reduceDIte]
    rw [ih hCols.2]

theorem modPRowDot_snoc_of_colsLt {n : Nat} (row : ModPRow) (xInt : Fin n → Int)
    (hCols : row.all (fun p => decide (p.1 < n)) = true) :
    modPRowDot row (fun j : Fin (n + 1) => if h : j.val < n then xInt ⟨j.val, h⟩ else 0) =
      modPRowDot row xInt := by
  induction row with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hCols
    unfold modPRowDot
    have hlt1 : c < n + 1 := Nat.lt_succ_of_lt hCols.1
    simp only [hlt1, hCols.1, ↓reduceDIte]
    rw [ih hCols.2]

theorem rowDotQ_append_pair {K : Type u} [OrderedField K]
    {n : Nat} (r1 r2 : SparseRowQ) (x : Fin n → K) :
    rowDotQ (r1 ++ r2) x = rowDotQ r1 x ⊞ rowDotQ r2 x := by
  induction r1 with
  | nil => simp [rowDotQ, zero_add]
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp only [List.cons_append, rowDotQ, ih, add_assoc]

theorem optGetQ_append_one (xs : List (Option Q)) (v : Option Q) (j : Nat) :
    optGetQ (xs ++ [v]) j =
      if j < xs.length then optGetQ xs j
      else if j = xs.length then v
      else none := by
  induction xs generalizing j with
  | nil =>
    cases j with
    | zero => simp [optGetQ]
    | succ j' => simp [optGetQ]
  | cons x rest ih =>
    cases j with
    | zero => simp [optGetQ]
    | succ j' =>
      simp only [List.cons_append, optGetQ, List.length_cons]
      rw [ih j']
      by_cases hlt : j' < rest.length
      · have hlt' : j' + 1 < rest.length + 1 := Nat.succ_lt_succ hlt
        simp [hlt, hlt']
      · by_cases heq : j' = rest.length
        · subst heq; simp
        · have h1 : ¬ j' + 1 < rest.length + 1 := by omega
          simp [hlt, heq, h1]

theorem rowGet_all_of_allSparseColsLt (n : Nat) (Arows : SparseMatQ) (i : Nat)
    (hAll : allSparseColsLt n Arows = true) :
    (rowGet Arows i).all (fun p => decide (p.1 < n)) = true := by
  unfold allSparseColsLt at hAll
  induction Arows generalizing i with
  | nil => simp [rowGet]
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    cases i with
    | zero => exact hAll.1
    | succ i' => exact ih i' hAll.2

theorem denseIntToSparseRowQ_colsLt (n : Nat) (aCut : List Int) :
    (denseIntToSparseRowQ n aCut).all (fun p => decide (p.1 < n)) = true := by
  unfold denseIntToSparseRowQ
  have hAux : ∀ (k : Nat) (f : Fin k → Nat × Q),
      (∀ i, (f i).1 < n) → (finList k f).all (fun p => decide (p.1 < n)) = true := by
    intro k f hf
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold finList
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hf ⟨0, Nat.zero_lt_succ k⟩, ih (fun i => f i.succ) (fun i => hf i.succ)⟩
  exact hAux n _ (fun j => j.isLt)

def checkOneCGCut (m n : Nat) (Arows : SparseMatQ) (b : List Q)
    (lb ub : List (Option Q)) (binVars : List Nat) (cut : CGCutStep) : Bool :=
  let negAQ := finList n (fun j => Q.ofInt (-(listGetInt cut.aCut j.val)))
  allFin n (fun j => decide (listGetInt cut.aCut j.val = 0) || memNat j.val binVars) &&
  checkDualLowerBound m n Arows b lb ub negAQ cut.uW &&
  Q.ltb (Q.neg cut.uW.dLb) (Q.ofInt (cut.betaCut + 1))

structure ILPState where
  m     : Nat
  n     : Nat
  Arows : SparseMatQ
  b     : List Q
  c     : List Q
  lb    : List (Option Q)
  ub    : List (Option Q)

def applyCGCutState (st : ILPState) (cut : CGCutStep) : ILPState :=
  let newRow : SparseRowQ := denseIntToSparseRowQ st.n cut.aCut ++ [(st.n, Q.one)]
  { m := st.m + 1,
    n := st.n + 1,
    Arows := st.Arows ++ [newRow],
    b := st.b ++ [Q.ofInt cut.betaCut],
    c := st.c ++ [Q.zero],
    lb := st.lb ++ [some Q.zero],
    ub := st.ub ++ [none] }

theorem applyCGCut_sound {K : Type u} [OrderedField K]
    (st : ILPState) (binVars : List Nat) (p : Int) (mpSys : ModPSystem) (cut : CGCutStep)
    (hLenA : st.Arows.length = st.m) (hLenB : st.b.length = st.m)
    (hLenC : st.c.length = st.n) (hLenL : st.lb.length = st.n) (hLenU : st.ub.length = st.n)
    (hColsA : allSparseColsLt st.n st.Arows = true)
    (hColsMP : allModPColsLt st.n mpSys = true)
    (hBinLt : allNatLt st.n binVars = true)
    (hOk : checkOneCGCut st.m st.n st.Arows st.b st.lb st.ub binVars cut = true)
    (x : Fin st.n → K) (xInt : Fin st.n → Int)
    (hFeas : IsBinaryILPFeasible st.m st.n st.Arows st.b st.lb st.ub binVars p mpSys x xInt) :
    let st' := applyCGCutState st cut
    ∃ (x' : Fin st'.n → K) (xInt' : Fin st'.n → Int),
      IsBinaryILPFeasible st'.m st'.n st'.Arows st'.b st'.lb st'.ub binVars p mpSys x' xInt' ∧
      dotFin (vecOfListQ st'.n st'.c) x' = dotFin (vecOfListQ st.n st.c) x := by
  simp only [checkOneCGCut, Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨hSupp, hDual⟩, hLt⟩
  have hDL := checkDualLowerBound_sound (K := K) st.m st.n st.Arows st.b st.lb st.ub _ cut.uW hDual x hFeas.1
  have hDotNeg : dotFin (vecOfListQ (K := K) st.n
      (finList st.n (fun j => Q.ofInt (-(listGetInt cut.aCut j.val))))) x =
      ⊝(ofInt (dotFinInt (vecOfListInt st.n cut.aCut) xInt)) := by
    rw [ofInt_dotFinInt, ← dotFin_neg_left]
    unfold dotFin vecOfListQ vecOfListInt
    apply sumFin_congr
    intro j
    rw [listGetQ_finList, ofQ_ofInt, ofInt_neg]
    have hsj := allFin_sound hSupp j
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hsj
    dsimp only
    cases hsj with
    | inl h0 => rw [h0, ofInt_zero, neg_zero, zero_mul, zero_mul]
    | inr hmem => rw [(hFeas.2.1 j hmem).2]
  rw [hDotNeg] at hDL
  have hUp : ofInt (K := K) (dotFinInt (vecOfListInt st.n cut.aCut) xInt) ≼ ofQ (Q.neg cut.uW.dLb) := by
    rw [ofQ_neg]
    have h1 := neg_le_neg hDL
    rw [neg_neg] at h1; exact h1
  have hStrict : dotFinInt (vecOfListInt st.n cut.aCut) xInt < cut.betaCut + 1 := by
    apply ofInt_lt_iff (K := K).mp
    rw [← ofQ_ofInt (K := K) (cut.betaCut + 1)]
    exact lt_of_le_of_lt hUp (ofQ_lt_of_ltb hLt)
  have hSlackNonneg : (0 : Int) ≤ cut.betaCut - dotFinInt (vecOfListInt st.n cut.aCut) xInt := by omega
  let sVal : K := ofInt (cut.betaCut - dotFinInt (vecOfListInt st.n cut.aCut) xInt)
  let x' : Fin (st.n + 1) → K := fun j => if h : j.val < st.n then x ⟨j.val, h⟩ else sVal
  let xInt' : Fin (st.n + 1) → Int := fun j => if h : j.val < st.n then xInt ⟨j.val, h⟩ else 0
  dsimp only [applyCGCutState]
  refine ⟨x', xInt', ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · -- LP equalities A' x' = b'
    intro i
    rw [matVec_sparseMat, rowGet_append_eq, hLenA]
    unfold vecOfListQ
    rw [listGetQ_append_eq, hLenB]
    by_cases hlt : i.val < st.m
    · simp only [hlt, ↓reduceIte]
      have hColRow : (rowGet st.Arows i.val).all (fun p => decide (p.1 < st.n)) = true :=
        rowGet_all_of_allSparseColsLt st.n st.Arows i.val hColsA
      rw [rowDotQ_snoc_of_colsLt _ x sVal hColRow]
      have hi := hFeas.1.1 ⟨i.val, hlt⟩
      rw [matVec_sparseMat] at hi
      exact hi
    · have heq : i.val = st.m := by omega
      simp only [heq, Nat.lt_irrefl, ↓reduceIte]
      rw [rowDotQ_append_pair]
      rw [rowDotQ_snoc_of_colsLt _ x sVal (denseIntToSparseRowQ_colsLt st.n cut.aCut)]
      rw [rowDotQ_denseIntToSparseRowQ]
      have hDotPos : dotFin (fun j : Fin st.n => ofInt (K := K) (listGetInt cut.aCut j.val)) x =
          ofInt (dotFinInt (vecOfListInt st.n cut.aCut) xInt) := by
        rw [ofInt_dotFinInt]
        unfold dotFin vecOfListInt
        apply sumFin_congr; intro j
        have hsj := allFin_sound hSupp j
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hsj
        dsimp only
        cases hsj with
        | inl h0 => rw [h0, ofInt_zero, zero_mul, zero_mul]
        | inr hmem => rw [(hFeas.2.1 j hmem).2]
      rw [hDotPos]
      have hLast : rowDotQ (K := K) [(st.n, Q.one)] x' = sVal := by
        have hltN : st.n < st.n + 1 := Nat.lt_succ_self st.n
        simp only [rowDotQ, hltN, ↓reduceDIte, ofQ_one, one_mul, add_zero, x', Nat.lt_irrefl]
      rw [hLast, ofQ_ofInt]
      change ofInt (K := K) (dotFinInt (vecOfListInt st.n cut.aCut) xInt) ⊞
             ofInt (cut.betaCut - dotFinInt (vecOfListInt st.n cut.aCut) xInt) = ofInt cut.betaCut
      rw [← ofInt_add]
      congr 1; omega
  · -- Bounds lb' <= x' <= ub'
    intro j
    rw [optGetQ_append_one, hLenL, optGetQ_append_one, hLenU]
    by_cases hlt : j.val < st.n
    · simp only [hlt, ↓reduceIte, x', ↓reduceDIte]
      exact hFeas.1.2 ⟨j.val, hlt⟩
    · have heq : j.val = st.n := by omega
      simp only [heq, Nat.lt_irrefl, ↓reduceIte, x', ↓reduceDIte, ofQ_zero]
      exact ⟨ofInt_nonneg hSlackNonneg, trivial⟩
  · -- Binary vars preserved
    intro j hmem
    have hlt : j.val < st.n :=
      of_decide_eq_true (List.all_eq_true.mp hBinLt j.val (mem_of_memNat j.val binVars hmem))
    simp only [x', xInt', hlt, ↓reduceDIte]
    exact hFeas.2.1 ⟨j.val, hlt⟩ hmem
  · -- Mod-p system preserved
    intro r hr
    have hColR : r.1.all (fun p => decide (p.1 < st.n)) = true :=
      List.all_eq_true.mp hColsMP r hr
    rw [modPRowDot_snoc_of_colsLt r.1 xInt hColR]
    exact hFeas.2.2 r hr
  · -- Objective preserved (c_slack = 0)
    unfold dotFin
    rw [sumFin_succ]
    have hLast : vecOfListQ (K := K) (st.n + 1) (st.c ++ [Q.zero]) (Fin.last st.n) ⊠ x' (Fin.last st.n) = z := by
      unfold vecOfListQ
      rw [listGetQ_append_eq, hLenC]
      simp [Fin.last, ofQ_zero, zero_mul]
    rw [hLast, add_zero]
    apply sumFin_congr
    intro j
    unfold vecOfListQ
    rw [listGetQ_append_eq, hLenC]
    simp only [Fin.val_castSucc, j.isLt, ↓reduceIte, x', ↓reduceDIte]

def applyCGCuts (binVars : List Nat) (st : ILPState) : List CGCutStep → Option ILPState
  | [] => some st
  | ct :: rest =>
    if checkOneCGCut st.m st.n st.Arows st.b st.lb st.ub binVars ct then
      applyCGCuts binVars (applyCGCutState st ct) rest
    else none

theorem allSparseColsLt_weaken (n : Nat) (Arows : SparseMatQ)
    (h : allSparseColsLt n Arows = true) : allSparseColsLt (n + 1) Arows = true := by
  unfold allSparseColsLt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro row hrow
  rw [List.all_eq_true]
  intro p hp
  have hlt : p.1 < n := of_decide_eq_true (List.all_eq_true.mp (h row hrow) p hp)
  exact decide_eq_true (Nat.lt_succ_of_lt hlt)

theorem allModPColsLt_weaken (n : Nat) (mpSys : ModPSystem)
    (h : allModPColsLt n mpSys = true) : allModPColsLt (n + 1) mpSys = true := by
  unfold allModPColsLt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro r hr
  rw [List.all_eq_true]
  intro p hp
  have hlt : p.1 < n := of_decide_eq_true (List.all_eq_true.mp (h r hr) p hp)
  exact decide_eq_true (Nat.lt_succ_of_lt hlt)

theorem allNatLt_weaken (n : Nat) (xs : List Nat)
    (h : allNatLt n xs = true) : allNatLt (n + 1) xs = true := by
  unfold allNatLt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro y hy
  exact decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true (h y hy)))

theorem applyCGCuts_sound {K : Type u} [OrderedField K]
    (st stFinal : ILPState) (binVars : List Nat) (p : Int) (mpSys : ModPSystem) (cuts : List CGCutStep)
    (hLenA : st.Arows.length = st.m) (hLenB : st.b.length = st.m)
    (hLenC : st.c.length = st.n) (hLenL : st.lb.length = st.n) (hLenU : st.ub.length = st.n)
    (hColsA : allSparseColsLt st.n st.Arows = true)
    (hColsMP : allModPColsLt st.n mpSys = true)
    (hBinLt : allNatLt st.n binVars = true)
    (hOk : applyCGCuts binVars st cuts = some stFinal) :
    stFinal.lb.length = stFinal.n ∧ stFinal.ub.length = stFinal.n ∧
    (∀ (x : Fin st.n → K) (xInt : Fin st.n → Int),
      IsBinaryILPFeasible st.m st.n st.Arows st.b st.lb st.ub binVars p mpSys x xInt →
      ∃ (x' : Fin stFinal.n → K) (xInt' : Fin stFinal.n → Int),
        IsBinaryILPFeasible stFinal.m stFinal.n stFinal.Arows stFinal.b stFinal.lb stFinal.ub
          binVars p mpSys x' xInt' ∧
        dotFin (vecOfListQ stFinal.n stFinal.c) x' = dotFin (vecOfListQ st.n st.c) x) := by
  induction cuts generalizing st with
  | nil =>
    simp [applyCGCuts] at hOk
    subst hOk
    exact ⟨hLenL, hLenU, fun x xInt h => ⟨x, xInt, h, rfl⟩⟩
  | cons ct rest ih =>
    unfold applyCGCuts at hOk
    cases hChk : checkOneCGCut st.m st.n st.Arows st.b st.lb st.ub binVars ct
    · rw [hChk] at hOk; simp at hOk
    · rw [hChk] at hOk; simp only [↓reduceIte] at hOk
      let st1 := applyCGCutState st ct
      have hCols1 : allSparseColsLt st1.n st1.Arows = true := by
        unfold allSparseColsLt st1 applyCGCutState
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        refine ⟨allSparseColsLt_weaken st.n st.Arows hColsA, ?_, by simp⟩
        rw [List.all_eq_true]
        intro q hq
        have hlt := of_decide_eq_true (List.all_eq_true.mp (denseIntToSparseRowQ_colsLt st.n ct.aCut) q hq)
        exact decide_eq_true (Nat.lt_succ_of_lt hlt)
      have hIH := ih st1
        (by simp [st1, applyCGCutState, hLenA])
        (by simp [st1, applyCGCutState, hLenB])
        (by simp [st1, applyCGCutState, hLenC])
        (by simp [st1, applyCGCutState, hLenL])
        (by simp [st1, applyCGCutState, hLenU])
        hCols1
        (allModPColsLt_weaken st.n mpSys hColsMP)
        (allNatLt_weaken st.n binVars hBinLt)
        hOk
      refine ⟨hIH.1, hIH.2.1, ?_⟩
      intro x xInt hFeas
      rcases applyCGCut_sound st binVars p mpSys ct hLenA hLenB hLenC hLenL hLenU
          hColsA hColsMP hBinLt hChk x xInt hFeas with ⟨x1, xInt1, hF1, hObj1⟩
      rcases hIH.2.2 x1 xInt1 hF1 with ⟨xF, xIntF, hFF, hObjF⟩
      exact ⟨xF, xIntF, hFF, hObjF.trans hObj1⟩

/-! ## Branch-and-Cut Proof Tree & Soundness -/

inductive ILPNode where
  | branch (bvar : Nat) (left0 right1 : ILPNode)
  | leafBound (w : DualBoundWitness)
  | leafFarkas (cert : LPInfeasCert)
  | leafModP (yRefute : List Int)
  | leafModPResidue (col : Nat) (res : Int) (yModP : List Int)

/-- Optional integer-step objective info `(denLcm, objScaled, cScaled)` certifying that
    every nonzero `c_j` is on `binVars` and `denLcm * c_j = cScaled_j ∈ ℤ`, `denLcm * obj = objScaled ∈ ℤ`. -/
structure ObjIntStepInfo where
  denLcm    : Nat
  objScaled : Int
  cScaled   : List Int

def checkObjIntStep (n : Nat) (c : List Q) (binVars : List Nat) (obj : Q) (info : ObjIntStepInfo) : Bool :=
  decide (0 < info.denLcm) &&
  Q.eqb (Q.mul (Q.ofInt (Int.ofNat info.denLcm)) obj) (Q.ofInt info.objScaled) &&
  allFin n (fun j =>
    Q.eqb (Q.mul (Q.ofInt (Int.ofNat info.denLcm)) (listGetQ c j.val)) (Q.ofInt (listGetInt info.cScaled j.val)) &&
    (decide (listGetInt info.cScaled j.val = 0) || memNat j.val binVars))

theorem objIntStep_round {K : Type u} [OrderedField K]
    (n : Nat) (c : List Q) (binVars : List Nat) (obj dLb : Q) (info : ObjIntStepInfo)
    (hInfo : checkObjIntStep n c binVars obj info = true)
    (hStrict : Q.ltb (Q.ofInt (info.objScaled - 1)) (Q.mul (Q.ofInt (Int.ofNat info.denLcm)) dLb) = true)
    (x : Fin n → K) (xInt : Fin n → Int)
    (hBin : ∀ j : Fin n, memNat j.val binVars = true → (xInt j = 0 ∨ xInt j = 1) ∧ x j = ofInt (xInt j))
    (hBound : ofQ (K := K) dLb ≼ dotFin (vecOfListQ n c) x) :
    ofQ (K := K) obj ≼ dotFin (vecOfListQ n c) x := by
  simp only [checkObjIntStep, Bool.and_eq_true, decide_eq_true_eq] at hInfo
  rcases hInfo with ⟨⟨hPos, hObjEq⟩, hC⟩
  have hDenPos : z ≺ ofNat (K := K) info.denLcm := ofNat_pos hPos
  have hScaledDot : ofNat (K := K) info.denLcm ⊠ dotFin (vecOfListQ n c) x =
      ofInt (dotFinInt (vecOfListInt n info.cScaled) xInt) := by
    rw [ofInt_dotFinInt]
    unfold dotFin vecOfListQ vecOfListInt
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro j
    have hj := allFin_sound hC j
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hj
    have hEq := ofQ_eq_of_eqb (K := K) hj.1
    rw [ofQ_mul, ofQ_ofInt, ofQ_ofInt, ofInt_ofNat] at hEq
    dsimp only
    rw [← mul_assoc, hEq]
    cases hj.2 with
    | inl h0 => rw [h0, ofInt_zero, zero_mul, zero_mul]
    | inr hmem => rw [(hBin j hmem).2]
  have hScaledObj : ofNat (K := K) info.denLcm ⊠ ofQ obj = ofInt info.objScaled := by
    have h1 := ofQ_eq_of_eqb (K := K) hObjEq
    rw [ofQ_mul, ofQ_ofInt, ofQ_ofInt, ofInt_ofNat] at h1
    exact h1
  have hLtK : ofInt (K := K) (info.objScaled - 1) ≺
      ofNat info.denLcm ⊠ ofQ dLb := by
    have h1 := ofQ_lt_of_ltb (K := K) hStrict
    rw [ofQ_ofInt, ofQ_mul, ofQ_ofInt, ofInt_ofNat] at h1
    exact h1
  have hLeK : ofNat (K := K) info.denLcm ⊠ ofQ dLb ≼
      ofInt (dotFinInt (vecOfListInt n info.cScaled) xInt) := by
    rw [← hScaledDot]
    exact mul_le_mul_of_nonneg_left hDenPos.1 hBound
  have hIntLt : info.objScaled - 1 < dotFinInt (vecOfListInt n info.cScaled) xInt :=
    ofInt_lt_iff (K := K).mp (lt_of_lt_of_le hLtK hLeK)
  have hIntGe : info.objScaled ≤ dotFinInt (vecOfListInt n info.cScaled) xInt := by omega
  apply le_of_mul_le_mul_left hDenPos
  rw [hScaledObj, hScaledDot]
  exact ofInt_le hIntGe

def checkILPNode (m n : Nat) (Arows : SparseMatQ) (b c : List Q)
    (lb ub : List (Option Q)) (binVars : List Nat) (p : Int) (mpSys : ModPSystem)
    (targetOpt : Option (Q × Option ObjIntStepInfo)) : ILPNode → Bool
  | ILPNode.branch bvar left0 right1 =>
    decide (bvar < n) && memNat bvar binVars &&
    checkILPNode m n Arows b c
      (tightenLb lb bvar Q.zero) (tightenUb ub bvar Q.zero) binVars p
      (mpSys ++ [([(bvar, 1)], 0)]) targetOpt left0 &&
    checkILPNode m n Arows b c
      (tightenLb lb bvar Q.one) (tightenUb ub bvar Q.one) binVars p
      (mpSys ++ [([(bvar, 1)], 1)]) targetOpt right1
  | ILPNode.leafBound w =>
    match targetOpt with
    | none => false
    | some (objTarget, intInfo) =>
      checkDualLowerBound m n Arows b lb ub c w &&
      (Q.leb objTarget w.dLb ||
        match intInfo with
        | none => false
        | some info => Q.ltb (Q.ofInt (info.objScaled - 1)) (Q.mul (Q.ofInt (Int.ofNat info.denLcm)) w.dLb))
  | ILPNode.leafFarkas fcert =>
    decide (fcert.dimM = m) && decide (fcert.dimN = n) &&
    LPInfeasCert.checkInfeasible Arows b lb ub fcert
  | ILPNode.leafModP yRef =>
    checkModPComb n p mpSys yRef [] 1
  | ILPNode.leafModPResidue col res yModP =>
    decide (col < n) && memNat col binVars &&
    decide ((2 : Int) ≤ res) && decide (res < p) &&
    checkModPComb n p mpSys yModP (finList n (fun j => if j.val = col then 1 else 0)) res

theorem checkILPNode_infeas_sound {K : Type u} [OrderedField K]
    (m n : Nat) (Arows : SparseMatQ) (b c : List Q)
    (lb ub : List (Option Q)) (binVars : List Nat) (p : Int) (mpSys : ModPSystem)
    (node : ILPNode)
    (hLenL : lb.length = n) (hLenU : ub.length = n)
    (hOk : checkILPNode m n Arows b c lb ub binVars p mpSys none node = true)
    (x : Fin n → K) (xInt : Fin n → Int)
    (hFeas : IsBinaryILPFeasible m n Arows b lb ub binVars p mpSys x xInt) : False := by
  induction node generalizing lb ub mpSys with
  | branch bvar l0 r1 ihL ihR =>
    simp only [checkILPNode, Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨⟨hbv, hmem⟩, hL⟩, hR⟩
    have hBin := hFeas.2.1 ⟨bvar, hbv⟩ hmem
    rcases hBin.1 with hx0 | hx1
    · have hxK : x ⟨bvar, hbv⟩ = ofQ Q.zero := by rw [hBin.2, hx0, ofInt_zero, ofQ_zero]
      have hBnd' := inBounds_tighten lb ub bvar Q.zero hLenL hLenU hbv x hFeas.1.2 hxK
      have hMP' : SatModP p (mpSys ++ [([(bvar, 1)], 0)]) xInt := by
        apply satModP_append_one hFeas.2.2
        simp [modPRowDot, hbv, hx0]
      exact ihL _ _ _ (by simp [tightenLb, listSetOptQ_length, hLenL])
        (by simp [tightenUb, listSetOptQ_length, hLenU]) hL ⟨⟨hFeas.1.1, hBnd'⟩, hFeas.2.1, hMP'⟩
    · have hxK : x ⟨bvar, hbv⟩ = ofQ Q.one := by rw [hBin.2, hx1, ofInt_one, ofQ_one]
      have hBnd' := inBounds_tighten lb ub bvar Q.one hLenL hLenU hbv x hFeas.1.2 hxK
      have hMP' : SatModP p (mpSys ++ [([(bvar, 1)], 1)]) xInt := by
        apply satModP_append_one hFeas.2.2
        simp [modPRowDot, hbv, hx1]
      exact ihR _ _ _ (by simp [tightenLb, listSetOptQ_length, hLenL])
        (by simp [tightenUb, listSetOptQ_length, hLenU]) hR ⟨⟨hFeas.1.1, hBnd'⟩, hFeas.2.1, hMP'⟩
  | leafBound w =>
    simp [checkILPNode] at hOk
  | leafFarkas fcert =>
    simp only [checkILPNode, Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨hm, hn⟩, hf⟩
    have hNo := LPInfeasCert.checkInfeasible_sound (K := K) Arows b lb ub fcert hf
    rw [hm, hn] at hNo
    exact hNo ⟨x, hFeas.1⟩
  | leafModP yRef =>
    have hp : 1 < p := by
      unfold checkILPNode checkModPComb at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      exact hOk.1.1
    have hd := checkModPComb_sound p mpSys yRef [] 1 hOk xInt hFeas.2.2
    have h0 : dotFinInt (vecOfListInt n []) xInt = 0 := by
      unfold dotFinInt vecOfListInt
      have hfun : (fun j : Fin n => listGetInt [] j.val * xInt j) = fun _ => 0 := by
        funext j; simp [listGetInt]
      rw [hfun]
      exact sumFinInt_const_zero n
    rw [h0] at hd
    exact modPRefute_false hp hd
  | leafModPResidue col res yModP =>
    simp only [checkILPNode, Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨⟨⟨hcol, hmem⟩, hr1⟩, hr2⟩, hcomb⟩
    have hp : 1 < p := by omega
    have hd := checkModPComb_sound p mpSys yModP _ res hcomb xInt hFeas.2.2
    have hdot : dotFinInt (vecOfListInt n (finList n (fun j => if j.val = col then 1 else 0))) xInt =
        xInt ⟨col, hcol⟩ := by
      unfold dotFinInt vecOfListInt
      have hfun : (fun j : Fin n => listGetInt (finList n (fun j => if j.val = col then 1 else 0)) j.val * xInt j) =
                  (fun j : Fin n => if j = ⟨col, hcol⟩ then xInt ⟨col, hcol⟩ else 0) := by
        funext j
        rw [listGetInt_finList]
        by_cases hj : j = ⟨col, hcol⟩
        · subst hj; simp
        · have hne : j.val ≠ col := fun h => hj (Fin.ext h)
          simp [hj, hne]
      rw [hfun]
      exact sumFinInt_single ⟨col, hcol⟩ (xInt ⟨col, hcol⟩)
    rw [hdot] at hd
    exact modPRes_false hp (hFeas.2.1 ⟨col, hcol⟩ hmem).1 hr1 hr2 hd

theorem checkILPNode_opt_sound {K : Type u} [OrderedField K]
    (m n : Nat) (Arows : SparseMatQ) (b c : List Q)
    (lb ub : List (Option Q)) (binVars : List Nat) (p : Int) (mpSys : ModPSystem)
    (objTarget : Q) (intInfo : Option ObjIntStepInfo)
    (hIntOk : match intInfo with | none => True | some info => checkObjIntStep n c binVars objTarget info = true)
    (node : ILPNode)
    (hLenL : lb.length = n) (hLenU : ub.length = n)
    (hOk : checkILPNode m n Arows b c lb ub binVars p mpSys (some (objTarget, intInfo)) node = true)
    (x : Fin n → K) (xInt : Fin n → Int)
    (hFeas : IsBinaryILPFeasible m n Arows b lb ub binVars p mpSys x xInt) :
    ofQ (K := K) objTarget ≼ dotFin (vecOfListQ n c) x := by
  induction node generalizing lb ub mpSys with
  | branch bvar l0 r1 ihL ihR =>
    simp only [checkILPNode, Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨⟨hbv, hmem⟩, hL⟩, hR⟩
    have hBin := hFeas.2.1 ⟨bvar, hbv⟩ hmem
    rcases hBin.1 with hx0 | hx1
    · have hxK : x ⟨bvar, hbv⟩ = ofQ Q.zero := by rw [hBin.2, hx0, ofInt_zero, ofQ_zero]
      have hBnd' := inBounds_tighten lb ub bvar Q.zero hLenL hLenU hbv x hFeas.1.2 hxK
      have hMP' : SatModP p (mpSys ++ [([(bvar, 1)], 0)]) xInt := by
        apply satModP_append_one hFeas.2.2
        simp [modPRowDot, hbv, hx0]
      exact ihL _ _ _ (by simp [tightenLb, listSetOptQ_length, hLenL])
        (by simp [tightenUb, listSetOptQ_length, hLenU]) hL ⟨⟨hFeas.1.1, hBnd'⟩, hFeas.2.1, hMP'⟩
    · have hxK : x ⟨bvar, hbv⟩ = ofQ Q.one := by rw [hBin.2, hx1, ofInt_one, ofQ_one]
      have hBnd' := inBounds_tighten lb ub bvar Q.one hLenL hLenU hbv x hFeas.1.2 hxK
      have hMP' : SatModP p (mpSys ++ [([(bvar, 1)], 1)]) xInt := by
        apply satModP_append_one hFeas.2.2
        simp [modPRowDot, hbv, hx1]
      exact ihR _ _ _ (by simp [tightenLb, listSetOptQ_length, hLenL])
        (by simp [tightenUb, listSetOptQ_length, hLenU]) hR ⟨⟨hFeas.1.1, hBnd'⟩, hFeas.2.1, hMP'⟩
  | leafBound w =>
    simp only [checkILPNode, Bool.and_eq_true, Bool.or_eq_true] at hOk
    have hDL := checkDualLowerBound_sound (K := K) m n Arows b lb ub c w hOk.1 x hFeas.1
    cases hOk.2 with
    | inl hLe => exact le_trans (ofQ_le_of_leb hLe) hDL
    | inr hRound =>
      cases intInfo with
      | none => simp at hRound
      | some info =>
        exact objIntStep_round n c binVars objTarget w.dLb info hIntOk hRound x xInt hFeas.2.1 hDL
  | leafFarkas fcert =>
    simp only [checkILPNode, Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨hm, hn⟩, hf⟩
    have hNo := LPInfeasCert.checkInfeasible_sound (K := K) Arows b lb ub fcert hf
    rw [hm, hn] at hNo
    exact False.elim (hNo ⟨x, hFeas.1⟩)
  | leafModP yRef =>
    have hp : 1 < p := by
      unfold checkILPNode checkModPComb at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      exact hOk.1.1
    have hd := checkModPComb_sound p mpSys yRef [] 1 hOk xInt hFeas.2.2
    have h0 : dotFinInt (vecOfListInt n []) xInt = 0 := by
      unfold dotFinInt vecOfListInt
      have hfun : (fun j : Fin n => listGetInt [] j.val * xInt j) = fun _ => 0 := by
        funext j; simp [listGetInt]
      rw [hfun]
      exact sumFinInt_const_zero n
    rw [h0] at hd
    exact False.elim (modPRefute_false hp hd)
  | leafModPResidue col res yModP =>
    simp only [checkILPNode, Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨⟨⟨hcol, hmem⟩, hr1⟩, hr2⟩, hcomb⟩
    have hp : 1 < p := by omega
    have hd := checkModPComb_sound p mpSys yModP _ res hcomb xInt hFeas.2.2
    have hdot : dotFinInt (vecOfListInt n (finList n (fun j => if j.val = col then 1 else 0))) xInt =
        xInt ⟨col, hcol⟩ := by
      unfold dotFinInt vecOfListInt
      have hfun : (fun j : Fin n => listGetInt (finList n (fun j => if j.val = col then 1 else 0)) j.val * xInt j) =
                  (fun j : Fin n => if j = ⟨col, hcol⟩ then xInt ⟨col, hcol⟩ else 0) := by
        funext j
        rw [listGetInt_finList]
        by_cases hj : j = ⟨col, hcol⟩
        · subst hj; simp
        · have hne : j.val ≠ col := fun h => hj (Fin.ext h)
          simp [hj, hne]
      rw [hfun]
      exact sumFinInt_single ⟨col, hcol⟩ (xInt ⟨col, hcol⟩)
    rw [hdot] at hd
    exact False.elim (modPRes_false hp (hFeas.2.1 ⟨col, hcol⟩ hmem).1 hr1 hr2 hd)

/-! ## Top-Level `FacetEx-ILP-Cert-v1` Certificates (OPTIMAL & INFEASIBLE) -/

def checkBinaryOptVec (n : Nat) (binVars : List Nat) (xOpt : List Q) (xOptInt : List Int) : Bool :=
  allFin n (fun j =>
    if memNat j.val binVars then
      let xi := listGetInt xOptInt j.val
      (decide (xi = 0) || decide (xi = 1)) && Q.eqb (listGetQ xOpt j.val) (Q.ofInt xi)
    else true)

def checkSatModPList (n : Nat) (p : Int) (mpSys : ModPSystem) (xOptInt : List Int) : Bool :=
  mpSys.all (fun r => decide ((modPRowDot r.1 (vecOfListInt n xOptInt) - r.2) % p = 0))

theorem checkSatModPList_sound {n : Nat} (p : Int) (mpSys : ModPSystem) (xOptInt : List Int)
    (h : checkSatModPList n p mpSys xOptInt = true) :
    SatModP p mpSys (vecOfListInt n xOptInt) := by
  intro r hr
  have hm := of_decide_eq_true (List.all_eq_true.mp h r hr)
  exact Int.dvd_iff_emod_eq_zero.mpr hm

structure BinaryILPOptCert where
  m            : Nat
  n            : Nat
  p            : Int
  xOpt         : List Q
  xOptInt      : List Int
  obj          : Q
  intStepInfo  : Option ObjIntStepInfo := none
  lpIntLifts   : List LPIntLift := []
  cuts         : List CGCutStep := []
  tree         : ILPNode
  axSums       : Option (List SumWitness) := none
  objSum       : SumWitness := SumWitness.direct

def BinaryILPOptCert.checkOptimal (Arows : SparseMatQ) (b c : List Q)
    (lb ub : List (Option Q)) (binVars : List Nat) (mpSys : ModPSystem)
    (cert : BinaryILPOptCert) : Bool :=
  decide (Arows.length = cert.m) && decide (b.length = cert.m) &&
  decide (c.length = cert.n) && decide (lb.length = cert.n) && decide (ub.length = cert.n) &&
  allSparseColsLt cert.n Arows && allModPColsLt cert.n mpSys && allNatLt cert.n binVars &&
  checkInBounds cert.n lb ub cert.xOpt &&
  checkSparseMatVec cert.m cert.n Arows cert.xOpt b cert.axSums &&
  checkBinaryOptVec cert.n binVars cert.xOpt cert.xOptInt &&
  checkSatModPList cert.n cert.p mpSys cert.xOptInt &&
  checkDotEq cert.n c cert.xOpt cert.obj cert.objSum &&
  match applyLPIntLifts cert.m cert.n Arows b binVars mpSys cert.lpIntLifts with
  | none => false
  | some mpLifted =>
    let st0 : ILPState := ⟨cert.m, cert.n, Arows, b, c, lb, ub⟩
    match applyCGCuts binVars st0 cert.cuts with
    | none => false
    | some stF =>
      (match cert.intStepInfo with
       | none => true
       | some info => checkObjIntStep stF.n stF.c binVars cert.obj info) &&
      checkILPNode stF.m stF.n stF.Arows stF.b stF.c stF.lb stF.ub binVars cert.p mpLifted
        (some (cert.obj, cert.intStepInfo)) cert.tree

/-- Theorem ILP-1: Pure-kernel certified EXACT 0-1 BINARY / MIXED-BINARY ILP OPTIMALITY
    over ANY ordered field `K` (`ℚ`, `ℝ`, ...). -/
theorem BinaryILPOptCert.checkOptimal_sound {K : Type u} [OrderedField K]
    (Arows : SparseMatQ) (b c : List Q) (lb ub : List (Option Q))
    (binVars : List Nat) (mpSys : ModPSystem) (cert : BinaryILPOptCert)
    (hOk : cert.checkOptimal Arows b c lb ub binVars mpSys = true) :
    (IsBinaryILPFeasible (K := K) cert.m cert.n Arows b lb ub binVars cert.p mpSys
        (vecOfListQ cert.n cert.xOpt) (vecOfListInt cert.n cert.xOptInt) ∧
      dotFin (vecOfListQ (K := K) cert.n c) (vecOfListQ cert.n cert.xOpt) = ofQ cert.obj) ∧
    (∀ (x : Fin cert.n → K) (xInt : Fin cert.n → Int),
      IsBinaryILPFeasible cert.m cert.n Arows b lb ub binVars cert.p mpSys x xInt →
      ofQ cert.obj ≼ dotFin (vecOfListQ cert.n c) x) := by
  unfold BinaryILPOptCert.checkOptimal at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLenA, hLenB⟩, hLenC⟩, hLenL⟩, hLenU⟩, hColsA⟩, hColsMP⟩, hBinLt⟩,
    hBnd⟩, hAx⟩, hBinOpt⟩, hMPopt⟩, hObj⟩, hRest⟩
  have hFeasOpt : IsBinaryILPFeasible (K := K) cert.m cert.n Arows b lb ub binVars cert.p mpSys
      (vecOfListQ cert.n cert.xOpt) (vecOfListInt cert.n cert.xOptInt) := by
    refine ⟨⟨checkSparseMatVec_sound cert.m cert.n Arows cert.xOpt b cert.axSums hAx,
             checkInBounds_sound cert.n lb ub cert.xOpt hBnd⟩, ?_, ?_⟩
    · intro j hmem
      have hj := allFin_sound hBinOpt j
      simp only [hmem, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hj
      have hEq := ofQ_eq_of_eqb (K := K) hj.2
      rw [ofQ_ofInt] at hEq
      exact ⟨hj.1, hEq⟩
    · exact checkSatModPList_sound cert.p mpSys cert.xOptInt hMPopt
  have hObjEq : dotFin (vecOfListQ (K := K) cert.n c) (vecOfListQ cert.n cert.xOpt) = ofQ cert.obj :=
    checkDotEq_sound cert.n c cert.xOpt cert.obj cert.objSum hObj
  refine ⟨⟨hFeasOpt, hObjEq⟩, ?_⟩
  cases hLift : applyLPIntLifts cert.m cert.n Arows b binVars mpSys cert.lpIntLifts with
  | none => rw [hLift] at hRest; simp at hRest
  | some mpLifted =>
    rw [hLift] at hRest
    cases hCut : applyCGCuts binVars ⟨cert.m, cert.n, Arows, b, c, lb, ub⟩ cert.cuts with
    | none => rw [hCut] at hRest; simp at hRest
    | some stF =>
      rw [hCut] at hRest
      simp only [Bool.and_eq_true] at hRest
      have hLiftedCols : allModPColsLt cert.n mpLifted = true :=
        allModPColsLt_applyLPIntLifts cert.m cert.n Arows b binVars mpSys mpLifted cert.lpIntLifts hColsMP hLift
      have hCutsSound := applyCGCuts_sound (K := K) ⟨cert.m, cert.n, Arows, b, c, lb, ub⟩ stF
        binVars cert.p mpLifted cert.cuts hLenA hLenB hLenC hLenL hLenU hColsA hLiftedCols hBinLt hCut
      have hIntOk : match cert.intStepInfo with
          | none => True
          | some info => checkObjIntStep stF.n stF.c binVars cert.obj info = true := by
        cases hi : cert.intStepInfo with
        | none => trivial
        | some info => rw [hi] at hRest; exact hRest.1
      intro x xInt hFeas
      have hFeasL := applyLPIntLifts_sound cert.m cert.n Arows b lb ub binVars cert.p mpSys mpLifted
        cert.lpIntLifts hLift x xInt hFeas
      rcases hCutsSound.2.2 x xInt hFeasL with ⟨xF, xIntF, hFF, hObjF⟩
      rw [← hObjF]
      exact checkILPNode_opt_sound stF.m stF.n stF.Arows stF.b stF.c stF.lb stF.ub binVars cert.p
        mpLifted cert.obj cert.intStepInfo hIntOk cert.tree hCutsSound.1 hCutsSound.2.1 hRest.2 xF xIntF hFF

structure BinaryILPInfeasCert where
  m          : Nat
  n          : Nat
  p          : Int
  lpIntLifts : List LPIntLift := []
  cuts       : List CGCutStep := []
  tree       : ILPNode

def BinaryILPInfeasCert.checkInfeasible (Arows : SparseMatQ) (b c : List Q)
    (lb ub : List (Option Q)) (binVars : List Nat) (mpSys : ModPSystem)
    (cert : BinaryILPInfeasCert) : Bool :=
  decide (Arows.length = cert.m) && decide (b.length = cert.m) &&
  decide (c.length = cert.n) && decide (lb.length = cert.n) && decide (ub.length = cert.n) &&
  allSparseColsLt cert.n Arows && allModPColsLt cert.n mpSys && allNatLt cert.n binVars &&
  match applyLPIntLifts cert.m cert.n Arows b binVars mpSys cert.lpIntLifts with
  | none => false
  | some mpLifted =>
    let st0 : ILPState := ⟨cert.m, cert.n, Arows, b, c, lb, ub⟩
    match applyCGCuts binVars st0 cert.cuts with
    | none => false
    | some stF =>
      checkILPNode stF.m stF.n stF.Arows stF.b stF.c stF.lb stF.ub binVars cert.p mpLifted none cert.tree

/-- Theorem ILP-2: Pure-kernel certified EXACT 0-1 BINARY / MIXED-BINARY ILP INFEASIBILITY
    over ANY ordered field `K` (`ℚ`, `ℝ`, ...). -/
theorem BinaryILPInfeasCert.checkInfeasible_sound {K : Type u} [OrderedField K]
    (Arows : SparseMatQ) (b c : List Q) (lb ub : List (Option Q))
    (binVars : List Nat) (mpSys : ModPSystem) (cert : BinaryILPInfeasCert)
    (hOk : cert.checkInfeasible Arows b c lb ub binVars mpSys = true) :
    ¬ ∃ (x : Fin cert.n → K) (xInt : Fin cert.n → Int),
      IsBinaryILPFeasible cert.m cert.n Arows b lb ub binVars cert.p mpSys x xInt := by
  unfold BinaryILPInfeasCert.checkInfeasible at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨hLenA, hLenB⟩, hLenC⟩, hLenL⟩, hLenU⟩, hColsA⟩, hColsMP⟩, hBinLt⟩, hRest⟩
  cases hLift : applyLPIntLifts cert.m cert.n Arows b binVars mpSys cert.lpIntLifts with
  | none => rw [hLift] at hRest; simp at hRest
  | some mpLifted =>
    rw [hLift] at hRest
    cases hCut : applyCGCuts binVars ⟨cert.m, cert.n, Arows, b, c, lb, ub⟩ cert.cuts with
    | none => rw [hCut] at hRest; simp at hRest
    | some stF =>
      rw [hCut] at hRest
      have hLiftedCols : allModPColsLt cert.n mpLifted = true :=
        allModPColsLt_applyLPIntLifts cert.m cert.n Arows b binVars mpSys mpLifted cert.lpIntLifts hColsMP hLift
      have hCutsSound := applyCGCuts_sound (K := K) ⟨cert.m, cert.n, Arows, b, c, lb, ub⟩ stF
        binVars cert.p mpLifted cert.cuts hLenA hLenB hLenC hLenL hLenU hColsA hLiftedCols hBinLt hCut
      rintro ⟨x, xInt, hFeas⟩
      have hFeasL := applyLPIntLifts_sound cert.m cert.n Arows b lb ub binVars cert.p mpSys mpLifted
        cert.lpIntLifts hLift x xInt hFeas
      rcases hCutsSound.2.2 x xInt hFeasL with ⟨xF, xIntF, hFF, _⟩
      exact checkILPNode_infeas_sound stF.m stF.n stF.Arows stF.b stF.c stF.lb stF.ub binVars cert.p
        mpLifted cert.tree hCutsSound.1 hCutsSound.2.1 hRest xF xIntF hFF

end FacetEx
