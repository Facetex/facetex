/-
FacetExLean/HybridModP.lean
===========================
Pure-kernel soundness theorems for Coupled `LP / SOS |><| Mod-p` Hybrid
Infeasibility Proof Certificates (`FacetEx-Hybrid-ModP-Cert-v1`), valid
simultaneously over ANY ordered field `[OrderedField K]` (`ℚ`, `ℝ`, ...):
  - `checkDualLowerBound_sound`    : Reusable exact bounded-LP dual lower bound
                                     (shared with `BinaryILP.lean`!)
  - `checkModPComb_sound`          : Exact linear-combination soundness over `ℤ / pℤ`
  - `checkHybridLPModP_sound`      : Sequential `LP |><| Mod-p` coupled refutation
  - `checkHybridSOSModP_sound`     : Coupled `SOS |><| Mod-p` Positivstellensatz + `𝔽_p` refutation

Zero Mathlib, zero `sorry`, zero `native_decide`, zero `Lean.ofReduceBool`.
-/
import FacetExLean.Algebra
import FacetExLean.LP
import FacetExLean.SOS

namespace FacetEx
open OF

/-! ## Integer Helpers, Ordered-Field Bridges, and Mod-p Arithmetic -/

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (x = y) || memNat x ys

def listGetInt (xs : List Int) (i : Nat) : Int :=
  match xs, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs', i' + 1 => listGetInt xs' i'

def vecOfListInt (n : Nat) (xs : List Int) : Fin n → Int :=
  fun i => listGetInt xs i.val

def sumFinInt : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFinInt (fun i => f i.castSucc) + f (Fin.last _)

def dotFinInt {n : Nat} (a b : Fin n → Int) : Int :=
  sumFinInt (fun i => a i * b i)

theorem sumFinInt_zero (f : Fin 0 → Int) : sumFinInt f = 0 := rfl

theorem sumFinInt_succ {n : Nat} (f : Fin (n + 1) → Int) :
    sumFinInt f = sumFinInt (fun i : Fin n => f i.castSucc) + f (Fin.last n) := rfl

theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFinInt_const_zero (n : Nat) : sumFinInt (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinInt_succ, ih]

theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt_succ, ih]
    omega

theorem sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt_succ, ih]
    omega

theorem sumFinInt_single {n : Nat} (k : Fin n) (val : Int) :
    sumFinInt (fun i : Fin n => if i = k then val else 0) = val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [sumFinInt_succ]
    refine Fin.lastCases ?_ ?_ k
    · have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i h =>
        Nat.ne_of_lt i.isLt (congrArg (@Fin.val (n + 1)) h)
      have h0 : sumFinInt (fun i : Fin n => if i.castSucc = Fin.last n then val else (0 : Int)) = 0 := by
        have hfun : (fun i : Fin n => if i.castSucc = Fin.last n then val else (0 : Int)) = fun _ => 0 := by
          funext i; simp [hne i]
        rw [hfun]
        exact sumFinInt_const_zero n
      rw [h0]; simp
    · intro k'
      have h1 : sumFinInt (fun i : Fin n => if i.castSucc = k'.castSucc then val else (0 : Int)) = val := by
        have hfun : (fun i : Fin n => if i.castSucc = k'.castSucc then val else (0 : Int)) =
                    (fun i : Fin n => if i = k' then val else 0) := by
          funext i
          by_cases h : i = k'
          · subst h; simp
          · have h2 : i.castSucc ≠ k'.castSucc := fun hc =>
              h (Fin.ext (congrArg (@Fin.val (n + 1)) hc))
            simp [h, h2]
        rw [hfun]
        exact ih k'
      have hne : Fin.last n ≠ k'.castSucc := fun h =>
        Nat.ne_of_lt k'.isLt (congrArg (@Fin.val (n + 1)) h).symm
      rw [h1]; simp [hne]

theorem dvd_sumFinInt {n : Nat} {p : Int} {f : Fin n → Int}
    (h : ∀ i : Fin n, p ∣ f i) : p ∣ sumFinInt f := by
  induction n with
  | zero => exact Int.dvd_zero p
  | succ n ih =>
    rw [sumFinInt_succ]
    exact Int.dvd_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

section IntFieldBridges

variable {K : Type u} [OrderedField K]

theorem ofInt_le_iff {a b : Int} : ofInt (K := K) a ≼ ofInt b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hle : a ≤ b
    · exact hle
    · have hlt : b < a := by omega
      exact False.elim (not_le_of_lt (ofInt_lt (K := K) hlt) h)
  · exact ofInt_le

theorem ofInt_lt_iff {a b : Int} : ofInt (K := K) a ≺ ofInt b ↔ a < b := by
  constructor
  · intro h
    by_cases hlt : a < b
    · exact hlt
    · have hle : b ≤ a := by omega
      exact False.elim (not_le_of_lt h (ofInt_le hle))
  · exact ofInt_lt

theorem ofInt_injective {a b : Int} (h : ofInt (K := K) a = ofInt b) : a = b := by
  have h1 : a ≤ b := ofInt_le_iff.mp (by rw [h]; exact le_refl (ofInt (K := K) b))
  have h2 : b ≤ a := ofInt_le_iff.mp (by rw [h]; exact le_refl (ofInt (K := K) b))
  omega

theorem ofQ_ofInt (a : Int) : ofQ (K := K) (Q.ofInt a) = ofInt a := by
  unfold ofQ Q.ofInt Q.den div
  change ofInt (K := K) a ⊠ inv (ofNat 1) = ofInt a
  rw [ofNat_one]
  have hinv : inv (o : K) = o := by
    have h0 : (o : K) ≠ z := OrderedField.zero_ne_one.symm
    have h1 := mul_inv_cancel h0
    rw [one_mul] at h1
    exact h1
  rw [hinv, mul_one]

theorem ofInt_sumFinInt {n : Nat} (f : Fin n → Int) :
    ofInt (K := K) (sumFinInt f) = sumFin (fun i => ofInt (f i)) := by
  induction n with
  | zero => exact ofInt_zero
  | succ n ih =>
    rw [sumFinInt_succ, ofInt_add, ih, sumFin_succ]

theorem ofInt_dotFinInt {n : Nat} (a b : Fin n → Int) :
    ofInt (K := K) (dotFinInt a b) = dotFin (fun i => ofInt (a i)) (fun i => ofInt (b i)) := by
  unfold dotFinInt dotFin
  rw [ofInt_sumFinInt]
  exact sumFin_congr (fun i => ofInt_mul (a i) (b i))

/-- Binary predicate on an integer vector `xInt`. -/
def IsBinaryInt {n : Nat} (binVars : List Nat) (xInt : Fin n → Int) : Prop :=
  ∀ j : Fin n, memNat j.val binVars = true → xInt j = 0 ∨ xInt j = 1

end IntFieldBridges

/-! ## Sparse Mod-p Linear Systems & Exact Linear Combination Soundness -/

abbrev ModPRow := List (Nat × Int)
abbrev ModPSystem := List (ModPRow × Int)

def modPRowEntry : ModPRow → Nat → Int
  | [], _ => 0
  | (c, v) :: rest, j => (if c = j then v else 0) + modPRowEntry rest j

def modPRowDot {n : Nat} : ModPRow → (Fin n → Int) → Int
  | [], _ => 0
  | (c, v) :: rest, x =>
    (if h : c < n then v * x ⟨c, h⟩ else 0) + modPRowDot rest x

theorem sumFinInt_modPRowEntry_mul {n : Nat} (row : ModPRow) (x : Fin n → Int) :
    sumFinInt (fun j : Fin n => modPRowEntry row j.val * x j) = modPRowDot row x := by
  induction row with
  | nil =>
    unfold modPRowEntry modPRowDot
    rw [sumFinInt_congr (fun j => Int.zero_mul (x j))]
    exact sumFinInt_const_zero n
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    unfold modPRowEntry modPRowDot
    rw [sumFinInt_congr (fun j => Int.add_mul _ _ (x j)), sumFinInt_add, ih]
    congr 1
    by_cases hlt : c < n
    · simp only [hlt, ↓reduceDIte]
      have hfun : (fun j : Fin n => (if c = j.val then v else 0) * x j) =
                  (fun j : Fin n => if j = ⟨c, hlt⟩ then v * x ⟨c, hlt⟩ else 0) := by
        funext j
        by_cases hj : j = ⟨c, hlt⟩
        · subst hj; simp
        · have hne : c ≠ j.val := fun heq => hj (Fin.ext heq.symm)
          simp [hj, hne]
      rw [hfun]
      exact sumFinInt_single ⟨c, hlt⟩ (v * x ⟨c, hlt⟩)
    · simp only [hlt, ↓reduceDIte]
      have hfun : (fun j : Fin n => (if c = j.val then v else 0) * x j) = fun _ => 0 := by
        funext j
        have hne : c ≠ j.val := fun heq => hlt (heq ▸ j.isLt)
        simp [hne]
      rw [hfun]
      exact sumFinInt_const_zero n

/-- Exact satisfaction of a Mod-p linear congruence system by `x : Fin n → Int`. -/
def SatModP {n : Nat} (p : Int) (sys : ModPSystem) (x : Fin n → Int) : Prop :=
  ∀ r, r ∈ sys → p ∣ (modPRowDot r.1 x - r.2)

def modPCombCoeff : ModPSystem → List Int → Nat → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | (row, _) :: rs, yi :: ys, j => yi * modPRowEntry row j + modPCombCoeff rs ys j

def modPCombRhs : ModPSystem → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | (_, bi) :: rs, yi :: ys => yi * bi + modPCombRhs rs ys

def modPCombResidual {n : Nat} (x : Fin n → Int) : ModPSystem → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | (row, bi) :: rs, yi :: ys => yi * (modPRowDot row x - bi) + modPCombResidual x rs ys

theorem dvd_modPCombResidual {n : Nat} (p : Int) (sys : ModPSystem) (y : List Int)
    (x : Fin n → Int) (hSat : SatModP p sys x) :
    p ∣ modPCombResidual x sys y := by
  induction sys generalizing y with
  | nil => exact Int.dvd_zero p
  | cons r rs ih =>
    cases y with
    | nil => exact Int.dvd_zero p
    | cons yi ys =>
      rcases r with ⟨row, bi⟩
      unfold modPCombResidual
      have hr : p ∣ (modPRowDot row x - bi) := hSat (row, bi) (List.Mem.head rs)
      have hrs : SatModP p rs x := fun r' hr' => hSat r' (List.Mem.tail _ hr')
      exact Int.dvd_add (Int.dvd_mul_of_dvd_right hr) (ih ys hrs)

theorem modPCombResidual_eq {n : Nat} (sys : ModPSystem) (y : List Int) (x : Fin n → Int) :
    modPCombResidual x sys y =
      sumFinInt (fun j : Fin n => modPCombCoeff sys y j.val * x j) - modPCombRhs sys y := by
  induction sys generalizing y with
  | nil =>
    unfold modPCombResidual modPCombCoeff modPCombRhs
    rw [sumFinInt_congr (fun j => Int.zero_mul (x j)), sumFinInt_const_zero]
    rfl
  | cons r rs ih =>
    cases y with
    | nil =>
      unfold modPCombResidual modPCombCoeff modPCombRhs
      rw [sumFinInt_congr (fun j => Int.zero_mul (x j)), sumFinInt_const_zero]
      rfl
    | cons yi ys =>
      rcases r with ⟨row, bi⟩
      unfold modPCombResidual modPCombCoeff modPCombRhs
      rw [ih ys]
      have hdot : yi * modPRowDot row x =
          sumFinInt (fun j : Fin n => (yi * modPRowEntry row j.val) * x j) := by
        rw [← sumFinInt_modPRowEntry_mul row x]
        have hScale : ∀ (k : Nat) (f : Fin k → Int),
            yi * sumFinInt f = sumFinInt (fun j => yi * f j) := by
          intro k f
          induction k with
          | zero => simp [sumFinInt]
          | succ k ihk =>
            simp only [sumFinInt_succ, Int.mul_add, ihk]
        rw [hScale n (fun j => modPRowEntry row j.val * x j)]
        exact sumFinInt_congr (fun j => (Int.mul_assoc _ _ _).symm)
      rw [sumFinInt_congr (fun j => Int.add_mul _ _ (x j)), sumFinInt_add, ← hdot]
      rw [Int.mul_sub]
      omega

def checkModPComb (n : Nat) (p : Int) (sys : ModPSystem) (y targetA : List Int) (targetB : Int) : Bool :=
  decide ((1 : Int) < p) &&
  allFin n (fun j => decide ((modPCombCoeff sys y j.val - listGetInt targetA j.val) % p = 0)) &&
  decide ((modPCombRhs sys y - targetB) % p = 0)

/-- Core Mod-p soundness theorem: any verified `ℤ/pℤ` linear combination of `sys`
    yields a valid congruence `(targetA · x - targetB) ≡ 0 (mod p)`. -/
theorem checkModPComb_sound {n : Nat} (p : Int) (sys : ModPSystem)
    (y targetA : List Int) (targetB : Int)
    (hOk : checkModPComb n p sys y targetA targetB = true)
    (x : Fin n → Int) (hSat : SatModP p sys x) :
    p ∣ (dotFinInt (vecOfListInt n targetA) x - targetB) := by
  simp only [checkModPComb, Bool.and_eq_true, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨_hp, hA⟩, hB⟩
  have hRes : p ∣ (sumFinInt (fun j : Fin n => modPCombCoeff sys y j.val * x j) - modPCombRhs sys y) := by
    rw [← modPCombResidual_eq sys y x]
    exact dvd_modPCombResidual p sys y x hSat
  have hDiffA : p ∣ (sumFinInt (fun j : Fin n => modPCombCoeff sys y j.val * x j) -
                     dotFinInt (vecOfListInt n targetA) x) := by
    unfold dotFinInt vecOfListInt
    rw [← sumFinInt_sub]
    apply dvd_sumFinInt
    intro j
    have hj : (modPCombCoeff sys y j.val - listGetInt targetA j.val) % p = 0 :=
      of_decide_eq_true (allFin_sound hA j)
    have hdvd : p ∣ (modPCombCoeff sys y j.val - listGetInt targetA j.val) :=
      Int.dvd_iff_emod_eq_zero.mpr hj
    rw [← Int.sub_mul]
    exact Int.dvd_mul_of_dvd_left hdvd
  have hDiffB : p ∣ (modPCombRhs sys y - targetB) := Int.dvd_iff_emod_eq_zero.mpr hB
  have hComb : p ∣ ((sumFinInt (fun j : Fin n => modPCombCoeff sys y j.val * x j) - modPCombRhs sys y)
                    - (sumFinInt (fun j : Fin n => modPCombCoeff sys y j.val * x j) - dotFinInt (vecOfListInt n targetA) x)
                    + (modPCombRhs sys y - targetB)) :=
    Int.dvd_add (Int.dvd_sub hRes hDiffA) hDiffB
  have hEq : (sumFinInt (fun j : Fin n => modPCombCoeff sys y j.val * x j) - modPCombRhs sys y)
              - (sumFinInt (fun j : Fin n => modPCombCoeff sys y j.val * x j) - dotFinInt (vecOfListInt n targetA) x)
              + (modPCombRhs sys y - targetB) =
             dotFinInt (vecOfListInt n targetA) x - targetB := by omega
  rw [hEq] at hComb
  exact hComb

theorem modPRefute_false {p : Int} (hp : 1 < p) (h : p ∣ (0 - (1 : Int))) : False := by
  have h1 : p ∣ (1 : Int) := by
    have hneg : p ∣ -(0 - (1 : Int)) := Int.dvd_neg.mpr h
    simpa using hneg
  have hle : p ≤ 1 := Int.le_of_dvd (by decide) h1
  omega

theorem modPUnit_eq {p x v : Int} (hp : 1 < p) (hx : x = 0 ∨ x = 1)
    (hv : v = 0 ∨ v = 1) (h : p ∣ (x - v)) : x = v := by
  rcases hx with rfl | rfl <;> rcases hv with rfl | rfl
  · rfl
  · exact False.elim (modPRefute_false hp h)
  · have hle : p ≤ 1 := Int.le_of_dvd (by decide) (by simpa using h)
    omega
  · rfl

theorem modPRes_false {p x r : Int} (_hp : 1 < p) (hx : x = 0 ∨ x = 1)
    (hr1 : 2 ≤ r) (hr2 : r < p) (h : p ∣ (x - r)) : False := by
  rcases hx with rfl | rfl
  · have hd : p ∣ r := by
      have hneg := Int.dvd_neg.mpr h
      simpa using hneg
    have hle : p ≤ r := Int.le_of_dvd (by omega) hd
    omega
  · have hd : p ∣ (r - 1) := by
      have hneg := Int.dvd_neg.mpr h
      have heq : -(1 - r) = r - 1 := by omega
      rw [heq] at hneg
      exact hneg
    have hle : p ≤ r - 1 := Int.le_of_dvd (by omega) hd
    omega

theorem mod2Pair_eq {x1 x2 rhs : Int} (h1 : x1 = 0 ∨ x1 = 1) (h2 : x2 = 0 ∨ x2 = 1)
    (hr : rhs = 0 ∨ rhs = 1) (hd : (2 : Int) ∣ (x1 + x2 - rhs)) :
    (rhs = 0 → x1 - x2 = 0) ∧ (rhs = 1 → x1 + x2 = 1) := by
  have hm : (x1 + x2 - rhs) % 2 = 0 := Int.dvd_iff_emod_eq_zero.mp hd
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases hr with rfl | rfl <;> omega

/-- Convert dense `List Int` into a `ModPRow` of length `n`. -/
def denseIntToModPRow (n : Nat) (cs : List Int) : ModPRow :=
  finList n (fun j => (j.val, listGetInt cs j.val))

theorem modPRowDot_denseIntToModPRow {n : Nat} (cs : List Int) (x : Fin n → Int) :
    modPRowDot (denseIntToModPRow n cs) x = dotFinInt (vecOfListInt n cs) x := by
  unfold denseIntToModPRow dotFinInt vecOfListInt
  rw [← sumFinInt_modPRowEntry_mul]
  -- Direct induction on list built by finList
  have hAux : ∀ (k : Nat) (f : Fin k → Nat × Int),
      modPRowDot (finList k f) x =
      sumFinInt (fun i : Fin k => if h : (f i).1 < n then (f i).2 * x ⟨(f i).1, h⟩ else 0) := by
    intro k f
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold finList modPRowDot
      rw [ih (fun i => f i.succ)]
      -- Split sumFinInt at index 0
      clear ih
      have hFront : ∀ (m : Nat) (g : Fin (m + 1) → Int),
          sumFinInt g = g ⟨0, Nat.zero_lt_succ m⟩ + sumFinInt (fun i : Fin m => g i.succ) := by
        intro m g
        induction m with
        | zero => simp [sumFinInt]
        | succ m ihM =>
          rw [sumFinInt_succ, ihM (fun i : Fin (m + 1) => g i.castSucc), Int.add_assoc]
          congr 1
      rw [hFront k _]
  rw [sumFinInt_modPRowEntry_mul]
  rw [hAux n (fun j : Fin n => (j.val, listGetInt cs j.val))]
  apply sumFinInt_congr
  intro j
  simp [j.isLt]

/-- Convert dense `List Int` into a `SparseRowQ` of length `n`. -/
def denseIntToSparseRowQ (n : Nat) (cs : List Int) : SparseRowQ :=
  finList n (fun j => (j.val, Q.ofInt (listGetInt cs j.val)))

theorem rowDotQ_denseIntToSparseRowQ {K : Type u} [OrderedField K]
    {n : Nat} (cs : List Int) (x : Fin n → K) :
    rowDotQ (K := K) (denseIntToSparseRowQ n cs) x =
      dotFin (fun j => ofInt (listGetInt cs j.val)) x := by
  unfold denseIntToSparseRowQ dotFin
  have hAux : ∀ (k : Nat) (f : Fin k → Nat × Q),
      rowDotQ (K := K) (finList k f) x =
      sumFin (fun i : Fin k => if h : (f i).1 < n then ofQ (f i).2 ⊠ x ⟨(f i).1, h⟩ else z) := by
    intro k f
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold finList rowDotQ
      rw [ih (fun i => f i.succ), sumFin_succ_front]
  rw [hAux n (fun j : Fin n => (j.val, Q.ofInt (listGetInt cs j.val)))]
  apply sumFin_congr
  intro j
  simp [j.isLt, ofQ_ofInt]

/-! ## Reusable Exact Bounded-LP Dual Lower Bound (Shared by HybridModP & BinaryILP) -/

def dualBoundTerm (lb ub : List (Option Q)) (s : List Q) (j : Nat) : Option Q :=
  let sj := listGetQ s j
  if Q.posb sj then
    match optGetQ lb j with | none => none | some l => some (Q.mul sj l)
  else if Q.negb sj then
    match optGetQ ub j with | none => none | some u => some (Q.mul sj u)
  else some Q.zero

def dualBoundTermQ (lb ub : List (Option Q)) (s : List Q) (j : Nat) : Q :=
  match dualBoundTerm lb ub s j with
  | none => Q.zero
  | some q => q

structure DualBoundWitness where
  y       : List Q
  aty     : List Q
  s       : List Q
  byVal   : Q
  bndSum  : Q
  dLb     : Q
  atySums : Option (List SumWitness) := none
  bySum   : SumWitness := SumWitness.direct
  bndSumW : SumWitness := SumWitness.direct

def checkDualLowerBound (m n : Nat) (Arows : SparseMatQ) (b : List Q)
    (lb ub : List (Option Q)) (c : List Q) (w : DualBoundWitness) : Bool :=
  checkSparseMatTransVec m n Arows w.y w.aty w.atySums &&
  allFin n (fun j => Q.eqb (Q.sub (listGetQ c j.val) (listGetQ w.aty j.val)) (listGetQ w.s j.val)) &&
  allFin n (fun j => (dualBoundTerm lb ub w.s j.val).isSome) &&
  checkDotEq m b w.y w.byVal w.bySum &&
  checkSumWith (finList n (fun j => dualBoundTermQ lb ub w.s j.val)) w.bndSum w.bndSumW &&
  Q.eqb (Q.add w.byVal w.bndSum) w.dLb

/-- Core Bounded-LP Dual Lower Bound Soundness over ANY ordered field `K`:
    Every LP-feasible `x` satisfies `dLb ≤ c^T x`. -/
theorem checkDualLowerBound_sound {K : Type u} [OrderedField K]
    (m n : Nat) (Arows : SparseMatQ) (b : List Q)
    (lb ub : List (Option Q)) (c : List Q) (w : DualBoundWitness)
    (hOk : checkDualLowerBound m n Arows b lb ub c w = true)
    (x : Fin n → K) (hFeas : IsLPFeasible m n Arows b lb ub x) :
    ofQ (K := K) w.dLb ≼ dotFin (vecOfListQ n c) x := by
  simp only [checkDualLowerBound, Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨hAty, hStat⟩, hBT⟩, hBy⟩, hBS⟩, hSumEq⟩
  have hAtyEq := checkSparseMatTransVec_sound (K := K) m n Arows w.y w.aty w.atySums hAty
  have hByEq := checkDotEq_sound (K := K) m b w.y w.byVal w.bySum hBy
  have hBSEq := checkSumWith_sound (K := K) _ w.bndSum w.bndSumW hBS
  rw [sumListQ_finList] at hBSEq
  have hDlEq : ofQ (K := K) w.byVal ⊞ ofQ w.bndSum = ofQ w.dLb := by
    rw [← ofQ_add]; exact ofQ_eq_of_eqb hSumEq
  -- c^T x = (A^T y)^T x + s^T x = b^T y + s^T x
  have hcEq : ∀ j : Fin n,
      vecOfListQ (K := K) n c j =
      matVec (matTrans (sparseMat (K := K) m n Arows)) (vecOfListQ m w.y) j ⊞
      vecOfListQ n w.s j := by
    intro j
    have hst := ofQ_eq_of_eqb (K := K) (allFin_sound hStat j)
    rw [ofQ_sub (K := K)] at hst
    rw [hAtyEq j]
    unfold vecOfListQ
    rw [← hst, add_comm, sub_add_cancel]
  have hSplit : dotFin (vecOfListQ (K := K) n c) x =
      ofQ w.byVal ⊞ dotFin (vecOfListQ n w.s) x := by
    rw [dotFin_congr_left hcEq, dotFin_add_left]
    congr 1
    calc dotFin (matVec (matTrans (sparseMat (K := K) m n Arows)) (vecOfListQ m w.y)) x
        = dotFin (vecOfListQ m w.y) (matVec (sparseMat m n Arows) x) := (dotFin_matVec_adj _ _ _).symm
      _ = dotFin (vecOfListQ m w.y) (vecOfListQ m b) := dotFin_congr_right hFeas.1
      _ = dotFin (vecOfListQ m b) (vecOfListQ m w.y) := dotFin_comm _ _
      _ = ofQ w.byVal := hByEq
  have hSGe : ofQ (K := K) w.bndSum ≼ dotFin (vecOfListQ n w.s) x := by
    rw [← hBSEq]
    unfold dotFin
    apply sumFin_le_sumFin
    intro j
    have hj := allFin_sound hBT j
    have hbj := hFeas.2 j
    unfold vecOfListQ dualBoundTermQ dualBoundTerm
    unfold dualBoundTerm at hj
    cases hp : Q.posb (listGetQ w.s j.val)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      cases hn : Q.negb (listGetQ w.s j.val)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnum0 : (listGetQ w.s j.val).num = 0 := by
          unfold Q.posb at hp; unfold Q.negb at hn
          simp only [decide_eq_false_iff_not] at hp hn
          omega
        have hz0 : ofQ (K := K) (listGetQ w.s j.val) = z :=
          ofQ_eq_zero_of_isZero (by unfold Q.isZero; exact decide_eq_true hnum0)
        rw [hz0, zero_mul, ofQ_zero]
        exact le_refl z
      · simp only [hn, ↓reduceIte] at hj ⊢
        cases hu : optGetQ ub j.val with
        | none => rw [hu] at hj; cases hj
        | some u =>
          have hxu : x j ≼ ofQ (K := K) u := by simpa [hu] using hbj.2
          simp only [ofQ_mul]
          exact mul_le_mul_of_nonpos_left (ofQ_neg_of_negb hn).1 hxu
    · simp only [hp, ↓reduceIte] at hj ⊢
      cases hl : optGetQ lb j.val with
      | none => rw [hl] at hj; cases hj
      | some l =>
        have hlx : ofQ (K := K) l ≼ x j := by simpa [hl] using hbj.1
        simp only [ofQ_mul]
        exact mul_le_mul_of_nonneg_left (ofQ_pos_of_posb hp).1 hlx
  rw [← hDlEq, hSplit]
  exact add_le_add_left (ofQ w.byVal) hSGe

/-- Helper: appending a single equality row `(row, rhs)` to `(m, Arows, b)` preserves `IsLPFeasible`. -/
theorem rowGet_append_eq (Arows : SparseMatQ) (row : SparseRowQ) (i : Nat) :
    rowGet (Arows ++ [row]) i =
      if i < Arows.length then rowGet Arows i
      else if i = Arows.length then row
      else [] := by
  induction Arows generalizing i with
  | nil =>
    cases i with
    | zero => simp [rowGet]
    | succ i' => simp [rowGet]
  | cons r rs ih =>
    cases i with
    | zero => simp [rowGet]
    | succ i' =>
      simp only [List.cons_append, rowGet, List.length_cons]
      rw [ih i']
      by_cases hlt : i' < rs.length
      · have hlt' : i' + 1 < rs.length + 1 := Nat.succ_lt_succ hlt
        simp [hlt, hlt']
      · by_cases heq : i' = rs.length
        · subst heq; simp
        · have h1 : ¬ i' + 1 < rs.length + 1 := by omega
          simp [hlt, heq, h1]

theorem listGetQ_append_eq (b : List Q) (rhs : Q) (i : Nat) :
    listGetQ (b ++ [rhs]) i =
      if i < b.length then listGetQ b i
      else if i = b.length then rhs
      else Q.zero := by
  induction b generalizing i with
  | nil =>
    cases i with
    | zero => simp [listGetQ]
    | succ i' => simp [listGetQ]
  | cons x xs ih =>
    cases i with
    | zero => simp [listGetQ]
    | succ i' =>
      simp only [List.cons_append, listGetQ, List.length_cons]
      rw [ih i']
      by_cases hlt : i' < xs.length
      · have hlt' : i' + 1 < xs.length + 1 := Nat.succ_lt_succ hlt
        simp [hlt, hlt']
      · by_cases heq : i' = xs.length
        · subst heq; simp
        · have h1 : ¬ i' + 1 < xs.length + 1 := by omega
          simp [hlt, heq, h1]

theorem isLPFeasible_append_row {K : Type u} [OrderedField K]
    (m n : Nat) (Arows : SparseMatQ) (b : List Q)
    (lb ub : List (Option Q)) (row : SparseRowQ) (rhs : Q)
    (hLenA : Arows.length = m) (hLenB : b.length = m)
    (x : Fin n → K)
    (hFeas : IsLPFeasible m n Arows b lb ub x)
    (hRow : rowDotQ row x = ofQ rhs) :
    IsLPFeasible (m + 1) n (Arows ++ [row]) (b ++ [rhs]) lb ub x := by
  refine ⟨?_, hFeas.2⟩
  intro i
  rw [matVec_sparseMat, rowGet_append_eq, hLenA]
  unfold vecOfListQ
  rw [listGetQ_append_eq, hLenB]
  by_cases hlt : i.val < m
  · simp only [hlt, ↓reduceIte]
    have hi := hFeas.1 ⟨i.val, hlt⟩
    rw [matVec_sparseMat] at hi
    exact hi
  · have heq : i.val = m := by omega
    simp only [heq, Nat.lt_irrefl, ↓reduceIte]
    exact hRow

/-! ## Mode 1: `FacetEx-Hybrid-ModP-Cert-v1` (`LP_MODP`) -/

inductive HybridLPStep where
  | lpRowModP (uLP aty : List Q) (cInt : List Int) (gammaInt : Int)
      (atySums : Option (List SumWitness) := none) (ubSum : SumWitness := SumWitness.direct)
  | lpDualPinch (cInt : List Int) (gammaInt : Int) (loW hiW : DualBoundWitness)
  | modPUnitToLP (col : Nat) (val : Int) (yModP : List Int)
  | mod2PairToLP (c1 c2 : Nat) (rhs : Int) (yModP : List Int)

inductive HybridLPTerm where
  | modPRefutation (yRefute : List Int)
  | lpFarkas (cert : LPInfeasCert)
  | lpIntGap (cInt : List Int) (kInt : Int) (loW hiW : DualBoundWitness)
  | binaryResidue (col : Nat) (res : Int) (yModP : List Int)

structure HybridLPModPCert where
  steps : List HybridLPStep
  term  : HybridLPTerm

def checkHybridLPTerm (m n : Nat) (p : Int) (binVars : List Nat)
    (Arows : SparseMatQ) (b : List Q) (lb ub : List (Option Q))
    (mpSys : ModPSystem) : HybridLPTerm → Bool
  | HybridLPTerm.modPRefutation yRef =>
    checkModPComb n p mpSys yRef [] 1
  | HybridLPTerm.lpFarkas fcert =>
    decide (fcert.dimM = m) && decide (fcert.dimN = n) &&
    LPInfeasCert.checkInfeasible Arows b lb ub fcert
  | HybridLPTerm.lpIntGap cInt kInt loW hiW =>
    let cQ := finList n (fun j => Q.ofInt (listGetInt cInt j.val))
    let negCQ := finList n (fun j => Q.ofInt (-(listGetInt cInt j.val)))
    checkDualLowerBound m n Arows b lb ub cQ loW &&
    checkDualLowerBound m n Arows b lb ub negCQ hiW &&
    (Q.ltb (Q.neg hiW.dLb) loW.dLb ||
      (Q.ltb (Q.ofInt kInt) loW.dLb && Q.ltb (Q.neg hiW.dLb) (Q.ofInt (kInt + 1))))
  | HybridLPTerm.binaryResidue col res yModP =>
    decide (col < n) && memNat col binVars &&
    decide ((2 : Int) ≤ res) && decide (res < p) &&
    checkModPComb n p mpSys yModP (finList n (fun j => if j.val = col then 1 else 0)) res

theorem listGetQ_finList {n : Nat} (f : Fin n → Q) (j : Fin n) :
    listGetQ (finList n f) j.val = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    unfold finList
    cases j using Fin.cases with
    | zero => rfl
    | succ j' => exact ih (fun i => f i.succ) j'

theorem listGetInt_finList {n : Nat} (f : Fin n → Int) (j : Fin n) :
    listGetInt (finList n f) j.val = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    unfold finList
    cases j using Fin.cases with
    | zero => rfl
    | succ j' => exact ih (fun i => f i.succ) j'

theorem checkHybridLPTerm_sound {K : Type u} [OrderedField K]
    (m n : Nat) (p : Int) (binVars : List Nat)
    (Arows : SparseMatQ) (b : List Q) (lb ub : List (Option Q))
    (mpSys : ModPSystem) (term : HybridLPTerm)
    (hOk : checkHybridLPTerm m n p binVars Arows b lb ub mpSys term = true)
    (xInt : Fin n → Int)
    (hLP : IsLPFeasible (K := K) m n Arows b lb ub (fun j => ofInt (xInt j)))
    (hBin : IsBinaryInt binVars xInt)
    (hMP : SatModP p mpSys xInt) : False := by
  cases term with
  | modPRefutation yRef =>
    have hp : 1 < p := by
      unfold checkHybridLPTerm checkModPComb at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      exact hOk.1.1
    have hd := checkModPComb_sound p mpSys yRef [] 1 hOk xInt hMP
    have h0 : dotFinInt (vecOfListInt n []) xInt = 0 := by
      unfold dotFinInt vecOfListInt
      have hfun : (fun j : Fin n => listGetInt [] j.val * xInt j) = fun _ => 0 := by
        funext j; simp [listGetInt]
      rw [hfun]
      exact sumFinInt_const_zero n
    rw [h0] at hd
    exact modPRefute_false hp hd
  | lpFarkas fcert =>
    simp only [checkHybridLPTerm, Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨hm, hn⟩, hf⟩
    have hNo := LPInfeasCert.checkInfeasible_sound (K := K) Arows b lb ub fcert hf
    rw [hm, hn] at hNo
    exact hNo ⟨fun j => ofInt (xInt j), hLP⟩
  | lpIntGap cInt kInt loW hiW =>
    simp only [checkHybridLPTerm, Bool.and_eq_true] at hOk
    rcases hOk with ⟨⟨hLo, hHi⟩, hGap⟩
    have hLoB := checkDualLowerBound_sound (K := K) m n Arows b lb ub _ loW hLo _ hLP
    have hHiB := checkDualLowerBound_sound (K := K) m n Arows b lb ub _ hiW hHi _ hLP
    have hDotPos : dotFin (vecOfListQ (K := K) n (finList n (fun j => Q.ofInt (listGetInt cInt j.val))))
        (fun j => ofInt (xInt j)) = ofInt (dotFinInt (vecOfListInt n cInt) xInt) := by
      rw [ofInt_dotFinInt]
      apply dotFin_congr_left
      intro j
      unfold vecOfListQ vecOfListInt
      rw [listGetQ_finList, ofQ_ofInt]
    have hDotNeg : dotFin (vecOfListQ (K := K) n (finList n (fun j => Q.ofInt (-(listGetInt cInt j.val)))))
        (fun j => ofInt (xInt j)) = ⊝(ofInt (dotFinInt (vecOfListInt n cInt) xInt)) := by
      rw [← hDotPos, ← dotFin_neg_left]
      apply dotFin_congr_left
      intro j
      unfold vecOfListQ
      rw [listGetQ_finList, listGetQ_finList, ofQ_ofInt, ofQ_ofInt, ofInt_neg]
    rw [hDotPos] at hLoB
    rw [hDotNeg] at hHiB
    have hUpB : ofInt (K := K) (dotFinInt (vecOfListInt n cInt) xInt) ≼ ofQ (Q.neg hiW.dLb) := by
      rw [ofQ_neg]
      have h1 := neg_le_neg hHiB
      rw [neg_neg] at h1
      exact h1
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hGap
    cases hGap with
    | inl hCross =>
      exact not_le_of_lt (ofQ_lt_of_ltb (K := K) hCross) (le_trans hLoB hUpB)
    | inr hStrict =>
      have hkLo : ofInt (K := K) kInt ≺ ofInt (dotFinInt (vecOfListInt n cInt) xInt) := by
        rw [← ofQ_ofInt]
        exact lt_of_lt_of_le (ofQ_lt_of_ltb hStrict.1) hLoB
      have hkHi : ofInt (K := K) (dotFinInt (vecOfListInt n cInt) xInt) ≺ ofInt (kInt + 1) := by
        rw [← ofQ_ofInt (K := K) (kInt + 1)]
        exact lt_of_le_of_lt hUpB (ofQ_lt_of_ltb hStrict.2)
      have h1 : kInt < dotFinInt (vecOfListInt n cInt) xInt := ofInt_lt_iff.mp hkLo
      have h2 : dotFinInt (vecOfListInt n cInt) xInt < kInt + 1 := ofInt_lt_iff.mp hkHi
      omega
  | binaryResidue col res yModP =>
    simp only [checkHybridLPTerm, Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨⟨⟨hcol, hmem⟩, hr1⟩, hr2⟩, hcomb⟩
    have hp : 1 < p := by omega
    have hd := checkModPComb_sound p mpSys yModP _ res hcomb xInt hMP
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
    exact modPRes_false hp (hBin ⟨col, hcol⟩ hmem) hr1 hr2 hd

def checkHybridLPSteps (m n : Nat) (p : Int) (binVars : List Nat)
    (Arows : SparseMatQ) (b : List Q) (lb ub : List (Option Q))
    (mpSys : ModPSystem) (steps : List HybridLPStep) (term : HybridLPTerm) : Bool :=
  match steps with
  | [] => checkHybridLPTerm m n p binVars Arows b lb ub mpSys term
  | st :: rest =>
    match st with
    | HybridLPStep.lpRowModP uLP aty cInt gammaInt atySums ubSum =>
      checkSparseMatTransVec m n Arows uLP aty atySums &&
      allFin n (fun j => Q.eqb (listGetQ aty j.val) (Q.ofInt (listGetInt cInt j.val))) &&
      checkDotEq m b uLP (Q.ofInt gammaInt) ubSum &&
      checkHybridLPSteps m n p binVars Arows b lb ub
        (mpSys ++ [(denseIntToModPRow n cInt, gammaInt)]) rest term
    | HybridLPStep.lpDualPinch cInt gammaInt loW hiW =>
      let cQ := finList n (fun j => Q.ofInt (listGetInt cInt j.val))
      let negCQ := finList n (fun j => Q.ofInt (-(listGetInt cInt j.val)))
      checkDualLowerBound m n Arows b lb ub cQ loW &&
      checkDualLowerBound m n Arows b lb ub negCQ hiW &&
      Q.ltb (Q.ofInt (gammaInt - 1)) loW.dLb &&
      Q.ltb (Q.neg hiW.dLb) (Q.ofInt (gammaInt + 1)) &&
      checkHybridLPSteps (m + 1) n p binVars
        (Arows ++ [denseIntToSparseRowQ n cInt]) (b ++ [Q.ofInt gammaInt]) lb ub
        (mpSys ++ [(denseIntToModPRow n cInt, gammaInt)]) rest term
    | HybridLPStep.modPUnitToLP col val yModP =>
      decide (col < n) && memNat col binVars &&
      (decide (val = 0) || decide (val = 1)) &&
      checkModPComb n p mpSys yModP (finList n (fun j => if j.val = col then 1 else 0)) val &&
      checkHybridLPSteps (m + 1) n p binVars
        (Arows ++ [[(col, Q.one)]]) (b ++ [Q.ofInt val]) lb ub mpSys rest term
    | HybridLPStep.mod2PairToLP c1 c2 rhs yModP =>
      decide (p = 2) && decide (c1 < n) && decide (c2 < n) && decide (c1 ≠ c2) &&
      memNat c1 binVars && memNat c2 binVars &&
      (decide (rhs = 0) || decide (rhs = 1)) &&
      checkModPComb n 2 mpSys yModP
        (finList n (fun j => if j.val = c1 || j.val = c2 then 1 else 0)) rhs &&
      let newRow : SparseRowQ := if rhs = 0 then [(c1, Q.one), (c2, Q.neg Q.one)] else [(c1, Q.one), (c2, Q.one)]
      let newB : Q := if rhs = 0 then Q.zero else Q.one
      checkHybridLPSteps (m + 1) n p binVars
        (Arows ++ [newRow]) (b ++ [newB]) lb ub mpSys rest term

theorem satModP_append_one {n : Nat} {p : Int} {sys : ModPSystem} {r : ModPRow × Int}
    {x : Fin n → Int} (hSys : SatModP p sys x) (hR : p ∣ (modPRowDot r.1 x - r.2)) :
    SatModP p (sys ++ [r]) x := by
  intro r' hr'
  rw [List.mem_append, List.mem_singleton] at hr'
  cases hr' with
  | inl h => exact hSys r' h
  | inr h => subst h; exact hR

theorem checkHybridLPSteps_sound {K : Type u} [OrderedField K]
    (m n : Nat) (p : Int) (binVars : List Nat)
    (Arows : SparseMatQ) (b : List Q) (lb ub : List (Option Q))
    (mpSys : ModPSystem) (steps : List HybridLPStep) (term : HybridLPTerm)
    (hLenA : Arows.length = m) (hLenB : b.length = m)
    (hOk : checkHybridLPSteps m n p binVars Arows b lb ub mpSys steps term = true)
    (xInt : Fin n → Int)
    (hLP : IsLPFeasible (K := K) m n Arows b lb ub (fun j => ofInt (xInt j)))
    (hBin : IsBinaryInt binVars xInt)
    (hMP : SatModP p mpSys xInt) : False := by
  induction steps generalizing m Arows b mpSys with
  | nil =>
    exact checkHybridLPTerm_sound m n p binVars Arows b lb ub mpSys term hOk xInt hLP hBin hMP
  | cons st rest ih =>
    cases st with
    | lpRowModP uLP aty cInt gammaInt atySums ubSum =>
      simp only [checkHybridLPSteps, Bool.and_eq_true] at hOk
      rcases hOk with ⟨⟨⟨hAty, hEqC⟩, hUb⟩, hRest⟩
      have hAtyEq := checkSparseMatTransVec_sound (K := K) m n Arows uLP aty atySums hAty
      have hUbEq := checkDotEq_sound (K := K) m b uLP (Q.ofInt gammaInt) ubSum hUb
      have hIntEq : ofInt (K := K) (dotFinInt (vecOfListInt n cInt) xInt) = ofInt gammaInt := by
        rw [ofInt_dotFinInt]
        have hCvec : ∀ j : Fin n,
            ofInt (K := K) (vecOfListInt n cInt j) =
            matVec (matTrans (sparseMat (K := K) m n Arows)) (vecOfListQ m uLP) j := by
          intro j
          rw [hAtyEq j]
          have hj := ofQ_eq_of_eqb (K := K) (allFin_sound hEqC j)
          rw [ofQ_ofInt] at hj
          exact hj.symm
        rw [dotFin_congr_left hCvec, ← dotFin_matVec_adj,
            dotFin_congr_right hLP.1, dotFin_comm, hUbEq, ofQ_ofInt]
      have hZ : dotFinInt (vecOfListInt n cInt) xInt = gammaInt := ofInt_injective hIntEq
      have hMP' : SatModP p (mpSys ++ [(denseIntToModPRow n cInt, gammaInt)]) xInt := by
        apply satModP_append_one hMP
        rw [modPRowDot_denseIntToModPRow, hZ, Int.sub_self]
        exact Int.dvd_zero p
      exact ih m Arows b _ hLenA hLenB hRest hLP hMP'
    | lpDualPinch cInt gammaInt loW hiW =>
      simp only [checkHybridLPSteps, Bool.and_eq_true] at hOk
      rcases hOk with ⟨⟨⟨⟨hLo, hHi⟩, hLtLo⟩, hLtHi⟩, hRest⟩
      have hLoB := checkDualLowerBound_sound (K := K) m n Arows b lb ub _ loW hLo _ hLP
      have hHiB := checkDualLowerBound_sound (K := K) m n Arows b lb ub _ hiW hHi _ hLP
      have hDotPos : dotFin (vecOfListQ (K := K) n (finList n (fun j => Q.ofInt (listGetInt cInt j.val))))
          (fun j => ofInt (xInt j)) = ofInt (dotFinInt (vecOfListInt n cInt) xInt) := by
        rw [ofInt_dotFinInt]
        apply dotFin_congr_left; intro j; unfold vecOfListQ vecOfListInt
        rw [listGetQ_finList, ofQ_ofInt]
      have hDotNeg : dotFin (vecOfListQ (K := K) n (finList n (fun j => Q.ofInt (-(listGetInt cInt j.val)))))
          (fun j => ofInt (xInt j)) = ⊝(ofInt (dotFinInt (vecOfListInt n cInt) xInt)) := by
        rw [← hDotPos, ← dotFin_neg_left]
        apply dotFin_congr_left; intro j; unfold vecOfListQ
        rw [listGetQ_finList, listGetQ_finList, ofQ_ofInt, ofQ_ofInt, ofInt_neg]
      rw [hDotPos] at hLoB
      rw [hDotNeg] at hHiB
      have hUpB : ofInt (K := K) (dotFinInt (vecOfListInt n cInt) xInt) ≼ ofQ (Q.neg hiW.dLb) := by
        rw [ofQ_neg]
        have h1 := neg_le_neg hHiB
        rw [neg_neg] at h1
        exact h1
      have h1 : gammaInt - 1 < dotFinInt (vecOfListInt n cInt) xInt := by
        apply ofInt_lt_iff (K := K).mp
        rw [← ofQ_ofInt]
        exact lt_of_lt_of_le (ofQ_lt_of_ltb hLtLo) hLoB
      have h2 : dotFinInt (vecOfListInt n cInt) xInt < gammaInt + 1 := by
        apply ofInt_lt_iff (K := K).mp
        rw [← ofQ_ofInt (K := K) (gammaInt + 1)]
        exact lt_of_le_of_lt hUpB (ofQ_lt_of_ltb hLtHi)
      have hZ : dotFinInt (vecOfListInt n cInt) xInt = gammaInt := by omega
      have hRowLP : rowDotQ (K := K) (denseIntToSparseRowQ n cInt) (fun j => ofInt (xInt j)) =
          ofQ (Q.ofInt gammaInt) := by
        rw [rowDotQ_denseIntToSparseRowQ, ← ofInt_dotFinInt, ofQ_ofInt]
        exact congrArg ofInt hZ
      have hLP' := isLPFeasible_append_row m n Arows b lb ub _ _ hLenA hLenB _ hLP hRowLP
      have hMP' : SatModP p (mpSys ++ [(denseIntToModPRow n cInt, gammaInt)]) xInt := by
        apply satModP_append_one hMP
        rw [modPRowDot_denseIntToModPRow, hZ, Int.sub_self]
        exact Int.dvd_zero p
      exact ih (m + 1) _ _ _ (by simp [hLenA]) (by simp [hLenB]) hRest hLP' hMP'
    | modPUnitToLP col val yModP =>
      simp only [checkHybridLPSteps, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hOk
      rcases hOk with ⟨⟨⟨⟨hcol, hmem⟩, hval⟩, hcomb⟩, hRest⟩
      have hp : 1 < p := by
        unfold checkModPComb at hcomb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb
        exact hcomb.1.1
      have hd := checkModPComb_sound p mpSys yModP _ val hcomb xInt hMP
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
      have hxEq : xInt ⟨col, hcol⟩ = val := modPUnit_eq hp (hBin ⟨col, hcol⟩ hmem) hval hd
      have hRowLP : rowDotQ (K := K) [(col, Q.one)] (fun j => ofInt (xInt j)) = ofQ (Q.ofInt val) := by
        simp only [rowDotQ, hcol, ↓reduceDIte, ofQ_one, one_mul, add_zero, ofQ_ofInt, hxEq]
      have hLP' := isLPFeasible_append_row m n Arows b lb ub _ _ hLenA hLenB _ hLP hRowLP
      exact ih (m + 1) _ _ mpSys (by simp [hLenA]) (by simp [hLenB]) hRest hLP' hMP
    | mod2PairToLP c1 c2 rhs yModP =>
      simp only [checkHybridLPSteps, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hOk
      rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨hp2, hc1⟩, hc2⟩, hne⟩, hm1⟩, hm2⟩, hrhs⟩, hcomb⟩, hRest⟩
      subst hp2
      have hd := checkModPComb_sound 2 mpSys yModP _ rhs hcomb xInt hMP
      have hdot : dotFinInt (vecOfListInt n (finList n (fun j => if j.val = c1 ∨ j.val = c2 then 1 else 0))) xInt =
          xInt ⟨c1, hc1⟩ + xInt ⟨c2, hc2⟩ := by
        unfold dotFinInt vecOfListInt
        have hSplit : ∀ j : Fin n,
            listGetInt (finList n (fun j => if j.val = c1 ∨ j.val = c2 then 1 else 0)) j.val * xInt j =
            (if j = ⟨c1, hc1⟩ then xInt ⟨c1, hc1⟩ else 0) +
            (if j = ⟨c2, hc2⟩ then xInt ⟨c2, hc2⟩ else 0) := by
          intro j
          rw [listGetInt_finList]
          by_cases h1 : j = ⟨c1, hc1⟩
          · subst h1
            have h12 : (⟨c1, hc1⟩ : Fin n) ≠ ⟨c2, hc2⟩ := fun heq => hne (congrArg Fin.val heq)
            simp [h12]
          · by_cases h2 : j = ⟨c2, hc2⟩
            · subst h2; simp [h1]
            · have hn1 : j.val ≠ c1 := fun h => h1 (Fin.ext h)
              have hn2 : j.val ≠ c2 := fun h => h2 (Fin.ext h)
              simp [h1, h2, hn1, hn2]
        rw [sumFinInt_congr hSplit, sumFinInt_add, sumFinInt_single, sumFinInt_single]
      rw [hdot] at hd
      have hPair := mod2Pair_eq (hBin ⟨c1, hc1⟩ hm1) (hBin ⟨c2, hc2⟩ hm2) hrhs hd
      rcases hrhs with hr0 | hr1
      · subst hr0
        have hEq0 : xInt ⟨c1, hc1⟩ - xInt ⟨c2, hc2⟩ = 0 := hPair.1 rfl
        have hRowLP : rowDotQ (K := K) [(c1, Q.one), (c2, Q.neg Q.one)] (fun j => ofInt (xInt j)) =
            ofQ Q.zero := by
          simp only [rowDotQ, hc1, hc2, ↓reduceDIte, ofQ_one, ofQ_neg, one_mul, neg_mul, add_zero, ofQ_zero]
          have : ofInt (K := K) (xInt ⟨c1, hc1⟩) ⊞ ⊝(ofInt (xInt ⟨c2, hc2⟩)) =
                 ofInt (xInt ⟨c1, hc1⟩ - xInt ⟨c2, hc2⟩) := (ofInt_sub _ _).symm
          rw [this, hEq0, ofInt_zero]
        have hLP' := isLPFeasible_append_row m n Arows b lb ub _ _ hLenA hLenB _ hLP hRowLP
        simpa using ih (m + 1) _ _ mpSys (by simp [hLenA]) (by simp [hLenB]) hRest hLP' hMP
      · subst hr1
        have hEq1 : xInt ⟨c1, hc1⟩ + xInt ⟨c2, hc2⟩ = 1 := hPair.2 rfl
        have hRowLP : rowDotQ (K := K) [(c1, Q.one), (c2, Q.one)] (fun j => ofInt (xInt j)) =
            ofQ Q.one := by
          simp only [rowDotQ, hc1, hc2, ↓reduceDIte, ofQ_one, one_mul, add_zero]
          rw [← ofInt_add, hEq1, ofInt_one]
        have hLP' := isLPFeasible_append_row m n Arows b lb ub _ _ hLenA hLenB _ hLP hRowLP
        simpa using ih (m + 1) _ _ mpSys (by simp [hLenA]) (by simp [hLenB]) hRest hLP' hMP

def checkHybridLPModP (m n : Nat) (p : Int) (binVars : List Nat)
    (Arows : SparseMatQ) (b : List Q) (lb ub : List (Option Q))
    (mpSys : ModPSystem) (cert : HybridLPModPCert) : Bool :=
  decide (Arows.length = m) && decide (b.length = m) &&
  checkHybridLPSteps m n p binVars Arows b lb ub mpSys cert.steps cert.term

/-- Theorem Hybrid-1: Pure-kernel soundness of `FacetEx-Hybrid-ModP-Cert-v1` (`LP_MODP`)
    over ANY ordered field `K` (`ℚ`, `ℝ`, ...). -/
theorem checkHybridLPModP_sound {K : Type u} [OrderedField K]
    (m n : Nat) (p : Int) (binVars : List Nat)
    (Arows : SparseMatQ) (b : List Q) (lb ub : List (Option Q))
    (mpSys : ModPSystem) (cert : HybridLPModPCert)
    (hOk : checkHybridLPModP m n p binVars Arows b lb ub mpSys cert = true) :
    ¬ ∃ xInt : Fin n → Int,
      IsLPFeasible (K := K) m n Arows b lb ub (fun j => ofInt (xInt j)) ∧
      IsBinaryInt binVars xInt ∧
      SatModP p mpSys xInt := by
  simp only [checkHybridLPModP, Bool.and_eq_true, decide_eq_true_eq] at hOk
  rintro ⟨xInt, hLP, hBin, hMP⟩
  exact checkHybridLPSteps_sound m n p binVars Arows b lb ub mpSys cert.steps cert.term
    hOk.1.1 hOk.1.2 hOk.2 xInt hLP hBin hMP

/-! ## Mode 2: `FacetEx-Hybrid-ModP-Cert-v1` (`SOS_MODP`) -/

def unitMon (n col exp : Nat) : Monomial :=
  finList n (fun j => if j.val = col then exp else 0)

def zeroMon (n : Nat) : Monomial :=
  finList n (fun _ => 0)

theorem evalMonAux_all_zero {K : Type u} [OrderedField K]
    (x : Nat → K) (idx k : Nat) (f : Fin k → Nat) (h0 : ∀ i, f i = 0) :
    evalMonAux x idx (finList k f) = o := by
  induction k generalizing idx with
  | zero => rfl
  | succ k ih =>
    unfold finList evalMonAux
    rw [h0 ⟨0, Nat.zero_lt_succ k⟩, powK_zero, one_mul]
    exact ih (idx + 1) (fun i => f i.succ) (fun i => h0 i.succ)

theorem evalMon_zeroMon {K : Type u} [OrderedField K] (x : Nat → K) (n : Nat) :
    evalMon x (zeroMon n) = o :=
  evalMonAux_all_zero x 0 n (fun _ => 0) (fun _ => rfl)

theorem evalMonAux_unitMon {K : Type u} [OrderedField K]
    (x : Nat → K) (idx k col exp : Nat) (hcol : idx ≤ col) (hlt : col < idx + k) :
    evalMonAux x idx (finList k (fun j => if idx + j.val = col then exp else 0)) = powK (x col) exp := by
  induction k generalizing idx with
  | zero => omega
  | succ k ih =>
    unfold finList evalMonAux
    by_cases heq : idx = col
    · subst heq
      simp only [Nat.add_zero, ↓reduceIte]
      have hRest : evalMonAux x (idx + 1)
          (finList k (fun i : Fin k => if idx + i.succ.val = idx then exp else 0)) = o :=
        evalMonAux_all_zero x (idx + 1) k _ (fun i => by simp)
      rw [hRest, mul_one]
    · have hne : idx + 0 ≠ col := by omega
      simp only [hne, ↓reduceIte, powK_zero, one_mul]
      have hShift : (fun i : Fin k => if idx + i.succ.val = col then exp else 0) =
                    (fun i : Fin k => if (idx + 1) + i.val = col then exp else 0) := by
        funext i
        have hs : idx + i.succ.val = (idx + 1) + i.val := by simp only [Fin.val_succ]; omega
        rw [hs]
      rw [hShift]
      exact ih (idx + 1) (by omega) (by omega)

theorem evalMon_unitMon {K : Type u} [OrderedField K]
    (x : Nat → K) (n col exp : Nat) (hcol : col < n) :
    evalMon x (unitMon n col exp) = powK (x col) exp := by
  unfold evalMon unitMon
  have hEq : (fun j : Fin n => if j.val = col then exp else 0) =
             (fun j : Fin n => if 0 + j.val = col then exp else 0) := by
    funext j; simp
  rw [hEq]
  exact evalMonAux_unitMon x 0 n col exp (Nat.zero_le col) (by omega)

def expandBoolMu (n : Nat) : List (Nat × Q) → PolyQ
  | [] => []
  | (j, mu) :: rest => (unitMon n j 2, mu) :: (unitMon n j 1, Q.neg mu) :: expandBoolMu n rest

def expandEqMults : List PolyQ → List PolyQ → PolyQ
  | [], [] => []
  | lam :: lams, h :: hs => mulPolyQ lam h ++ expandEqMults lams hs
  | _, _ => []

def expandIneqMults : List Q → List PolyQ → PolyQ
  | [], [] => []
  | tau :: taus, g :: gs => scalePolyQ tau g ++ expandIneqMults taus gs
  | _, _ => []

def linearTargetPoly (n : Nat) (sense : Int) (cInt : List Int) (gamma : Q) : PolyQ :=
  (zeroMon n, Q.mul (Q.ofInt (-sense)) gamma) ::
    finList n (fun j => (unitMon n j.val 1, Q.ofInt (sense * listGetInt cInt j.val)))

structure SOSBoundBlock where
  sense       : Int
  gamma       : Q
  sosTerms    : List SOSTerm
  boolMu      : List (Nat × Q)
  eqMults     : List PolyQ
  ineqMults   : List Q
  monomials   : List Monomial
  coeffChecks : List (Q × SumWitness × SumWitness)

def SOSBoundBlock.expandRHS (n : Nat) (polyEqs polyIneqs : List PolyQ) (blk : SOSBoundBlock) : PolyQ :=
  SOSCert.expandTerms blk.sosTerms ++
  expandBoolMu n blk.boolMu ++
  expandEqMults blk.eqMults polyEqs ++
  expandIneqMults blk.ineqMults polyIneqs

def checkBoolMu (n : Nat) (binVars : List Nat) : List (Nat × Q) → Bool
  | [] => true
  | (j, _) :: rest => decide (j < n) && memNat j binVars && checkBoolMu n binVars rest

def checkNonnegListQ : List Q → Bool
  | [] => true
  | t :: ts => Q.nonnegb t && checkNonnegListQ ts

def SOSBoundBlock.check (n : Nat) (binVars : List Nat) (polyEqs polyIneqs : List PolyQ)
    (cInt : List Int) (expectedSense : Int) (blk : SOSBoundBlock) : Bool :=
  let target := linearTargetPoly n expectedSense cInt blk.gamma
  let rhs := blk.expandRHS n polyEqs polyIneqs
  decide (blk.sense = expectedSense) &&
  SOSCert.checkWeightsPos blk.sosTerms &&
  checkBoolMu n binVars blk.boolMu &&
  decide (blk.eqMults.length = polyEqs.length) &&
  decide (blk.ineqMults.length = polyIneqs.length) &&
  checkNonnegListQ blk.ineqMults &&
  nodupMons blk.monomials &&
  allMonsIn target blk.monomials &&
  allMonsIn rhs blk.monomials &&
  SOSCert.checkCoeffPairs target rhs blk.monomials blk.coeffChecks

def xIntToNatFun {K : Type u} [OrderedField K] {n : Nat} (xInt : Fin n → Int) : Nat → K :=
  fun j => if hj : j < n then ofInt (xInt ⟨j, hj⟩) else z

theorem evalPoly_expandTerms_nonneg {K : Type u} [OrderedField K]
    (x : Nat → K) (terms : List SOSTerm) (hPos : SOSCert.checkWeightsPos terms = true) :
    z ≼ evalPoly x (SOSCert.expandTerms terms) := by
  induction terms with
  | nil => exact le_refl z
  | cons t ts ih =>
    simp only [SOSCert.checkWeightsPos, Bool.and_eq_true] at hPos
    simp only [SOSCert.expandTerms, evalPoly_append, evalPoly_scalePolyQ, evalPoly_mulPolyQ]
    exact add_nonneg (mul_nonneg (ofQ_nonneg_of_nonnegb hPos.1) (sq_nonneg _)) (ih hPos.2)

theorem evalPoly_expandBoolMu_zero {K : Type u} [OrderedField K]
    {n : Nat} (binVars : List Nat) (xInt : Fin n → Int) (hBin : IsBinaryInt binVars xInt)
    (bm : List (Nat × Q)) (hBM : checkBoolMu n binVars bm = true) :
    evalPoly (xIntToNatFun (K := K) xInt) (expandBoolMu n bm) = z := by
  induction bm with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨j, mu⟩
    simp only [checkBoolMu, Bool.and_eq_true, decide_eq_true_eq] at hBM
    rcases hBM with ⟨⟨hj, hmem⟩, hrest⟩
    simp only [expandBoolMu, evalPoly, evalMon_unitMon _ n j 2 hj, evalMon_unitMon _ n j 1 hj, ih hrest, add_zero]
    have hx : xInt ⟨j, hj⟩ = 0 ∨ xInt ⟨j, hj⟩ = 1 := hBin ⟨j, hj⟩ hmem
    have hVal : xIntToNatFun (K := K) xInt j = ofInt (xInt ⟨j, hj⟩) := by
      unfold xIntToNatFun; simp [hj]
    rw [hVal]
    rcases hx with h0 | h1
    · rw [h0, ofInt_zero]
      simp [powK, zero_mul, mul_zero, add_zero]
    · rw [h1, ofInt_one]
      simp only [powK, mul_one, ofQ_neg, add_neg]

theorem evalPoly_expandEqMults_zero {K : Type u} [OrderedField K]
    (x : Nat → K) (lams hs : List PolyQ)
    (hLen : lams.length = hs.length) (hZero : ∀ h ∈ hs, evalPoly x h = z) :
    evalPoly x (expandEqMults lams hs) = z := by
  induction lams generalizing hs with
  | nil =>
    cases hs with
    | nil => rfl
    | cons _ _ => simp at hLen
  | cons l ls ih =>
    cases hs with
    | nil => simp at hLen
    | cons h hs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
      simp only [expandEqMults, evalPoly_append, evalPoly_mulPolyQ]
      rw [hZero h (List.Mem.head hs'), mul_zero, zero_add]
      exact ih hs' hLen (fun h' hh' => hZero h' (List.Mem.tail h hh'))

theorem evalPoly_expandIneqMults_nonneg {K : Type u} [OrderedField K]
    (x : Nat → K) (taus : List Q) (gs : List PolyQ)
    (hLen : taus.length = gs.length)
    (hTau : checkNonnegListQ taus = true)
    (hGe : ∀ g ∈ gs, z ≼ evalPoly x g) :
    z ≼ evalPoly x (expandIneqMults taus gs) := by
  induction taus generalizing gs with
  | nil =>
    cases gs with
    | nil => exact le_refl z
    | cons _ _ => simp at hLen
  | cons t ts ih =>
    cases gs with
    | nil => simp at hLen
    | cons g gs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
      simp only [checkNonnegListQ, Bool.and_eq_true] at hTau
      simp only [expandIneqMults, evalPoly_append, evalPoly_scalePolyQ]
      exact add_nonneg (mul_nonneg (ofQ_nonneg_of_nonnegb hTau.1) (hGe g (List.Mem.head gs')))
        (ih gs' hLen hTau.2 (fun g' hg' => hGe g' (List.Mem.tail g hg')))

theorem evalGrouped_eq_of_checkCoeffPairs {K : Type u} [OrderedField K]
    (x : Nat → K) (p q : PolyQ) (mons : List Monomial) (ws : List (Q × SumWitness × SumWitness))
    (h : SOSCert.checkCoeffPairs p q mons ws = true) :
    evalGrouped x p mons = evalGrouped x q mons := by
  induction mons generalizing ws with
  | nil => rfl
  | cons m ms ih =>
    cases ws with
    | nil => simp [SOSCert.checkCoeffPairs] at h
    | cons w ws' =>
      rcases w with ⟨c, wp, wq⟩
      simp only [SOSCert.checkCoeffPairs, Bool.and_eq_true] at h
      simp only [evalGrouped]
      rw [checkSumWith_sound _ c wp h.1.1, checkSumWith_sound _ c wq h.1.2, ih ws' h.2]

theorem evalPoly_linearTargetPoly {K : Type u} [OrderedField K]
    {n : Nat} (sense : Int) (cInt : List Int) (gamma : Q) (xInt : Fin n → Int) :
    evalPoly (xIntToNatFun (K := K) xInt) (linearTargetPoly n sense cInt gamma) =
      ofInt sense ⊠ (ofInt (dotFinInt (vecOfListInt n cInt) xInt) ⊟ ofQ gamma) := by
  unfold linearTargetPoly evalPoly
  rw [evalMon_zeroMon, mul_one, ofQ_mul, ofQ_ofInt, ofInt_neg, neg_mul]
  have hTail : evalPoly (xIntToNatFun (K := K) xInt)
      (finList n (fun j => (unitMon n j.val 1, Q.ofInt (sense * listGetInt cInt j.val)))) =
      ofInt sense ⊠ ofInt (dotFinInt (vecOfListInt n cInt) xInt) := by
    have hAux : ∀ (k : Nat) (f : Fin k → Monomial × Q),
        evalPoly (xIntToNatFun (K := K) xInt) (finList k f) =
        sumFin (fun i : Fin k => ofQ (f i).2 ⊠ evalMon (xIntToNatFun xInt) (f i).1) := by
      intro k f
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold finList evalPoly
        rw [ih (fun i => f i.succ), sumFin_succ_front]
    rw [hAux, ofInt_dotFinInt]
    unfold dotFin vecOfListInt
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro j
    rw [evalMon_unitMon _ n j.val 1 j.isLt, ofQ_ofInt, ofInt_mul]
    simp only [powK, mul_one, xIntToNatFun, j.isLt, ↓reduceDIte, mul_assoc]
  rw [hTail, mul_sub, add_comm]
  rfl

theorem SOSBoundBlock.check_sound {K : Type u} [OrderedField K]
    (n : Nat) (binVars : List Nat) (polyEqs polyIneqs : List PolyQ)
    (cInt : List Int) (expectedSense : Int) (blk : SOSBoundBlock)
    (hOk : blk.check n binVars polyEqs polyIneqs cInt expectedSense = true)
    (xInt : Fin n → Int)
    (hBin : IsBinaryInt binVars xInt)
    (hEqs : ∀ h ∈ polyEqs, evalPoly (xIntToNatFun (K := K) xInt) h = z)
    (hIneqs : ∀ g ∈ polyIneqs, z ≼ evalPoly (xIntToNatFun (K := K) xInt) g) :
    z ≼ ofInt (K := K) expectedSense ⊠ (ofInt (dotFinInt (vecOfListInt n cInt) xInt) ⊟ ofQ blk.gamma) := by
  simp only [SOSBoundBlock.check, Bool.and_eq_true, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_hs, hW⟩, hBM⟩, hEL⟩, hIL⟩, hTau⟩, hND⟩, hMT⟩, hMR⟩, hCP⟩
  let x := xIntToNatFun (K := K) xInt
  have hEqEval : evalPoly x (linearTargetPoly n expectedSense cInt blk.gamma) =
      evalPoly x (blk.expandRHS n polyEqs polyIneqs) := by
    rw [evalPoly_eq_evalGrouped x blk.monomials _ hND hMT,
        evalPoly_eq_evalGrouped x blk.monomials _ hND hMR]
    exact evalGrouped_eq_of_checkCoeffPairs x _ _ blk.monomials blk.coeffChecks hCP
  rw [← evalPoly_linearTargetPoly expectedSense cInt blk.gamma xInt, hEqEval]
  unfold SOSBoundBlock.expandRHS
  rw [evalPoly_append, evalPoly_append, evalPoly_append]
  rw [evalPoly_expandBoolMu_zero binVars xInt hBin blk.boolMu hBM, add_zero]
  rw [evalPoly_expandEqMults_zero x blk.eqMults polyEqs hEL hEqs, add_zero]
  exact add_nonneg (evalPoly_expandTerms_nonneg x blk.sosTerms hW)
    (evalPoly_expandIneqMults_nonneg x blk.ineqMults polyIneqs hIL hTau hIneqs)

structure HybridSOSStep where
  cInt     : List Int
  gammaInt : Int
  loBlock  : SOSBoundBlock
  hiBlock  : SOSBoundBlock

structure HybridSOSModPCert where
  steps   : List HybridSOSStep
  yRefute : List Int

def checkHybridSOSSteps (n : Nat) (p : Int) (binVars : List Nat)
    (polyEqs polyIneqs : List PolyQ) (mpSys : ModPSystem)
    (steps : List HybridSOSStep) (yRefute : List Int) : Bool :=
  match steps with
  | [] => checkModPComb n p mpSys yRefute [] 1
  | st :: rest =>
    st.loBlock.check n binVars polyEqs polyIneqs st.cInt 1 &&
    st.hiBlock.check n binVars polyEqs polyIneqs st.cInt (-1) &&
    Q.ltb (Q.ofInt (st.gammaInt - 1)) st.loBlock.gamma &&
    Q.ltb st.hiBlock.gamma (Q.ofInt (st.gammaInt + 1)) &&
    checkHybridSOSSteps n p binVars polyEqs polyIneqs
      (mpSys ++ [(denseIntToModPRow n st.cInt, st.gammaInt)]) rest yRefute

def checkHybridSOSModP (n : Nat) (p : Int) (binVars : List Nat)
    (polyEqs polyIneqs : List PolyQ) (mpSys : ModPSystem) (cert : HybridSOSModPCert) : Bool :=
  checkHybridSOSSteps n p binVars polyEqs polyIneqs mpSys cert.steps cert.yRefute

/-- Theorem Hybrid-2: Pure-kernel soundness of `FacetEx-Hybrid-ModP-Cert-v1` (`SOS_MODP`)
    over ANY ordered field `K` (`ℚ`, `ℝ`, ...). -/
theorem checkHybridSOSModP_sound {K : Type u} [OrderedField K]
    (n : Nat) (p : Int) (binVars : List Nat)
    (polyEqs polyIneqs : List PolyQ) (mpSys : ModPSystem) (cert : HybridSOSModPCert)
    (hOk : checkHybridSOSModP n p binVars polyEqs polyIneqs mpSys cert = true) :
    ¬ ∃ xInt : Fin n → Int,
      IsBinaryInt binVars xInt ∧
      (∀ h ∈ polyEqs, evalPoly (xIntToNatFun (K := K) xInt) h = z) ∧
      (∀ g ∈ polyIneqs, z ≼ evalPoly (xIntToNatFun (K := K) xInt) g) ∧
      SatModP p mpSys xInt := by
  rintro ⟨xInt, hBin, hEqs, hIneqs, hMP⟩
  unfold checkHybridSOSModP at hOk
  revert hMP hOk
  generalize cert.steps = steps
  induction steps generalizing mpSys with
  | nil =>
    intro hOk hMP
    have hp : 1 < p := by
      unfold checkHybridSOSSteps checkModPComb at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
      exact hOk.1.1
    have hd := checkModPComb_sound p mpSys cert.yRefute [] 1 hOk xInt hMP
    have h0 : dotFinInt (vecOfListInt n []) xInt = 0 := by
      unfold dotFinInt vecOfListInt
      have hfun : (fun j : Fin n => listGetInt [] j.val * xInt j) = fun _ => 0 := by
        funext j; simp [listGetInt]
      rw [hfun]
      exact sumFinInt_const_zero n
    rw [h0] at hd
    exact modPRefute_false hp hd
  | cons st rest ih =>
    intro hOk hMP
    simp only [checkHybridSOSSteps, Bool.and_eq_true] at hOk
    rcases hOk with ⟨⟨⟨⟨hLo, hHi⟩, hLtLo⟩, hLtHi⟩, hRest⟩
    have hGeLo := st.loBlock.check_sound (K := K) n binVars polyEqs polyIneqs st.cInt 1 hLo xInt hBin hEqs hIneqs
    rw [ofInt_one, one_mul] at hGeLo
    have hLoLe : ofQ (K := K) st.loBlock.gamma ≼ ofInt (dotFinInt (vecOfListInt n st.cInt) xInt) :=
      le_of_sub_nonneg hGeLo
    have hGeHi := st.hiBlock.check_sound (K := K) n binVars polyEqs polyIneqs st.cInt (-1) hHi xInt hBin hEqs hIneqs
    rw [ofInt_neg, ofInt_one, neg_mul, one_mul] at hGeHi
    have hHiLe : ofInt (K := K) (dotFinInt (vecOfListInt n st.cInt) xInt) ≼ ofQ st.hiBlock.gamma := by
      apply le_of_sub_nonneg
      have hSub : ofQ (K := K) st.hiBlock.gamma ⊟ ofInt (dotFinInt (vecOfListInt n st.cInt) xInt) =
          ⊝(ofInt (dotFinInt (vecOfListInt n st.cInt) xInt) ⊟ ofQ st.hiBlock.gamma) := by
        unfold sub; rw [neg_add_rev, neg_neg, add_comm]
      rw [hSub]; exact hGeHi
    have h1 : st.gammaInt - 1 < dotFinInt (vecOfListInt n st.cInt) xInt := by
      apply ofInt_lt_iff (K := K).mp
      rw [← ofQ_ofInt (K := K) (st.gammaInt - 1)]
      exact lt_of_lt_of_le (ofQ_lt_of_ltb hLtLo) hLoLe
    have h2 : dotFinInt (vecOfListInt n st.cInt) xInt < st.gammaInt + 1 := by
      apply ofInt_lt_iff (K := K).mp
      rw [← ofQ_ofInt (K := K) (st.gammaInt + 1)]
      exact lt_of_le_of_lt hHiLe (ofQ_lt_of_ltb hLtHi)
    have hZ : dotFinInt (vecOfListInt n st.cInt) xInt = st.gammaInt := by omega
    have hMP' : SatModP p (mpSys ++ [(denseIntToModPRow n st.cInt, st.gammaInt)]) xInt := by
      apply satModP_append_one hMP
      rw [modPRowDot_denseIntToModPRow, hZ, Int.sub_self]
      exact Int.dvd_zero p
    exact ih _ hRest hMP'

end FacetEx
