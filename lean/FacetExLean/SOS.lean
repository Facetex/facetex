/-
FacetExLean/SOS.lean
====================
Zero-trust pure-kernel Sum-of-Squares (SOS) global polynomial lower bound
soundness (`FacetEx-SOS-Cert-v1`), valid simultaneously over ANY ordered
field `K` (`ℚ`, `ℝ`, etc.) with ZERO square roots and ZERO GCDs.
-/
import FacetExLean.Algebra

namespace FacetEx
open OF

/-- Sparse rational multivariate polynomial: list of `(exponentVector, coeff)` pairs. -/
abbrev Monomial := List Nat
abbrev PolyQ := List (Monomial × Q)

section PolyTheory

variable {K : Type u} [OrderedField K]

def powK (a : K) : Nat → K
  | 0 => o
  | n + 1 => a ⊠ powK a n

theorem powK_zero (a : K) : powK a 0 = o := rfl

theorem powK_add (a : K) (m n : Nat) : powK a (m + n) = powK a m ⊠ powK a n := by
  induction m with
  | zero => simp [powK, one_mul]
  | succ m ih =>
    rw [Nat.succ_add, powK, powK, ih, mul_assoc]

def evalMonAux (x : Nat → K) (idx : Nat) : Monomial → K
  | [] => o
  | e :: es => powK (x idx) e ⊠ evalMonAux x (idx + 1) es

def evalMon (x : Nat → K) (m : Monomial) : K := evalMonAux x 0 m

def mulMon : Monomial → Monomial → Monomial
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys => (a + b) :: mulMon xs ys

theorem evalMonAux_mulMon (x : Nat → K) (idx : Nat) (m1 m2 : Monomial) :
    evalMonAux x idx (mulMon m1 m2) = evalMonAux x idx m1 ⊠ evalMonAux x idx m2 := by
  induction m1 generalizing idx m2 with
  | nil =>
    cases m2 with
    | nil => simp [mulMon, evalMonAux, one_mul]
    | cons b ys => simp [mulMon, evalMonAux, one_mul]
  | cons a xs ih =>
    cases m2 with
    | nil => simp [mulMon, evalMonAux, mul_one]
    | cons b ys =>
      simp only [mulMon, evalMonAux, powK_add, ih (idx + 1) ys]
      calc (powK (x idx) a ⊠ powK (x idx) b) ⊠ (evalMonAux x (idx + 1) xs ⊠ evalMonAux x (idx + 1) ys)
          = powK (x idx) a ⊠ (powK (x idx) b ⊠ (evalMonAux x (idx + 1) xs ⊠ evalMonAux x (idx + 1) ys)) :=
              mul_assoc _ _ _
        _ = powK (x idx) a ⊠ (evalMonAux x (idx + 1) xs ⊠ (powK (x idx) b ⊠ evalMonAux x (idx + 1) ys)) := by
              rw [← mul_assoc (powK (x idx) b), mul_comm (powK (x idx) b) (evalMonAux x (idx + 1) xs), mul_assoc]
        _ = (powK (x idx) a ⊠ evalMonAux x (idx + 1) xs) ⊠ (powK (x idx) b ⊠ evalMonAux x (idx + 1) ys) :=
              (mul_assoc _ _ _).symm

theorem evalMon_mulMon (x : Nat → K) (m1 m2 : Monomial) :
    evalMon x (mulMon m1 m2) = evalMon x m1 ⊠ evalMon x m2 :=
  evalMonAux_mulMon x 0 m1 m2

def isZeroMon : Monomial → Bool
  | [] => true
  | e :: es => decide (e = 0) && isZeroMon es

theorem evalMonAux_of_isZeroMon (x : Nat → K) (idx : Nat) (m : Monomial)
    (h : isZeroMon m = true) : evalMonAux x idx m = o := by
  induction m generalizing idx with
  | nil => rfl
  | cons e es ih =>
    simp [isZeroMon, Bool.and_eq_true] at h
    simp [evalMonAux, h.1, powK, one_mul, ih (idx + 1) h.2]

theorem evalMon_of_isZeroMon (x : Nat → K) (m : Monomial) (h : isZeroMon m = true) :
    evalMon x m = o :=
  evalMonAux_of_isZeroMon x 0 m h

def evalPoly (x : Nat → K) : PolyQ → K
  | [] => z
  | (m, c) :: ts => (ofQ c ⊠ evalMon x m) ⊞ evalPoly x ts

theorem evalPoly_append (x : Nat → K) (p q : PolyQ) :
    evalPoly x (p ++ q) = evalPoly x p ⊞ evalPoly x q := by
  induction p with
  | nil => simp [evalPoly, zero_add]
  | cons t ts ih =>
    cases t with
    | mk m c => simp [evalPoly, ih, add_assoc]

def scalePolyQ (s : Q) : PolyQ → PolyQ
  | [] => []
  | (m, c) :: ts => (m, Q.mul s c) :: scalePolyQ s ts

theorem evalPoly_scalePolyQ (x : Nat → K) (s : Q) (p : PolyQ) :
    evalPoly x (scalePolyQ s p) = ofQ s ⊠ evalPoly x p := by
  induction p with
  | nil => simp [scalePolyQ, evalPoly, mul_zero]
  | cons t ts ih =>
    cases t with
    | mk m c =>
      simp only [scalePolyQ, evalPoly, ih, ofQ_mul, left_distrib, mul_assoc]

def mulTermPolyQ (m1 : Monomial) (c1 : Q) : PolyQ → PolyQ
  | [] => []
  | (m2, c2) :: ts => (mulMon m1 m2, Q.mul c1 c2) :: mulTermPolyQ m1 c1 ts

theorem evalPoly_mulTermPolyQ (x : Nat → K) (m1 : Monomial) (c1 : Q) (p : PolyQ) :
    evalPoly x (mulTermPolyQ m1 c1 p) = (ofQ c1 ⊠ evalMon x m1) ⊠ evalPoly x p := by
  induction p with
  | nil => simp [mulTermPolyQ, evalPoly, mul_zero]
  | cons t ts ih =>
    cases t with
    | mk m2 c2 =>
      simp only [mulTermPolyQ, evalPoly, ih, ofQ_mul, evalMon_mulMon, left_distrib]
      congr 1
      calc (ofQ c1 ⊠ ofQ c2) ⊠ (evalMon x m1 ⊠ evalMon x m2)
          = ofQ c1 ⊠ (ofQ c2 ⊠ (evalMon x m1 ⊠ evalMon x m2)) := mul_assoc _ _ _
        _ = ofQ c1 ⊠ (evalMon x m1 ⊠ (ofQ c2 ⊠ evalMon x m2)) := by
              rw [← mul_assoc (ofQ c2), mul_comm (ofQ c2) (evalMon x m1), mul_assoc]
        _ = (ofQ c1 ⊠ evalMon x m1) ⊠ (ofQ c2 ⊠ evalMon x m2) := (mul_assoc _ _ _).symm

def mulPolyQ : PolyQ → PolyQ → PolyQ
  | [], _ => []
  | (m1, c1) :: ts, q => mulTermPolyQ m1 c1 q ++ mulPolyQ ts q

theorem evalPoly_mulPolyQ (x : Nat → K) (p q : PolyQ) :
    evalPoly x (mulPolyQ p q) = evalPoly x p ⊠ evalPoly x q := by
  induction p with
  | nil => simp [mulPolyQ, evalPoly, zero_mul]
  | cons t ts ih =>
    cases t with
    | mk m1 c1 =>
      simp only [mulPolyQ, evalPoly, evalPoly_append, evalPoly_mulTermPolyQ, ih, right_distrib]

/-- Collect all rational coefficients of monomial `m` in `p`. -/
def coeffsOfMon (m : Monomial) : PolyQ → List Q
  | [] => []
  | (m', c) :: ts => if m' == m then c :: coeffsOfMon m ts else coeffsOfMon m ts

/-- Filter out all terms whose monomial equals `m`. -/
def filterOutMon (m : Monomial) : PolyQ → PolyQ
  | [] => []
  | (m', c) :: ts => if m' == m then filterOutMon m ts else (m', c) :: filterOutMon m ts

theorem evalPoly_split_mon (x : Nat → K) (m : Monomial) (p : PolyQ) :
    evalPoly x p = (sumListQ (coeffsOfMon m p) ⊠ evalMon x m) ⊞ evalPoly x (filterOutMon m p) := by
  induction p with
  | nil => simp [evalPoly, coeffsOfMon, filterOutMon, sumListQ, zero_mul, zero_add]
  | cons t ts ih =>
    cases t with
    | mk m' c =>
      by_cases heq : m' = m
      · subst heq
        simp only [coeffsOfMon, filterOutMon, beq_self_eq_true, ↓reduceIte, evalPoly, sumListQ, ih]
        rw [right_distrib, add_assoc]
      · have hbeq : (m' == m) = false := beq_false_of_ne heq
        simp only [coeffsOfMon, filterOutMon, hbeq, Bool.false_eq_true, ↓reduceIte, evalPoly, ih]
        rw [add_comm (ofQ c ⊠ evalMon x m'), add_assoc, add_comm (evalPoly x (filterOutMon m ts)),
            ← add_assoc]

theorem coeffsOfMon_filterOut (m1 m2 : Monomial) (hne : m1 ≠ m2) (p : PolyQ) :
    coeffsOfMon m2 (filterOutMon m1 p) = coeffsOfMon m2 p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | mk m' c =>
      by_cases h1 : m' = m1
      · subst h1
        have h2 : (m' == m2) = false := beq_false_of_ne hne
        simp [filterOutMon, coeffsOfMon, h2, ih]
      · have h1b : (m' == m1) = false := beq_false_of_ne h1
        simp [filterOutMon, coeffsOfMon, h1b, ih]

/-- Evaluate the grouped sum `∑_{m ∈ mons} (sum(coeffsOfMon m p)) * evalMon x m`. -/
def evalGrouped (x : Nat → K) (p : PolyQ) : List Monomial → K
  | [] => z
  | m :: ms => (sumListQ (coeffsOfMon m p) ⊠ evalMon x m) ⊞ evalGrouped x p ms

def memMon (m : Monomial) : List Monomial → Bool
  | [] => false
  | m' :: ms => (m == m') || memMon m ms

def nodupMons : List Monomial → Bool
  | [] => true
  | m :: ms => (!memMon m ms) && nodupMons ms

def allMonsIn (p : PolyQ) (mons : List Monomial) : Bool :=
  match p with
  | [] => true
  | (m, _) :: ts => memMon m mons && allMonsIn ts mons

theorem memMon_filter_false {m m' : Monomial} {ms : List Monomial}
    (hmem : memMon m' (m :: ms) = true) (hne : m' ≠ m) : memMon m' ms = true := by
  simp [memMon, Bool.or_eq_true] at hmem
  cases hmem with
  | inl h => exact False.elim (hne h)
  | inr h => exact h

theorem allMonsIn_filterOut {p : PolyQ} {m : Monomial} {ms : List Monomial}
    (h : allMonsIn p (m :: ms) = true) :
    allMonsIn (filterOutMon m p) ms = true := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | mk m' c =>
      simp [allMonsIn, Bool.and_eq_true] at h
      by_cases heq : m' = m
      · subst heq
        simp [filterOutMon, ih h.2]
      · have hbeq : (m' == m) = false := beq_false_of_ne heq
        simp [filterOutMon, hbeq, allMonsIn, memMon_filter_false h.1 heq, ih h.2]

theorem evalPoly_eq_zero_of_allMonsIn_nil (x : Nat → K) {p : PolyQ}
    (h : allMonsIn p [] = true) : evalPoly x p = z := by
  cases p with
  | nil => rfl
  | cons t ts =>
    cases t with
    | mk m c => simp [allMonsIn, memMon] at h

theorem evalGrouped_filterOut (x : Nat → K) (m : Monomial) (ms : List Monomial) (p : PolyQ)
    (hnot : memMon m ms = false) :
    evalGrouped x (filterOutMon m p) ms = evalGrouped x p ms := by
  induction ms with
  | nil => rfl
  | cons m' ms' ih =>
    simp [memMon, Bool.or_eq_false_iff] at hnot
    have hne : m ≠ m' := hnot.1
    simp only [evalGrouped, coeffsOfMon_filterOut m m' hne p, ih hnot.2]

theorem evalPoly_eq_evalGrouped (x : Nat → K) (mons : List Monomial) (p : PolyQ)
    (hnodup : nodupMons mons = true) (hcover : allMonsIn p mons = true) :
    evalPoly x p = evalGrouped x p mons := by
  induction mons generalizing p with
  | nil => exact evalPoly_eq_zero_of_allMonsIn_nil x hcover
  | cons m ms ih =>
    simp [nodupMons, Bool.and_eq_true] at hnodup
    rw [evalPoly_split_mon x m p]
    have hfilt := ih (filterOutMon m p) hnodup.2 (allMonsIn_filterOut hcover)
    rw [hfilt, evalGrouped_filterOut x m ms p hnodup.1]
    rfl

end PolyTheory

/-! ## `FacetEx-SOS-Cert-v1` Structure & Pure-Kernel Soundness -/

structure SOSTerm where
  weight : Q
  poly   : PolyQ
  deriving Repr, DecidableEq

/-- Exact SOS certificate for `p(x) ≥ lowerBound` via
    `p(x) ≡ lowerBound + ∑_k weight_k * (poly_k(x))^2`.
    `monomials` lists all distinct monomials in `p` and the expanded SOS;
    `coeffChecks` supplies optional reduced partial-sum witnesses per monomial. -/
structure SOSCert where
  zeroMon     : Monomial
  lowerBound  : Q
  terms       : List SOSTerm
  monomials   : List Monomial
  coeffChecks : List (Q × SumWitness × SumWitness)
  deriving Repr, DecidableEq

namespace SOSCert

def expandTerms : List SOSTerm → PolyQ
  | [] => []
  | t :: ts => scalePolyQ t.weight (mulPolyQ t.poly t.poly) ++ expandTerms ts

def expandFull (cert : SOSCert) : PolyQ :=
  (cert.zeroMon, cert.lowerBound) :: expandTerms cert.terms

def checkWeightsPos : List SOSTerm → Bool
  | [] => true
  | t :: ts => Q.nonnegb t.weight && checkWeightsPos ts

def checkCoeffPairs (target expanded : PolyQ) :
    List Monomial → List (Q × SumWitness × SumWitness) → Bool
  | [], [] => true
  | m :: ms, (cCommon, wTgt, wExp) :: ws =>
    checkSumWith (coeffsOfMon m target) cCommon wTgt &&
    checkSumWith (coeffsOfMon m expanded) cCommon wExp &&
    checkCoeffPairs target expanded ms ws
  | _, _ => false

def checkSOS (target : PolyQ) (cert : SOSCert) : Bool :=
  let expanded := expandFull cert
  isZeroMon cert.zeroMon &&
  checkWeightsPos cert.terms &&
  nodupMons cert.monomials &&
  allMonsIn target cert.monomials &&
  allMonsIn expanded cert.monomials &&
  checkCoeffPairs target expanded cert.monomials cert.coeffChecks

theorem evalPoly_expandTerms_nonneg {K : Type u} [OrderedField K]
    (x : Nat → K) (ts : List SOSTerm) (hpos : checkWeightsPos ts = true) :
    z ≼ evalPoly x (expandTerms ts) := by
  induction ts with
  | nil => exact le_refl z
  | cons t ts' ih =>
    simp [checkWeightsPos, Bool.and_eq_true] at hpos
    simp only [expandTerms, evalPoly_append, evalPoly_scalePolyQ, evalPoly_mulPolyQ]
    exact add_nonneg (mul_nonneg (ofQ_nonneg_of_nonnegb hpos.1) (sq_nonneg _)) (ih hpos.2)

theorem checkCoeffPairs_sound {K : Type u} [OrderedField K]
    (x : Nat → K) (target expanded : PolyQ)
    (mons : List Monomial) (checks : List (Q × SumWitness × SumWitness))
    (h : checkCoeffPairs target expanded mons checks = true) :
    evalGrouped x target mons = evalGrouped x expanded mons := by
  induction mons generalizing checks with
  | nil =>
    cases checks with
    | nil => rfl
    | cons _ _ => simp [checkCoeffPairs] at h
  | cons m ms ih =>
    cases checks with
    | nil => simp [checkCoeffPairs] at h
    | cons w ws =>
      rcases w with ⟨cCommon, wTgt, wExp⟩
      simp [checkCoeffPairs, Bool.and_eq_true] at h
      have hTgt : sumListQ (K := K) (coeffsOfMon m target) = ofQ cCommon :=
        checkSumWith_sound _ _ _ h.1.1
      have hExp : sumListQ (K := K) (coeffsOfMon m expanded) = ofQ cCommon :=
        checkSumWith_sound _ _ _ h.1.2
      simp only [evalGrouped, hTgt, hExp, ih ws h.2]

/-- Master Soundness Theorem for `FacetEx-SOS-Cert-v1`:
    If `checkSOS target cert = true`, then for EVERY ordered field `K` (`ℚ`, `ℝ`, ...)
    and EVERY evaluation point `x : Nat → K`, `lowerBound ≤ target(x)`. -/
theorem checkSOS_sound {K : Type u} [OrderedField K]
    (target : PolyQ) (cert : SOSCert)
    (h : checkSOS target cert = true) (x : Nat → K) :
    ofQ cert.lowerBound ≼ evalPoly x target := by
  unfold checkSOS at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hZero, hPos⟩, hNodup⟩, hCovTgt⟩, hCovExp⟩, hPairs⟩
  have hEq : evalPoly x target = evalPoly x (expandFull cert) := by
    rw [evalPoly_eq_evalGrouped x cert.monomials target hNodup hCovTgt,
        evalPoly_eq_evalGrouped x cert.monomials (expandFull cert) hNodup hCovExp]
    exact checkCoeffPairs_sound x target (expandFull cert) cert.monomials cert.coeffChecks hPairs
  rw [hEq]
  unfold expandFull evalPoly
  rw [evalMon_of_isZeroMon x cert.zeroMon hZero, mul_one]
  have hRem : z ≼ evalPoly x (expandTerms cert.terms) :=
    evalPoly_expandTerms_nonneg x cert.terms hPos
  have hAdd := add_le_add_left (ofQ (K := K) cert.lowerBound) hRem
  rw [add_zero] at hAdd
  exact hAdd

end SOSCert
end FacetEx
