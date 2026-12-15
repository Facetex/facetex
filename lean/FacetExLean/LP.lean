/-
FacetExLean/LP.lean
===================
Pure-kernel soundness theorems for Exact Rational Bounded Linear Programming
(`FacetEx-Cert-v1`), valid over ANY ordered field `[OrderedField K]` (`ℚ`, `ℝ`, ...):
  - `LPOptCert.checkOptimal_sound`     : Exact primal+dual optimality (zero gap)
  - `LPInfeasCert.checkInfeasible_sound` : Exact Farkas ray or contradictory bounds
  - `LPUnbCert.checkUnbounded_sound`   : Exact feasible base + recession ray (inf = -∞)

Also provides reusable `O(nnz)` sparse row-matrix (`SparseMatQ`) reflection lemmas
and `transposeSparse` used by `QP.lean` and `SOCP.lean`.
Zero Mathlib, zero `sorry`, zero `native_decide`.
-/
import FacetExLean.Algebra
import FacetExLean.LDL

namespace FacetEx
open OF

/-! ## Vector Inner Product & Sparse Row-Matrix Infrastructure -/

abbrev SparseRowQ := List (Nat × Q)
abbrev SparseMatQ := List SparseRowQ

def optGetQ : List (Option Q) → Nat → Option Q
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, i + 1 => optGetQ xs i

def rowGet (Arows : SparseMatQ) (i : Nat) : SparseRowQ :=
  match Arows, i with
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, i' + 1 => rowGet rs i'

section VectorAndSparse

variable {K : Type u} [OrderedField K]

/-- Vector inner product `<u, v> = ∑_i u_i v_i`. -/
def dotFin {n : Nat} (u v : Fin n → K) : K :=
  sumFin (fun i => u i ⊠ v i)

theorem dotFin_comm {n : Nat} (u v : Fin n → K) : dotFin u v = dotFin v u :=
  sumFin_congr (fun i => mul_comm (u i) (v i))

theorem dotFin_add_left {n : Nat} (u v w : Fin n → K) :
    dotFin (fun i => u i ⊞ v i) w = dotFin u w ⊞ dotFin v w := by
  unfold dotFin
  rw [sumFin_congr (fun i => right_distrib (u i) (v i) (w i)), sumFin_add]

theorem dotFin_add_right {n : Nat} (u v w : Fin n → K) :
    dotFin u (fun i => v i ⊞ w i) = dotFin u v ⊞ dotFin u w := by
  unfold dotFin
  rw [sumFin_congr (fun i => left_distrib (u i) (v i) (w i)), sumFin_add]

theorem dotFin_sub_right {n : Nat} (u v w : Fin n → K) :
    dotFin u (fun i => v i ⊟ w i) = dotFin u v ⊟ dotFin u w := by
  unfold dotFin
  rw [sumFin_congr (fun i => mul_sub (u i) (v i) (w i)), sumFin_sub]

theorem dotFin_smul_right {n : Nat} (t : K) (u v : Fin n → K) :
    dotFin u (fun i => t ⊠ v i) = t ⊠ dotFin u v := by
  unfold dotFin
  rw [sumFin_congr (fun i => by rw [← mul_assoc, mul_comm (u i) t, mul_assoc]), sumFin_mul_left]

theorem dotFin_neg_left {n : Nat} (u v : Fin n → K) :
    dotFin (fun i => ⊝(u i)) v = ⊝(dotFin u v) := by
  unfold dotFin
  rw [sumFin_congr (fun i => neg_mul (u i) (v i)), sumFin_neg]

theorem dotFin_congr_left {n : Nat} {u u' v : Fin n → K} (h : ∀ i, u i = u' i) :
    dotFin u v = dotFin u' v :=
  sumFin_congr (fun i => by rw [h i])

theorem dotFin_congr_right {n : Nat} {u v v' : Fin n → K} (h : ∀ i, v i = v' i) :
    dotFin u v = dotFin u v' :=
  sumFin_congr (fun i => by rw [h i])

/-- Adjoint identity `y^T (A x) = (A^T y)^T x`. -/
theorem dotFin_matVec_adj {m n : Nat}
    (A : Fin m → Fin n → K) (y : Fin m → K) (x : Fin n → K) :
    dotFin y (matVec A x) = dotFin (matVec (matTrans A) y) x := by
  unfold dotFin matVec matTrans
  calc sumFin (fun i => y i ⊠ sumFin (fun j => A i j ⊠ x j))
      = sumFin (fun i => sumFin (fun j => (A i j ⊠ y i) ⊠ x j)) := by
          apply sumFin_congr; intro i
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro j
          rw [← mul_assoc, mul_comm (y i) (A i j)]
    _ = sumFin (fun j => sumFin (fun i => (A i j ⊠ y i) ⊠ x j)) := sumFin_swap _
    _ = sumFin (fun j => sumFin (fun i => A i j ⊠ y i) ⊠ x j) := by
          apply sumFin_congr; intro j
          exact sumFin_mul_right (fun i => A i j ⊠ y i) (x j)

theorem matVec_add {m n : Nat} (A : Fin m → Fin n → K) (u v : Fin n → K) (i : Fin m) :
    matVec A (fun j => u j ⊞ v j) i = matVec A u i ⊞ matVec A v i := by
  unfold matVec
  rw [sumFin_congr (fun j => left_distrib (A i j) (u j) (v j)), sumFin_add]

theorem matVec_sub {m n : Nat} (A : Fin m → Fin n → K) (u v : Fin n → K) (i : Fin m) :
    matVec A (fun j => u j ⊟ v j) i = matVec A u i ⊟ matVec A v i := by
  unfold matVec
  rw [sumFin_congr (fun j => mul_sub (A i j) (u j) (v j)), sumFin_sub]

theorem matVec_smul {m n : Nat} (A : Fin m → Fin n → K) (t : K) (v : Fin n → K) (i : Fin m) :
    matVec A (fun j => t ⊠ v j) i = t ⊠ matVec A v i := by
  unfold matVec
  rw [sumFin_congr (fun j => by rw [← mul_assoc, mul_comm (A i j) t, mul_assoc]), sumFin_mul_left]

/-- Exact entry `(j)` of a sparse row `row : List (Nat × Q)` in `K`. -/
def rowEntryQ : SparseRowQ → Nat → K
  | [], _ => z
  | (c, v) :: rest, j => (if c = j then ofQ v else z) ⊞ rowEntryQ rest j

/-- Exact `m × n` matrix over `K` denoted by sparse row list `Arows`. -/
def sparseMat (m n : Nat) (Arows : SparseMatQ) : Fin m → Fin n → K :=
  fun i j => rowEntryQ (rowGet Arows i.val) j.val

/-- Exact sparse row dot product with `x : Fin n → K`. -/
def rowDotQ {n : Nat} : SparseRowQ → (Fin n → K) → K
  | [], _ => z
  | (c, v) :: rest, x =>
    (if h : c < n then ofQ v ⊠ x ⟨c, h⟩ else z) ⊞ rowDotQ rest x

theorem sumFin_rowEntryQ_mul {n : Nat} (row : SparseRowQ) (x : Fin n → K) :
    sumFin (fun j : Fin n => rowEntryQ row j.val ⊠ x j) = rowDotQ row x := by
  induction row with
  | nil =>
    unfold rowEntryQ rowDotQ
    rw [sumFin_congr (fun j => zero_mul (x j))]
    exact sumFin_const_zero n
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    unfold rowEntryQ rowDotQ
    rw [sumFin_congr (fun j => right_distrib _ _ (x j)), sumFin_add, ih]
    congr 1
    by_cases hlt : c < n
    · simp only [hlt, ↓reduceDIte]
      have hcongr : (fun j : Fin n => (if c = j.val then ofQ (K := K) v else z) ⊠ x j) =
                    (fun j : Fin n => if j = ⟨c, hlt⟩ then ofQ (K := K) v ⊠ x ⟨c, hlt⟩ else z) := by
        funext j
        by_cases hj : j = ⟨c, hlt⟩
        · subst hj; simp
        · have hne : c ≠ j.val := fun heq => hj (Fin.ext heq.symm)
          simp [hj, hne, zero_mul]
      rw [hcongr, sumFin_single]
    · simp only [hlt, ↓reduceDIte]
      have h0 : (fun j : Fin n => (if c = j.val then ofQ (K := K) v else z) ⊠ x j) = fun _ => z := by
        funext j
        have hne : c ≠ j.val := fun heq => hlt (heq ▸ j.isLt)
        simp [hne, zero_mul]
      rw [h0]
      exact sumFin_const_zero n

theorem matVec_sparseMat {m n : Nat} (Arows : SparseMatQ) (x : Fin n → K) (i : Fin m) :
    matVec (sparseMat m n Arows) x i = rowDotQ (rowGet Arows i.val) x :=
  sumFin_rowEntryQ_mul (rowGet Arows i.val) x

theorem rowDotQ_vecOfListQ {n : Nat} (row : SparseRowQ) (x : List Q)
    (hCols : row.all (fun p => decide (p.1 < n)) = true) :
    rowDotQ (K := K) row (vecOfListQ n x) =
      sumListQ (row.map fun p => Q.mul p.2 (listGetQ x p.1)) := by
  induction row with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hCols
    unfold rowDotQ sumListQ
    simp only [List.map_cons, hCols.1, ↓reduceDIte, vecOfListQ, ofQ_mul]
    rw [ih hCols.2]

end VectorAndSparse

/-! ## Pure `O(nnz)` Structural Sparse Matrix Transpose -/

def listConsAt {α : Type} : List (List α) → Nat → α → List (List α)
  | [], _, _ => []
  | xs :: xss, 0, v => (v :: xs) :: xss
  | xs :: xss, k + 1, v => xs :: listConsAt xss k v

theorem listConsAt_length {α : Type} (xss : List (List α)) (k : Nat) (v : α) :
    (listConsAt xss k v).length = xss.length := by
  induction xss generalizing k with
  | nil => rfl
  | cons xs rest ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [listConsAt, ih]

theorem rowGet_listConsAt (cols : SparseMatQ) (c j : Nat) (p : Nat × Q)
    (hj : j < cols.length) :
    rowGet (listConsAt cols c p) j =
      if c = j then p :: rowGet cols j else rowGet cols j := by
  induction cols generalizing c j with
  | nil => cases hj
  | cons col rest ih =>
    cases c with
    | zero =>
      cases j with
      | zero => simp [listConsAt, rowGet]
      | succ j' => simp [listConsAt, rowGet]
    | succ c' =>
      cases j with
      | zero => simp [listConsAt, rowGet]
      | succ j' =>
        simp only [listConsAt, rowGet]
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        rw [ih c' j' hj']
        by_cases h : c' = j'
        · subst h; simp
        · simp [h]

def addRowToCols (i : Nat) : SparseRowQ → SparseMatQ → SparseMatQ
  | [], cols => cols
  | (c, v) :: rest, cols => listConsAt (addRowToCols i rest cols) c (i, v)

theorem addRowToCols_length (i : Nat) (row : SparseRowQ) (cols : SparseMatQ) :
    (addRowToCols i row cols).length = cols.length := by
  induction row with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp only [addRowToCols, listConsAt_length, ih]

theorem rowEntryQ_addRowToCols {K : Type u} [OrderedField K]
    (i : Nat) (row : SparseRowQ) (cols : SparseMatQ) (j r : Nat)
    (hj : j < cols.length) :
    rowEntryQ (K := K) (rowGet (addRowToCols i row cols) j) r =
      (if i = r then rowEntryQ row j else z) ⊞ rowEntryQ (rowGet cols j) r := by
  induction row with
  | nil =>
    unfold addRowToCols rowEntryQ
    by_cases h : i = r <;> simp [h, zero_add]
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    unfold addRowToCols
    have hj' : j < (addRowToCols i rest cols).length := by
      rw [addRowToCols_length]; exact hj
    rw [rowGet_listConsAt _ c j (i, v) hj']
    by_cases hcj : c = j
    · subst hcj
      simp only [ite_true, rowEntryQ]
      rw [ih]
      by_cases hir : i = r
      · simp [hir, add_assoc]
      · simp [hir, zero_add]
    · simp only [hcj, ↓reduceIte, rowEntryQ]
      rw [ih]
      by_cases hir : i = r
      · simp [hir, zero_add]
      · simp [hir]

/-- Build column-compressed transpose of first `m` rows of `Arows`, processing from
    row `m - 1` down to `0` so row indices inside each column remain in ascending order! -/
def transposeSparseAux : Nat → SparseMatQ → Nat → SparseMatQ
  | 0, _, n => List.replicate n []
  | k + 1, Arows, n => addRowToCols k (rowGet Arows k) (transposeSparseAux k Arows n)

def transposeSparse (m n : Nat) (Arows : SparseMatQ) : SparseMatQ :=
  transposeSparseAux m Arows n

theorem transposeSparseAux_length (k : Nat) (Arows : SparseMatQ) (n : Nat) :
    (transposeSparseAux k Arows n).length = n := by
  induction k with
  | zero => simp [transposeSparseAux]
  | succ k' ih => simp [transposeSparseAux, addRowToCols_length, ih]

theorem rowGet_replicate_nil (n j : Nat) :
    rowGet (List.replicate n ([] : SparseRowQ)) j = [] := by
  induction n generalizing j with
  | zero => rfl
  | succ n' ih =>
    cases j with
    | zero => rfl
    | succ j' => exact ih j'

theorem rowEntryQ_transposeSparseAux {K : Type u} [OrderedField K]
    (k : Nat) (Arows : SparseMatQ) (n j r : Nat) (hj : j < n) :
    rowEntryQ (K := K) (rowGet (transposeSparseAux k Arows n) j) r =
      if r < k then rowEntryQ (rowGet Arows r) j else z := by
  induction k with
  | zero =>
    unfold transposeSparseAux
    rw [rowGet_replicate_nil]
    simp [rowEntryQ]
  | succ k' ih =>
    unfold transposeSparseAux
    have hj' : j < (transposeSparseAux k' Arows n).length := by
      rw [transposeSparseAux_length]; exact hj
    rw [rowEntryQ_addRowToCols k' (rowGet Arows k') (transposeSparseAux k' Arows n) j r hj']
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

/-- Core sparse transpose soundness: `(transposeSparse m n Arows)_{j, i} = A_{i, j}` in `K`. -/
theorem sparseMat_transposeSparse {K : Type u} [OrderedField K]
    (m n : Nat) (Arows : SparseMatQ) (i : Fin m) (j : Fin n) :
    sparseMat (K := K) n m (transposeSparse m n Arows) j i =
      sparseMat (K := K) m n Arows i j := by
  unfold sparseMat transposeSparse
  rw [rowEntryQ_transposeSparseAux m Arows n j.val i.val j.isLt]
  simp [i.isLt]

theorem matTransVec_sparseMat {K : Type u} [OrderedField K]
    (m n : Nat) (Arows : SparseMatQ) (y : Fin m → K) (j : Fin n) :
    matVec (matTrans (sparseMat (K := K) m n Arows)) y j =
      rowDotQ (rowGet (transposeSparse m n Arows) j.val) y := by
  have hmat : matVec (matTrans (sparseMat (K := K) m n Arows)) y j =
              matVec (sparseMat (K := K) n m (transposeSparse m n Arows)) y j := by
    unfold matVec matTrans
    apply sumFin_congr; intro i
    rw [sparseMat_transposeSparse m n Arows i j]
  rw [hmat]
  exact matVec_sparseMat (transposeSparse m n Arows) y j

/-! ## Pure-Kernel Checkers for Sparse Matrix-Vector & Dot Products -/

def checkSparseRowDot (n : Nat) (row : SparseRowQ) (x : List Q) (target : Q) (w : SumWitness) : Bool :=
  row.all (fun p => decide (p.1 < n)) &&
  checkSumWith (row.map fun p => Q.mul p.2 (listGetQ x p.1)) target w

theorem checkSparseRowDot_sound {K : Type u} [OrderedField K]
    (n : Nat) (row : SparseRowQ) (x : List Q) (target : Q) (w : SumWitness)
    (h : checkSparseRowDot n row x target w = true) :
    rowDotQ (K := K) row (vecOfListQ n x) = ofQ target := by
  simp only [checkSparseRowDot, Bool.and_eq_true] at h
  rw [rowDotQ_vecOfListQ row x h.1]
  exact checkSumWith_sound _ target w h.2

def witnessAt (ws : Option (List SumWitness)) (i : Nat) : SumWitness :=
  match ws with
  | none => SumWitness.direct
  | some xs =>
    match xs[i]? with
    | some w => w
    | none => SumWitness.direct

def checkSparseMatVec (m n : Nat) (Arows : SparseMatQ) (x target : List Q)
    (ws : Option (List SumWitness)) : Bool :=
  allFin m (fun i => checkSparseRowDot n (rowGet Arows i.val) x (listGetQ target i.val) (witnessAt ws i.val))

theorem checkSparseMatVec_sound {K : Type u} [OrderedField K]
    (m n : Nat) (Arows : SparseMatQ) (x target : List Q)
    (ws : Option (List SumWitness))
    (h : checkSparseMatVec m n Arows x target ws = true) :
    ∀ i : Fin m, matVec (sparseMat (K := K) m n Arows) (vecOfListQ n x) i = vecOfListQ m target i := by
  intro i
  rw [matVec_sparseMat]
  exact checkSparseRowDot_sound n (rowGet Arows i.val) x (listGetQ target i.val) (witnessAt ws i.val)
    (allFin_sound h i)

def checkSparseMatVecZero (m n : Nat) (Arows : SparseMatQ) (x : List Q)
    (ws : Option (List SumWitness)) : Bool :=
  allFin m (fun i => checkSparseRowDot n (rowGet Arows i.val) x Q.zero (witnessAt ws i.val))

theorem checkSparseMatVecZero_sound {K : Type u} [OrderedField K]
    (m n : Nat) (Arows : SparseMatQ) (x : List Q)
    (ws : Option (List SumWitness))
    (h : checkSparseMatVecZero m n Arows x ws = true) :
    ∀ i : Fin m, matVec (sparseMat (K := K) m n Arows) (vecOfListQ n x) i = z := by
  intro i
  rw [matVec_sparseMat]
  have h1 := checkSparseRowDot_sound (K := K) n (rowGet Arows i.val) x Q.zero (witnessAt ws i.val)
    (allFin_sound h i)
  rw [ofQ_zero] at h1
  exact h1

def checkSparseMatTransVec (m n : Nat) (Arows : SparseMatQ) (y target : List Q)
    (ws : Option (List SumWitness)) : Bool :=
  let cols := transposeSparse m n Arows
  allFin n (fun j => checkSparseRowDot m (rowGet cols j.val) y (listGetQ target j.val) (witnessAt ws j.val))

theorem checkSparseMatTransVec_sound {K : Type u} [OrderedField K]
    (m n : Nat) (Arows : SparseMatQ) (y target : List Q)
    (ws : Option (List SumWitness))
    (h : checkSparseMatTransVec m n Arows y target ws = true) :
    ∀ j : Fin n,
      matVec (matTrans (sparseMat (K := K) m n Arows)) (vecOfListQ m y) j = vecOfListQ n target j := by
  intro j
  rw [matTransVec_sparseMat]
  exact checkSparseRowDot_sound m (rowGet (transposeSparse m n Arows) j.val) y
    (listGetQ target j.val) (witnessAt ws j.val) (allFin_sound h j)

def checkDotEq (n : Nat) (u v : List Q) (target : Q) (w : SumWitness) : Bool :=
  checkSumWith (finList n (fun i => Q.mul (listGetQ u i.val) (listGetQ v i.val))) target w

theorem checkDotEq_sound {K : Type u} [OrderedField K]
    (n : Nat) (u v : List Q) (target : Q) (w : SumWitness)
    (h : checkDotEq n u v target w = true) :
    dotFin (vecOfListQ (K := K) n u) (vecOfListQ n v) = ofQ target := by
  have hs := checkSumWith_sound (K := K) _ target w h
  rw [sumListQ_finList] at hs
  unfold dotFin vecOfListQ
  rw [← hs]
  apply sumFin_congr; intro i
  rw [ofQ_mul]

/-! ## Bounded LP Feasibility & Soundness Theorems (`FacetEx-Cert-v1`) -/

section LPTheory

variable {K : Type u} [OrderedField K]

/-- Componentwise box bounds `lb_j ≤ x_j ≤ ub_j` (`none` means unbounded). -/
def InBounds {n : Nat} (lb ub : List (Option Q)) (x : Fin n → K) : Prop :=
  ∀ j : Fin n,
    (match optGetQ lb j.val with | none => True | some l => ofQ l ≼ x j) ∧
    (match optGetQ ub j.val with | none => True | some u => x j ≼ ofQ u)

/-- Primal LP feasibility: `A x = b` and `lb ≤ x ≤ ub`. -/
def IsLPFeasible (m n : Nat) (Arows : SparseMatQ) (b : List Q)
    (lb ub : List (Option Q)) (x : Fin n → K) : Prop :=
  (∀ i : Fin m, matVec (sparseMat m n Arows) x i = vecOfListQ m b i) ∧
  InBounds lb ub x

end LPTheory

def checkInBounds (n : Nat) (lb ub : List (Option Q)) (x : List Q) : Bool :=
  allFin n (fun j =>
    let xj := listGetQ x j.val
    let okL := match optGetQ lb j.val with | none => true | some l => Q.leb l xj
    let okU := match optGetQ ub j.val with | none => true | some u => Q.leb xj u
    okL && okU)

theorem checkInBounds_sound {K : Type u} [OrderedField K]
    (n : Nat) (lb ub : List (Option Q)) (x : List Q)
    (h : checkInBounds n lb ub x = true) :
    InBounds (K := K) lb ub (vecOfListQ n x) := by
  intro j
  have hj := allFin_sound h j
  simp only [Bool.and_eq_true] at hj
  constructor
  · cases hl : optGetQ lb j.val with
    | none => trivial
    | some l =>
      have h1 := hj.1
      rw [hl] at h1
      exact ofQ_le_of_leb h1
  · cases hu : optGetQ ub j.val with
    | none => trivial
    | some u =>
      have h2 := hj.2
      rw [hu] at h2
      exact ofQ_le_of_leb h2

/-- Reusable complementarity lemma: if `z_j > 0 → lb_j = some x_j` and
    `z_j < 0 → ub_j = some x_j`, then for any `x'` in bounds, `0 ≤ ∑_j z_j (x'_j - x_j)`. -/
def checkCompSlack (n : Nat) (lb ub : List (Option Q)) (x zvec : List Q) : Bool :=
  allFin n (fun j =>
    let xj := listGetQ x j.val
    let zj := listGetQ zvec j.val
    if Q.posb zj then
      match optGetQ lb j.val with | none => false | some l => Q.eqb xj l
    else if Q.negb zj then
      match optGetQ ub j.val with | none => false | some u => Q.eqb xj u
    else true)

theorem checkCompSlack_nonneg {K : Type u} [OrderedField K]
    (n : Nat) (lb ub : List (Option Q)) (x zvec : List Q)
    (hCS : checkCompSlack n lb ub x zvec = true)
    (x' : Fin n → K) (hBnd : InBounds lb ub x') :
    z ≼ dotFin (vecOfListQ n zvec) (fun j => x' j ⊟ vecOfListQ n x j) := by
  unfold dotFin
  apply sumFin_nonneg
  intro j
  have hj := allFin_sound hCS j
  have hbj := hBnd j
  unfold vecOfListQ
  cases hp : Q.posb (listGetQ zvec j.val)
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hj
    cases hn : Q.negb (listGetQ zvec j.val)
    · -- z_j = 0
      have hnum0 : (listGetQ zvec j.val).num = 0 := by
        unfold Q.posb at hp; unfold Q.negb at hn
        simp only [decide_eq_false_iff_not] at hp hn
        omega
      have hz0 : ofQ (K := K) (listGetQ zvec j.val) = z :=
        ofQ_eq_zero_of_isZero (by unfold Q.isZero; exact decide_eq_true hnum0)
      rw [hz0, zero_mul]
      exact le_refl z
    · -- z_j < 0 => x_j = ub_j >= x'_j => z_j * (x'_j - x_j) >= 0
      simp only [hn, ↓reduceIte] at hj
      cases hu : optGetQ ub j.val with
      | none => rw [hu] at hj; cases hj
      | some u =>
        rw [hu] at hj
        have hxu : ofQ (K := K) (listGetQ x j.val) = ofQ u := ofQ_eq_of_eqb hj
        have hx'le : x' j ≼ ofQ u := by simpa [hu] using hbj.2
        have hdiff_nonpos : x' j ⊟ ofQ (listGetQ x j.val) ≼ z := by
          rw [hxu]
          have h1 := add_le_add_right (⊝(ofQ (K := K) u)) hx'le
          rw [add_neg] at h1
          exact h1
        have hz_nonpos : ofQ (K := K) (listGetQ zvec j.val) ≼ z := (ofQ_neg_of_negb hn).1
        have hmul := mul_nonneg (neg_nonneg_of_nonpos hz_nonpos) (neg_nonneg_of_nonpos hdiff_nonpos)
        rw [neg_mul_neg] at hmul
        exact hmul
  · -- z_j > 0 => x_j = lb_j <= x'_j => z_j * (x'_j - x_j) >= 0
    simp only [hp, ↓reduceIte] at hj
    cases hl : optGetQ lb j.val with
    | none => rw [hl] at hj; cases hj
    | some l =>
      rw [hl] at hj
      have hxl : ofQ (K := K) (listGetQ x j.val) = ofQ l := ofQ_eq_of_eqb hj
      have hlx' : ofQ l ≼ x' j := by simpa [hl] using hbj.1
      have hdiff_nonneg : z ≼ x' j ⊟ ofQ (listGetQ x j.val) := by
        rw [hxl]; exact sub_nonneg_of_le hlx'
      exact mul_nonneg (ofQ_pos_of_posb hp).1 hdiff_nonneg

/-! ### 1. Exact LP Optimality (`OPTIMAL`) -/

structure LPOptCert where
  m : Nat
  n : Nat
  x : List Q
  y : List Q
  aty : List Q
  s : List Q
  obj : Q
  axSums : Option (List SumWitness) := none
  atySums : Option (List SumWitness) := none
  objSum : SumWitness := SumWitness.direct

def LPOptCert.checkOptimal (Arows : SparseMatQ) (b c : List Q)
    (lb ub : List (Option Q)) (cert : LPOptCert) : Bool :=
  checkInBounds cert.n lb ub cert.x &&
  checkSparseMatVec cert.m cert.n Arows cert.x b cert.axSums &&
  checkSparseMatTransVec cert.m cert.n Arows cert.y cert.aty cert.atySums &&
  allFin cert.n (fun j =>
    Q.eqb (Q.sub (listGetQ c j.val) (listGetQ cert.aty j.val)) (listGetQ cert.s j.val)) &&
  checkCompSlack cert.n lb ub cert.x cert.s &&
  checkDotEq cert.n c cert.x cert.obj cert.objSum

/-- Theorem LP-1: Pure-kernel certified EXACT LP OPTIMALITY over ANY ordered field `K`. -/
theorem LPOptCert.checkOptimal_sound {K : Type u} [OrderedField K]
    (Arows : SparseMatQ) (b c : List Q) (lb ub : List (Option Q)) (cert : LPOptCert)
    (hOk : LPOptCert.checkOptimal Arows b c lb ub cert = true) :
    (IsLPFeasible (K := K) cert.m cert.n Arows b lb ub (vecOfListQ cert.n cert.x) ∧
      dotFin (vecOfListQ (K := K) cert.n c) (vecOfListQ cert.n cert.x) = ofQ cert.obj) ∧
    (∀ x' : Fin cert.n → K,
      IsLPFeasible cert.m cert.n Arows b lb ub x' →
      ofQ cert.obj ≼ dotFin (vecOfListQ cert.n c) x') := by
  simp only [LPOptCert.checkOptimal, Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨hBnd, hAx⟩, hAty⟩, hStat⟩, hCS⟩, hObj⟩
  have hxBnd : InBounds (K := K) lb ub (vecOfListQ cert.n cert.x) :=
    checkInBounds_sound cert.n lb ub cert.x hBnd
  have hxAx : ∀ i : Fin cert.m,
      matVec (sparseMat (K := K) cert.m cert.n Arows) (vecOfListQ cert.n cert.x) i =
      vecOfListQ cert.m b i :=
    checkSparseMatVec_sound cert.m cert.n Arows cert.x b cert.axSums hAx
  have hAtyEq : ∀ j : Fin cert.n,
      matVec (matTrans (sparseMat (K := K) cert.m cert.n Arows)) (vecOfListQ cert.m cert.y) j =
      vecOfListQ cert.n cert.aty j :=
    checkSparseMatTransVec_sound cert.m cert.n Arows cert.y cert.aty cert.atySums hAty
  have hObjEq : dotFin (vecOfListQ (K := K) cert.n c) (vecOfListQ cert.n cert.x) = ofQ cert.obj :=
    checkDotEq_sound cert.n c cert.x cert.obj cert.objSum hObj
  refine ⟨⟨⟨hxAx, hxBnd⟩, hObjEq⟩, ?_⟩
  intro x' hx'
  apply le_of_sub_nonneg
  rw [← hObjEq, ← dotFin_sub_right]
  have hcEq : ∀ j : Fin cert.n,
      vecOfListQ (K := K) cert.n c j =
      matVec (matTrans (sparseMat (K := K) cert.m cert.n Arows)) (vecOfListQ cert.m cert.y) j ⊞
      vecOfListQ cert.n cert.s j := by
    intro j
    have hst := ofQ_eq_of_eqb (K := K) (allFin_sound hStat j)
    rw [ofQ_sub (K := K)] at hst
    rw [hAtyEq j]
    unfold vecOfListQ
    rw [← hst, add_comm, sub_add_cancel]
  rw [dotFin_congr_left hcEq, dotFin_add_left]
  have hAdiff : dotFin (matVec (matTrans (sparseMat (K := K) cert.m cert.n Arows)) (vecOfListQ cert.m cert.y))
      (fun j => x' j ⊟ vecOfListQ cert.n cert.x j) = z := by
    rw [← dotFin_matVec_adj]
    unfold dotFin
    have h0 : ∀ i : Fin cert.m,
        vecOfListQ (K := K) cert.m cert.y i ⊠
        matVec (sparseMat cert.m cert.n Arows) (fun j => x' j ⊟ vecOfListQ cert.n cert.x j) i = z := by
      intro i
      rw [matVec_sub, hx'.1 i, hxAx i, sub_self, mul_zero]
    rw [sumFin_congr h0]
    exact sumFin_const_zero cert.m
  rw [hAdiff, zero_add]
  exact checkCompSlack_nonneg cert.n lb ub cert.x cert.s hCS x' hx'.2

/-! ### 2. Exact LP Infeasibility (`INFEASIBLE`: Farkas Ray or Contradictory Bounds) -/

inductive LPInfeasCert where
  | badBounds (m n col : Nat) : LPInfeasCert
  | farkas (m n : Nat) (y aty : List Q) (byVal bndSum : Q)
      (atySums : Option (List SumWitness) := none)
      (bySum : SumWitness := SumWitness.direct)
      (bndSumW : SumWitness := SumWitness.direct) : LPInfeasCert

def farkasBoundTerm (lb ub : List (Option Q)) (aty : List Q) (j : Nat) : Option Q :=
  let zj := listGetQ aty j
  if Q.posb zj then
    match optGetQ ub j with | none => none | some u => some (Q.mul zj u)
  else if Q.negb zj then
    match optGetQ lb j with | none => none | some l => some (Q.mul zj l)
  else some Q.zero

def farkasBoundTermQ (lb ub : List (Option Q)) (aty : List Q) (j : Nat) : Q :=
  match farkasBoundTerm lb ub aty j with
  | none => Q.zero
  | some q => q

def LPInfeasCert.checkInfeasible (Arows : SparseMatQ) (b : List Q)
    (lb ub : List (Option Q)) : LPInfeasCert → Bool
  | LPInfeasCert.badBounds _ n col =>
    decide (col < n) &&
    match optGetQ lb col, optGetQ ub col with
    | some l, some u => Q.ltb u l
    | _, _ => false
  | LPInfeasCert.farkas m n y aty byVal bndSum atySums bySum bndSumW =>
    checkSparseMatTransVec m n Arows y aty atySums &&
    allFin n (fun j => (farkasBoundTerm lb ub aty j.val).isSome) &&
    checkDotEq m b y byVal bySum &&
    checkSumWith (finList n (fun j => farkasBoundTermQ lb ub aty j.val)) bndSum bndSumW &&
    Q.ltb bndSum byVal

def LPInfeasCert.dimM : LPInfeasCert → Nat
  | LPInfeasCert.badBounds m _ _ => m
  | LPInfeasCert.farkas m _ _ _ _ _ _ _ _ => m

def LPInfeasCert.dimN : LPInfeasCert → Nat
  | LPInfeasCert.badBounds _ n _ => n
  | LPInfeasCert.farkas _ n _ _ _ _ _ _ _ => n

/-- Theorem LP-2: Pure-kernel certified LP INFEASIBILITY over ANY ordered field `K`. -/
theorem LPInfeasCert.checkInfeasible_sound {K : Type u} [OrderedField K]
    (Arows : SparseMatQ) (b : List Q) (lb ub : List (Option Q)) (cert : LPInfeasCert)
    (hOk : LPInfeasCert.checkInfeasible Arows b lb ub cert = true) :
    ¬ ∃ x : Fin cert.dimN → K, IsLPFeasible cert.dimM cert.dimN Arows b lb ub x := by
  cases cert with
  | badBounds m n col =>
    simp only [LPInfeasCert.checkInfeasible, Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨hcol, hlu⟩
    rintro ⟨x, _, hBnd⟩
    have hbj := hBnd ⟨col, hcol⟩
    cases hl : optGetQ lb col with
    | none => rw [hl] at hlu; cases hlu
    | some l =>
      cases hu : optGetQ ub col with
      | none => rw [hl, hu] at hlu; cases hlu
      | some u =>
        rw [hl, hu] at hlu
        have hlx : ofQ (K := K) l ≼ x ⟨col, hcol⟩ := by simpa [hl] using hbj.1
        have hxu : x ⟨col, hcol⟩ ≼ ofQ (K := K) u := by simpa [hu] using hbj.2
        exact not_le_of_lt (ofQ_lt_of_ltb hlu) (le_trans hlx hxu)
  | farkas m n y aty byVal bndSum atySums bySum bndSumW =>
    simp only [LPInfeasCert.checkInfeasible, Bool.and_eq_true] at hOk
    rcases hOk with ⟨⟨⟨⟨hAty, hBndTerms⟩, hBy⟩, hBndSum⟩, hLt⟩
    have hAtyEq := checkSparseMatTransVec_sound (K := K) m n Arows y aty atySums hAty
    have hByEq := checkDotEq_sound (K := K) m b y byVal bySum hBy
    have hBndEq := checkSumWith_sound (K := K) _ bndSum bndSumW hBndSum
    rw [sumListQ_finList] at hBndEq
    rintro ⟨x, hAx, hBnd⟩
    -- Compute b^T y = y^T A x = (A^T y)^T x ≤ ∑_j boundTerm_j = bndSum < byVal, contradiction!
    have hByAx : ofQ (K := K) byVal = dotFin (vecOfListQ n aty) x := by
      calc ofQ (K := K) byVal
          = dotFin (vecOfListQ m b) (vecOfListQ m y) := hByEq.symm
        _ = dotFin (vecOfListQ m y) (vecOfListQ m b) := dotFin_comm _ _
        _ = dotFin (vecOfListQ m y) (matVec (sparseMat m n Arows) x) :=
              dotFin_congr_right (fun i => (hAx i).symm)
        _ = dotFin (matVec (matTrans (sparseMat m n Arows)) (vecOfListQ m y)) x :=
              dotFin_matVec_adj _ _ _
        _ = dotFin (vecOfListQ n aty) x := dotFin_congr_left hAtyEq
    have hLe : dotFin (vecOfListQ (K := K) n aty) x ≼ ofQ bndSum := by
      rw [← hBndEq]
      unfold dotFin
      apply sumFin_le_sumFin
      intro j
      have hj := allFin_sound hBndTerms j
      have hbj := hBnd j
      unfold vecOfListQ farkasBoundTermQ farkasBoundTerm
      unfold farkasBoundTerm at hj
      cases hp : Q.posb (listGetQ aty j.val)
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hj ⊢
        cases hn : Q.negb (listGetQ aty j.val)
        · -- aty_j = 0
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnum0 : (listGetQ aty j.val).num = 0 := by
            unfold Q.posb at hp; unfold Q.negb at hn
            simp only [decide_eq_false_iff_not] at hp hn
            omega
          have hz0 : ofQ (K := K) (listGetQ aty j.val) = z :=
            ofQ_eq_zero_of_isZero (by unfold Q.isZero; exact decide_eq_true hnum0)
          rw [hz0, zero_mul, ofQ_zero]
          exact le_refl z
        · -- aty_j < 0 => aty_j * x_j <= aty_j * lb_j
          simp only [hn, ↓reduceIte] at hj ⊢
          cases hl : optGetQ lb j.val with
          | none => rw [hl] at hj; cases hj
          | some l =>
            have hlx : ofQ (K := K) l ≼ x j := by simpa [hl] using hbj.1
            simp only [ofQ_mul]
            exact mul_le_mul_of_nonpos_left (ofQ_neg_of_negb hn).1 hlx
      · -- aty_j > 0 => aty_j * x_j <= aty_j * ub_j
        simp only [hp, ↓reduceIte] at hj ⊢
        cases hu : optGetQ ub j.val with
        | none => rw [hu] at hj; cases hj
        | some u =>
          have hxu : x j ≼ ofQ (K := K) u := by simpa [hu] using hbj.2
          simp only [ofQ_mul]
          exact mul_le_mul_of_nonneg_left (ofQ_pos_of_posb hp).1 hxu
    rw [← hByAx] at hLe
    exact not_le_of_lt (ofQ_lt_of_ltb hLt) hLe

/-! ### 3. Exact LP Unboundedness Below (`UNBOUNDED`: `∀ M, ∃ x feasible, c^T x < M`) -/

/-- Helper: given any `a0, M, slope : K` with `slope < 0`, there exists `t ≥ 0`
    such that `a0 + t * slope < M`. -/
theorem exists_step_below {K : Type u} [OrderedField K]
    (a0 M slope : K) (hSlope : slope ≺ z) :
    ∃ t : K, z ≼ t ∧ a0 ⊞ (t ⊠ slope) ≺ M := by
  cases le_total M a0 with
  | inl hMa0 =>
    -- Let t = ((M - a0) / slope) + 1 >= 1 > 0
    have hneg_slope : z ≺ ⊝slope := by
      have h1 := add_lt_add_right (⊝slope) hSlope
      rw [add_neg, zero_add] at h1
      exact h1
    have hdiff_nonneg : z ≼ a0 ⊟ M := sub_nonneg_of_le hMa0
    have hq_nonneg : z ≼ (a0 ⊟ M) ⊘ (⊝slope) :=
      mul_nonneg hdiff_nonneg (inv_pos hneg_slope).1
    let t : K := ((a0 ⊟ M) ⊘ (⊝slope)) ⊞ o
    refine ⟨t, add_nonneg hq_nonneg zero_le_one, ?_⟩
    have hts : t ⊠ slope = (M ⊟ a0) ⊞ slope := by
      change (((a0 ⊟ M) ⊘ (⊝slope)) ⊞ o) ⊠ slope = (M ⊟ a0) ⊞ slope
      rw [right_distrib, one_mul]
      congr 1
      have hne : (⊝slope) ≠ z := Ne.symm hneg_slope.2
      have h1 : ((a0 ⊟ M) ⊘ (⊝slope)) ⊠ (⊝slope) = a0 ⊟ M := div_mul_cancel hne
      have h2 : ((a0 ⊟ M) ⊘ (⊝slope)) ⊠ slope = ⊝(a0 ⊟ M) := by
        have h3 := congrArg neg h1
        rw [← mul_neg, neg_neg] at h3
        exact h3
      rw [h2]
      unfold sub
      rw [neg_add_rev, neg_neg, add_comm]
    rw [hts, ← add_assoc, add_comm a0 (M ⊟ a0), sub_add_cancel]
    have hlt := add_lt_add_left M hSlope
    rw [add_zero] at hlt
    exact hlt
  | inr ha0M =>
    -- a0 ≤ M: take t = 1 > 0, then a0 + slope < a0 ≤ M
    refine ⟨o, zero_le_one, ?_⟩
    rw [one_mul]
    have hlt := add_lt_add_left a0 hSlope
    rw [add_zero] at hlt
    exact lt_of_lt_of_le hlt ha0M

def checkRayBounds (n : Nat) (lb ub : List (Option Q)) (ray : List Q) : Bool :=
  allFin n (fun j =>
    let rj := listGetQ ray j.val
    let okL := if Q.negb rj then (optGetQ lb j.val).isNone else true
    let okU := if Q.posb rj then (optGetQ ub j.val).isNone else true
    okL && okU)

theorem checkRayBounds_step {K : Type u} [OrderedField K]
    (n : Nat) (lb ub : List (Option Q)) (x0 ray : List Q)
    (hBnd0 : InBounds (K := K) lb ub (vecOfListQ n x0))
    (hRay : checkRayBounds n lb ub ray = true)
    (t : K) (ht : z ≼ t) :
    InBounds (K := K) lb ub (fun j => vecOfListQ n x0 j ⊞ t ⊠ vecOfListQ n ray j) := by
  intro j
  have hj := allFin_sound hRay j
  simp only [Bool.and_eq_true] at hj
  have hbj := hBnd0 j
  constructor
  · cases hl : optGetQ lb j.val with
    | none => trivial
    | some l =>
      have hl0 : ofQ (K := K) l ≼ vecOfListQ n x0 j := by simpa [hl] using hbj.1
      have hrNonneg : z ≼ vecOfListQ (K := K) n ray j := by
        cases hneg : Q.negb (listGetQ ray j.val)
        · unfold Q.negb at hneg
          simp only [decide_eq_false_iff_not] at hneg
          exact ofQ_nonneg_of_nonnegb (by unfold Q.nonnegb; exact decide_eq_true (by omega))
        · have h1 := hj.1
          simp only [hneg, ↓reduceIte, hl, Option.isNone_some] at h1
          cases h1
      have hstep := add_le_add_left (vecOfListQ (K := K) n x0 j) (mul_nonneg ht hrNonneg)
      rw [add_zero] at hstep
      exact le_trans hl0 hstep
  · cases hu : optGetQ ub j.val with
    | none => trivial
    | some u =>
      have hu0 : vecOfListQ (K := K) n x0 j ≼ ofQ u := by simpa [hu] using hbj.2
      have hrNonpos : vecOfListQ (K := K) n ray j ≼ z := by
        cases hpos : Q.posb (listGetQ ray j.val)
        · unfold Q.posb at hpos
          simp only [decide_eq_false_iff_not] at hpos
          have h1 : ofQ (K := K) (listGetQ ray j.val) ≼ ofQ Q.zero :=
            ofQ_le_of_leb (by
              unfold Q.leb Q.zero Q.denInt
              refine decide_eq_true ?_
              change (listGetQ ray j.val).num * 1 ≤ 0 * Int.ofNat ((listGetQ ray j.val).denPred + 1)
              omega)
          rw [ofQ_zero] at h1; exact h1
        · have h2 := hj.2
          simp only [hpos, ↓reduceIte, hu, Option.isNone_some] at h2
          cases h2
      have htrNonpos : t ⊠ vecOfListQ (K := K) n ray j ≼ z := by
        have h1 := mul_le_mul_of_nonneg_left ht hrNonpos
        rw [mul_zero] at h1
        exact h1
      have hstep := add_le_add_left (vecOfListQ (K := K) n x0 j) htrNonpos
      rw [add_zero] at hstep
      exact le_trans hstep hu0

structure LPUnbCert where
  m : Nat
  n : Nat
  x0 : List Q
  ray : List Q
  cr : Q
  ax0Sums : Option (List SumWitness) := none
  arSums : Option (List SumWitness) := none
  crSum : SumWitness := SumWitness.direct

def LPUnbCert.checkUnbounded (Arows : SparseMatQ) (b c : List Q)
    (lb ub : List (Option Q)) (cert : LPUnbCert) : Bool :=
  checkInBounds cert.n lb ub cert.x0 &&
  checkRayBounds cert.n lb ub cert.ray &&
  checkSparseMatVec cert.m cert.n Arows cert.x0 b cert.ax0Sums &&
  checkSparseMatVecZero cert.m cert.n Arows cert.ray cert.arSums &&
  checkDotEq cert.n c cert.ray cert.cr cert.crSum &&
  Q.negb cert.cr

/-- Theorem LP-3: Pure-kernel certified LP UNBOUNDEDNESS BELOW over ANY ordered field `K`:
    for every `M : K`, there exists a feasible `x` with `c^T x < M`. -/
theorem LPUnbCert.checkUnbounded_sound {K : Type u} [OrderedField K]
    (Arows : SparseMatQ) (b c : List Q) (lb ub : List (Option Q)) (cert : LPUnbCert)
    (hOk : LPUnbCert.checkUnbounded Arows b c lb ub cert = true) :
    ∀ M : K, ∃ x : Fin cert.n → K,
      IsLPFeasible cert.m cert.n Arows b lb ub x ∧
      dotFin (vecOfListQ cert.n c) x ≺ M := by
  simp only [LPUnbCert.checkUnbounded, Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨hBnd0, hRay⟩, hAx0⟩, hAr⟩, hCr⟩, hNeg⟩
  have hx0Bnd := checkInBounds_sound (K := K) cert.n lb ub cert.x0 hBnd0
  have hx0Ax := checkSparseMatVec_sound (K := K) cert.m cert.n Arows cert.x0 b cert.ax0Sums hAx0
  have hRayAr := checkSparseMatVecZero_sound (K := K) cert.m cert.n Arows cert.ray cert.arSums hAr
  have hCrEq := checkDotEq_sound (K := K) cert.n c cert.ray cert.cr cert.crSum hCr
  have hCrNeg : dotFin (vecOfListQ (K := K) cert.n c) (vecOfListQ cert.n cert.ray) ≺ z := by
    rw [hCrEq]; exact ofQ_neg_of_negb hNeg
  intro M
  rcases exists_step_below (dotFin (vecOfListQ (K := K) cert.n c) (vecOfListQ cert.n cert.x0)) M
      (dotFin (vecOfListQ cert.n c) (vecOfListQ cert.n cert.ray)) hCrNeg with ⟨t, ht, hlt⟩
  refine ⟨fun j => vecOfListQ cert.n cert.x0 j ⊞ t ⊠ vecOfListQ cert.n cert.ray j, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [matVec_add, matVec_smul, hx0Ax i, hRayAr i, mul_zero, add_zero]
  · exact checkRayBounds_step cert.n lb ub cert.x0 cert.ray hx0Bnd hRay t ht
  · rw [dotFin_add_right, dotFin_smul_right]
    exact hlt

end FacetEx
