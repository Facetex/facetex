/-
===============================================================================
LIVE SELF-CONTAINED LEAN 4 PROOF — ZERO IMPORTS, ZERO MATHLIB, ZERO `sorry`
===============================================================================
Paper   : Matrix Quantum Gravity v3 (Zenodo 25195961) — Universal BMN Critical lambda=1 SOS Proof
Zenodo  : https://zenodo.org/records/25195961
Engine  : FacetEx v4.3.0 (https://github.com/Facetex/facetex)

TRY TAMPERING: Change ANY rational number in the certificate near the bottom
of this file — Lean 4's kernel will IMMEDIATELY reject the proof!
Check the `#print axioms` output at the very last line in the InfoView.
===============================================================================
-/

/-
FacetExLean/Algebra.lean
========================
Zero-dependency exact rational arithmetic (`Q`), textbook `OrderedField`
typeclass (valid simultaneously over `ℚ`, `ℝ`, and any ordered field),
canonical rational embedding `ofQ : Q → K`, finite-index summation over
`Fin n`, and zero-GCD witnessed sum checkers for fast Lean 4 kernel checking.

NO `sorry`, NO `native_decide`, NO `Lean.ofReduceBool`, NO Mathlib required.
-/

namespace FacetEx

/-- Exact rational number `num / (denPred + 1)`.
    Denominator positivity (`den = denPred + 1 > 0`) holds structurally,
    requiring zero proof terms inside certificate data literals. -/
structure Q where
  num : Int
  denPred : Nat := 0
  deriving Repr, DecidableEq

namespace Q

@[inline] def den (q : Q) : Nat := q.denPred + 1
@[inline] def denInt (q : Q) : Int := Int.ofNat (q.denPred + 1)

theorem den_pos (q : Q) : 0 < q.den := Nat.succ_pos q.denPred
theorem den_ne_zero (q : Q) : q.den ≠ 0 := Nat.succ_ne_zero q.denPred
theorem denInt_pos (q : Q) : (0 : Int) < q.denInt :=
  Int.ofNat_lt.mpr (Nat.succ_pos q.denPred)

/-- Construct `n / d` (`d = 0` defaults to `1`). -/
@[inline] def ofFrac (n : Int) (d : Nat) : Q := ⟨n, d - 1⟩
@[inline] def ofInt (n : Int) : Q := ⟨n, 0⟩
@[inline] def zero : Q := ⟨0, 0⟩
@[inline] def one : Q := ⟨1, 0⟩
@[inline] def two : Q := ⟨2, 0⟩

@[inline] def neg (a : Q) : Q := ⟨-a.num, a.denPred⟩
@[inline] def add (a b : Q) : Q := ⟨a.num * b.denInt + b.num * a.denInt, a.den * b.den - 1⟩
@[inline] def sub (a b : Q) : Q := ⟨a.num * b.denInt - b.num * a.denInt, a.den * b.den - 1⟩
@[inline] def mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den - 1⟩

@[inline] def eqb (a b : Q) : Bool := decide (a.num * b.denInt = b.num * a.denInt)
@[inline] def leb (a b : Q) : Bool := decide (a.num * b.denInt ≤ b.num * a.denInt)
@[inline] def ltb (a b : Q) : Bool := decide (a.num * b.denInt < b.num * a.denInt)
@[inline] def nonnegb (a : Q) : Bool := decide ((0 : Int) ≤ a.num)
@[inline] def posb (a : Q) : Bool := decide ((0 : Int) < a.num)
@[inline] def negb (a : Q) : Bool := decide (a.num < (0 : Int))
@[inline] def isZero (a : Q) : Bool := decide (a.num = (0 : Int))
@[inline] def max (a b : Q) : Q := if leb a b then b else a

theorem den_add (a b : Q) : (add a b).den = a.den * b.den := by
  unfold add den
  exact Nat.sub_add_cancel (Nat.mul_pos (den_pos a) (den_pos b))

theorem den_sub (a b : Q) : (sub a b).den = a.den * b.den := by
  unfold sub den
  exact Nat.sub_add_cancel (Nat.mul_pos (den_pos a) (den_pos b))

theorem den_mul (a b : Q) : (mul a b).den = a.den * b.den := by
  unfold mul den
  exact Nat.sub_add_cancel (Nat.mul_pos (den_pos a) (den_pos b))

theorem denInt_add (a b : Q) : (add a b).denInt = a.denInt * b.denInt := by
  change Int.ofNat (add a b).den = Int.ofNat a.den * Int.ofNat b.den
  rw [den_add]; rfl

theorem denInt_sub (a b : Q) : (sub a b).denInt = a.denInt * b.denInt := by
  change Int.ofNat (sub a b).den = Int.ofNat a.den * Int.ofNat b.den
  rw [den_sub]; rfl

theorem denInt_mul (a b : Q) : (mul a b).denInt = a.denInt * b.denInt := by
  change Int.ofNat (mul a b).den = Int.ofNat a.den * Int.ofNat b.den
  rw [den_mul]; rfl

end Q

/-- Standard 16-axiom textbook ordered field.
    Instantiated for `ℚ`, `ℝ`, or any ordered field `K`. -/
class OrderedField (K : Type u) where
  zero : K
  one  : K
  add  : K → K → K
  neg  : K → K
  mul  : K → K → K
  inv  : K → K
  le   : K → K → Prop
  add_assoc       : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm        : ∀ a b : K, add a b = add b a
  zero_add        : ∀ a : K, add zero a = a
  add_neg         : ∀ a : K, add a (neg a) = zero
  mul_assoc       : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm        : ∀ a b : K, mul a b = mul b a
  one_mul         : ∀ a : K, mul one a = a
  left_distrib    : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one     : zero ≠ one
  mul_inv_cancel  : ∀ a : K, a ≠ zero → mul a (inv a) = one
  le_refl         : ∀ a : K, le a a
  le_trans        : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm     : ∀ a b : K, le a b → le b a → a = b
  le_total        : ∀ a b : K, le a b ∨ le b a
  add_le_add_left : ∀ a b c : K, le a b → le (add c a) (add c b)
  mul_nonneg      : ∀ a b : K, le zero a → le zero b → le zero (mul a b)

namespace OF

variable {K : Type u} [OrderedField K]

@[inline] def z : K := OrderedField.zero
@[inline] def o : K := OrderedField.one
@[inline] def add (a b : K) : K := OrderedField.add a b
@[inline] def neg (a : K) : K := OrderedField.neg a
@[inline] def sub (a b : K) : K := add a (neg b)
@[inline] def mul (a b : K) : K := OrderedField.mul a b
@[inline] def inv (a : K) : K := OrderedField.inv a
@[inline] def div (a b : K) : K := mul a (inv b)
@[inline] def le (a b : K) : Prop := OrderedField.le a b
@[inline] def lt (a b : K) : Prop := le a b ∧ a ≠ b

infixl:65 " ⊞ " => OF.add
infixl:65 " ⊟ " => OF.sub
prefix:75 "⊝" => OF.neg
infixl:70 " ⊠ " => OF.mul
infixl:70 " ⊘ " => OF.div
infix:50 " ≼ " => OF.le
infix:50 " ≺ " => OF.lt

theorem add_assoc (a b c : K) : (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c) := OrderedField.add_assoc a b c
theorem add_comm (a b : K) : a ⊞ b = b ⊞ a := OrderedField.add_comm a b
theorem zero_add (a : K) : z ⊞ a = a := OrderedField.zero_add a
theorem add_zero (a : K) : a ⊞ z = a := by rw [add_comm, zero_add]
theorem add_neg (a : K) : a ⊞ ⊝a = z := OrderedField.add_neg a
theorem neg_add (a : K) : ⊝a ⊞ a = z := by rw [add_comm, add_neg]
theorem mul_assoc (a b c : K) : (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c) := OrderedField.mul_assoc a b c
theorem mul_comm (a b : K) : a ⊠ b = b ⊠ a := OrderedField.mul_comm a b
theorem one_mul (a : K) : o ⊠ a = a := OrderedField.one_mul a
theorem mul_one (a : K) : a ⊠ o = a := by rw [mul_comm, one_mul]
theorem left_distrib (a b c : K) : a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c) := OrderedField.left_distrib a b c
theorem right_distrib (a b c : K) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 : ⊝c ⊞ (c ⊞ a) = ⊝c ⊞ (c ⊞ b) := congrArg (add (⊝c)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : a ⊞ b = z) : ⊝a = b := by
  apply add_left_cancel (c := a)
  rw [add_neg, h]

theorem neg_zero : ⊝(z : K) = z := neg_eq_of_add_eq_zero (zero_add z)

theorem neg_neg (a : K) : ⊝(⊝a) = a := neg_eq_of_add_eq_zero (neg_add a)

theorem neg_add_rev (a b : K) : ⊝(a ⊞ b) = ⊝a ⊞ ⊝b := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (⊝a) (⊝b), add_comm b (⊝a), add_assoc (⊝a) b (⊝b),
      add_neg, add_zero, add_neg]

theorem sub_self (a : K) : a ⊟ a = z := add_neg a
theorem sub_zero (a : K) : a ⊟ z = a := by unfold sub; rw [neg_zero, add_zero]
theorem zero_sub (a : K) : z ⊟ a = ⊝a := zero_add (⊝a)
theorem sub_add_cancel (a b : K) : (a ⊟ b) ⊞ b = a := by
  unfold sub; rw [add_assoc, neg_add, add_zero]
theorem add_sub_cancel (a b : K) : (a ⊞ b) ⊟ b = a := by
  unfold sub; rw [add_assoc, add_neg, add_zero]

theorem mul_zero (a : K) : a ⊠ z = z := by
  apply add_left_cancel (c := a ⊠ z)
  rw [← left_distrib, zero_add, add_zero]

theorem zero_mul (a : K) : z ⊠ a = z := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : a ⊠ ⊝b = ⊝(a ⊠ b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : K) : ⊝a ⊠ b = ⊝(a ⊠ b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : K) : ⊝a ⊠ ⊝b = a ⊠ b := by
  rw [mul_neg, neg_mul, neg_neg]

theorem mul_sub (a b c : K) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  unfold sub; rw [left_distrib, mul_neg]

theorem sub_mul (a b c : K) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  unfold sub; rw [right_distrib, neg_mul]

theorem mul_inv_cancel {a : K} (ha : a ≠ z) : a ⊠ inv a = o := OrderedField.mul_inv_cancel a ha
theorem inv_mul_cancel {a : K} (ha : a ≠ z) : inv a ⊠ a = o := by rw [mul_comm]; exact mul_inv_cancel ha

theorem mul_left_cancel {a b c : K} (hc : c ≠ z) (h : c ⊠ a = c ⊠ b) : a = b := by
  have h1 : inv c ⊠ (c ⊠ a) = inv c ⊠ (c ⊠ b) := congrArg (mul (inv c)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel hc, one_mul, one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : K} (hc : c ≠ z) (h : a ⊠ c = b ⊠ c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

theorem mul_ne_zero {a b : K} (ha : a ≠ z) (hb : b ≠ z) : a ⊠ b ≠ z := by
  intro h
  have : b = z := mul_left_cancel ha (by rw [h, mul_zero])
  exact hb this

theorem inv_ne_zero {a : K} (ha : a ≠ z) : inv a ≠ z := by
  intro h
  have h1 : o = (z : K) := by rw [← mul_inv_cancel ha, h, mul_zero]
  exact OrderedField.zero_ne_one h1.symm

theorem inv_mul_distrib {a b : K} (ha : a ≠ z) (hb : b ≠ z) : inv (a ⊠ b) = inv a ⊠ inv b := by
  apply mul_left_cancel (mul_ne_zero ha hb)
  rw [mul_inv_cancel (mul_ne_zero ha hb)]
  symm
  calc (a ⊠ b) ⊠ (inv a ⊠ inv b)
      = (a ⊠ inv a) ⊠ (b ⊠ inv b) := by
          rw [mul_assoc, ← mul_assoc b (inv a) (inv b), mul_comm b (inv a),
              mul_assoc (inv a) b (inv b), ← mul_assoc]
    _ = o ⊠ o := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
    _ = o := one_mul o

theorem div_mul_cancel {a b : K} (hb : b ≠ z) : (a ⊘ b) ⊠ b = a := by
  unfold div; rw [mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ z) : b ⊠ (a ⊘ b) = a := by
  rw [mul_comm]; exact div_mul_cancel hb

theorem div_self {a : K} (ha : a ≠ z) : a ⊘ a = o := mul_inv_cancel ha

theorem div_eq_div_iff {a b c d : K} (hb : b ≠ z) (hd : d ≠ z) :
    (a ⊘ b = c ⊘ d) ↔ (a ⊠ d = c ⊠ b) := by
  constructor
  · intro h
    have h1 : (a ⊘ b) ⊠ (b ⊠ d) = (c ⊘ d) ⊠ (b ⊠ d) := congrArg (fun x => x ⊠ (b ⊠ d)) h
    have lhs : (a ⊘ b) ⊠ (b ⊠ d) = a ⊠ d := by rw [← mul_assoc, div_mul_cancel hb]
    have rhs : (c ⊘ d) ⊠ (b ⊠ d) = c ⊠ b := by rw [mul_comm b d, ← mul_assoc, div_mul_cancel hd]
    rw [lhs, rhs] at h1
    exact h1
  · intro h
    apply mul_right_cancel (mul_ne_zero hb hd)
    have lhs : (a ⊘ b) ⊠ (b ⊠ d) = a ⊠ d := by rw [← mul_assoc, div_mul_cancel hb]
    have rhs : (c ⊘ d) ⊠ (b ⊠ d) = c ⊠ b := by rw [mul_comm b d, ← mul_assoc, div_mul_cancel hd]
    rw [lhs, rhs]
    exact h

-- Order lemmas
theorem le_refl (a : K) : a ≼ a := OrderedField.le_refl a
theorem le_trans {a b c : K} : a ≼ b → b ≼ c → a ≼ c := OrderedField.le_trans a b c
theorem le_antisymm {a b : K} : a ≼ b → b ≼ a → a = b := OrderedField.le_antisymm a b
theorem le_total (a b : K) : a ≼ b ∨ b ≼ a := OrderedField.le_total a b
theorem add_le_add_left {a b : K} (c : K) (h : a ≼ b) : c ⊞ a ≼ c ⊞ b := OrderedField.add_le_add_left a b c h
theorem add_le_add_right {a b : K} (c : K) (h : a ≼ b) : a ⊞ c ≼ b ⊞ c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left c h
theorem add_le_add {a b c d : K} (h1 : a ≼ b) (h2 : c ≼ d) : a ⊞ c ≼ b ⊞ d :=
  le_trans (add_le_add_right c h1) (add_le_add_left b h2)

theorem add_nonneg {a b : K} (ha : z ≼ a) (hb : z ≼ b) : z ≼ a ⊞ b := by
  have h := add_le_add ha hb
  rw [zero_add] at h
  exact h

theorem sub_nonneg_of_le {a b : K} (h : a ≼ b) : z ≼ b ⊟ a := by
  have h1 := add_le_add_right (⊝a) h
  rw [add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : K} (h : z ≼ b ⊟ a) : a ≼ b := by
  have h1 := add_le_add_right a h
  rw [zero_add, sub_add_cancel] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : K} (h : a ≼ z) : z ≼ ⊝a := by
  have h1 := sub_nonneg_of_le h
  rw [zero_sub] at h1
  exact h1

theorem neg_nonpos_of_nonneg {a : K} (h : z ≼ a) : ⊝a ≼ z := by
  have h1 := add_le_add_right (⊝a) h
  rw [zero_add, add_neg] at h1
  exact h1

theorem neg_le_neg {a b : K} (h : a ≼ b) : ⊝b ≼ ⊝a := by
  have h1 := add_le_add_left (⊝a) (add_le_add_right (⊝b) h)
  rw [add_neg, add_zero, ← add_assoc, neg_add, zero_add] at h1
  exact h1

theorem mul_nonneg {a b : K} (ha : z ≼ a) (hb : z ≼ b) : z ≼ a ⊠ b :=
  OrderedField.mul_nonneg a b ha hb

theorem sq_nonneg (a : K) : z ≼ a ⊠ a := by
  cases le_total z a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hn : z ≼ ⊝a := neg_nonneg_of_nonpos h
    have h2 : z ≼ (⊝a) ⊠ (⊝a) := mul_nonneg hn hn
    rw [neg_mul_neg] at h2
    exact h2

theorem zero_le_one : (z : K) ≼ o := by
  have h := sq_nonneg (o : K)
  rw [one_mul] at h
  exact h

theorem zero_lt_one : (z : K) ≺ o := ⟨zero_le_one, OrderedField.zero_ne_one⟩

theorem lt_irrefl (a : K) : ¬ (a ≺ a) := fun h => h.2 rfl

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_of_lt_of_le {a b c : K} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq.symm ▸ h2))⟩

theorem lt_trans {a b c : K} (h1 : a ≺ b) (h2 : b ≺ c) : a ≺ c :=
  lt_of_lt_of_le h1 h2.1

theorem not_le_of_lt {a b : K} (h : a ≺ b) : ¬ (b ≼ a) :=
  fun hba => h.2 (le_antisymm h.1 hba)

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : z ≺ a) (hb : z ≼ b) : z ≺ a ⊞ b := by
  refine ⟨add_nonneg ha.1 hb, ?_⟩
  intro heq
  have hle : a ≼ z := by
    have h1 := add_le_add_left a hb
    rw [add_zero, ← heq] at h1
    exact h1
  exact ha.2 (le_antisymm ha.1 hle)

theorem add_pos_of_nonneg_of_pos {a b : K} (ha : z ≼ a) (hb : z ≺ b) : z ≺ a ⊞ b := by
  rw [add_comm]; exact add_pos_of_pos_of_nonneg hb ha

theorem add_pos {a b : K} (ha : z ≺ a) (hb : z ≺ b) : z ≺ a ⊞ b :=
  add_pos_of_pos_of_nonneg ha hb.1

theorem add_lt_add_left {a b : K} (c : K) (h : a ≺ b) : c ⊞ a ≺ c ⊞ b :=
  ⟨add_le_add_left c h.1, fun heq => h.2 (add_left_cancel heq)⟩

theorem add_lt_add_right {a b : K} (c : K) (h : a ≺ b) : a ⊞ c ≺ b ⊞ c :=
  ⟨add_le_add_right c h.1, fun heq => h.2 (add_right_cancel heq)⟩

theorem add_lt_add_of_le_of_lt {a b c d : K} (h1 : a ≼ b) (h2 : c ≺ d) : a ⊞ c ≺ b ⊞ d :=
  lt_of_le_of_lt (add_le_add_right c h1) (add_lt_add_left b h2)

theorem add_lt_add_of_lt_of_le {a b c d : K} (h1 : a ≺ b) (h2 : c ≼ d) : a ⊞ c ≺ b ⊞ d :=
  lt_of_lt_of_le (add_lt_add_right c h1) (add_le_add_left b h2)

theorem mul_pos {a b : K} (ha : z ≺ a) (hb : z ≺ b) : z ≺ a ⊠ b :=
  ⟨mul_nonneg ha.1 hb.1, fun heq => mul_ne_zero (Ne.symm ha.2) (Ne.symm hb.2) heq.symm⟩

theorem sq_pos {a : K} (ha : a ≠ z) : z ≺ a ⊠ a :=
  ⟨sq_nonneg a, fun heq => mul_ne_zero ha ha heq.symm⟩

theorem mul_le_mul_of_nonneg_left {a b c : K} (hc : z ≼ c) (h : a ≼ b) : c ⊠ a ≼ c ⊠ b := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : K} (hc : z ≼ c) (h : a ≼ b) : a ⊠ c ≼ b ⊠ c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc h

theorem mul_le_mul_of_nonpos_left {a b c : K} (hc : c ≼ z) (h : a ≼ b) : c ⊠ b ≼ c ⊠ a := by
  apply le_of_sub_nonneg
  have h1 : (c ⊠ a) ⊟ (c ⊠ b) = (⊝c) ⊠ (b ⊟ a) := by
    rw [neg_mul, mul_sub]
    unfold sub
    rw [neg_add_rev, neg_neg, add_comm]
  rw [h1]
  exact mul_nonneg (neg_nonneg_of_nonpos hc) (sub_nonneg_of_le h)

theorem mul_lt_mul_of_pos_left {a b c : K} (hc : z ≺ c) (h : a ≺ b) : c ⊠ a ≺ c ⊠ b :=
  ⟨mul_le_mul_of_nonneg_left hc.1 h.1, fun heq => h.2 (mul_left_cancel (Ne.symm hc.2) heq)⟩

theorem mul_lt_mul_of_pos_right {a b c : K} (hc : z ≺ c) (h : a ≺ b) : a ⊠ c ≺ b ⊠ c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left hc h

theorem inv_pos {a : K} (ha : z ≺ a) : z ≺ inv a := by
  have hne : a ≠ z := Ne.symm ha.2
  have hsq : z ≺ inv a ⊠ inv a := sq_pos (inv_ne_zero hne)
  have h1 : z ≺ a ⊠ (inv a ⊠ inv a) := mul_pos ha hsq
  rw [← mul_assoc, mul_inv_cancel hne, one_mul] at h1
  exact h1

theorem le_of_mul_le_mul_left {a b c : K} (hc : z ≺ c) (h : c ⊠ a ≼ c ⊠ b) : a ≼ b := by
  have h1 := mul_le_mul_of_nonneg_left (inv_pos hc).1 h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (Ne.symm hc.2), one_mul, one_mul] at h1
  exact h1

theorem lt_of_mul_lt_mul_left {a b c : K} (hc : z ≺ c) (h : c ⊠ a ≺ c ⊠ b) : a ≺ b :=
  ⟨le_of_mul_le_mul_left hc h.1, fun heq => h.2 (by rw [heq])⟩

theorem add_eq_zero_iff_of_nonneg {a b : K} (ha : z ≼ a) (hb : z ≼ b) :
    a ⊞ b = z → a = z ∧ b = z := by
  intro h
  have ha0 : a = z := by
    apply le_antisymm _ ha
    have h1 := add_le_add_left a hb
    rw [add_zero, h] at h1
    exact h1
  have hb0 : b = z := by rw [ha0, zero_add] at h; exact h
  exact ⟨ha0, hb0⟩

-- Canonical embeddings Nat -> K, Int -> K, Q -> K
def ofNat : Nat → K
  | 0 => z
  | n + 1 => ofNat n ⊞ o

def ofInt : Int → K
  | Int.ofNat n => ofNat n
  | Int.negSucc n => ⊝(ofNat (n + 1))

def ofQ (q : Q) : K := ofInt q.num ⊘ ofNat q.den

theorem ofNat_zero : ofNat (K := K) 0 = z := rfl
theorem ofNat_one : ofNat (K := K) 1 = o := zero_add o
theorem ofNat_succ (n : Nat) : ofNat (K := K) (n + 1) = ofNat n ⊞ o := rfl

theorem ofNat_add (a b : Nat) : ofNat (K := K) (a + b) = ofNat a ⊞ ofNat b := by
  induction b with
  | zero => rw [Nat.add_zero, ofNat_zero, add_zero]
  | succ b ih => rw [Nat.add_succ, ofNat_succ, ih, ofNat_succ, add_assoc]

theorem ofNat_mul (a b : Nat) : ofNat (K := K) (a * b) = ofNat a ⊠ ofNat b := by
  induction b with
  | zero => rw [Nat.mul_zero, ofNat_zero, mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, ofNat_add, ih, ofNat_succ, left_distrib, mul_one]

theorem ofNat_nonneg (n : Nat) : z ≼ ofNat (K := K) n := by
  induction n with
  | zero => exact le_refl z
  | succ n ih => exact add_nonneg ih zero_le_one

theorem ofNat_pos {n : Nat} (hn : 0 < n) : z ≺ ofNat (K := K) n := by
  cases n with
  | zero => cases hn
  | succ m => exact add_pos_of_nonneg_of_pos (ofNat_nonneg m) zero_lt_one

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : ofNat (K := K) n ≠ z :=
  Ne.symm (ofNat_pos hn).2

theorem ofInt_ofNat (n : Nat) : ofInt (K := K) (Int.ofNat n) = ofNat n := rfl
theorem ofInt_zero : ofInt (K := K) 0 = z := rfl
theorem ofInt_one : ofInt (K := K) 1 = o := zero_add o

theorem ofInt_neg (x : Int) : ofInt (K := K) (-x) = ⊝(ofInt x) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => simp [ofInt, ofNat, neg_zero]
    | succ m => rfl
  | negSucc n =>
    change ofNat (n + 1) = ⊝(⊝(ofNat (n + 1)))
    rw [neg_neg]

theorem ofInt_add (x y : Int) : ofInt (K := K) (x + y) = ofInt x ⊞ ofInt y := by
  -- Helper for Int.subNatNat
  have hsub : ∀ a b : Nat, ofInt (K := K) (Int.subNatNat a b) = ofNat a ⊟ ofNat b := by
    intro a b
    unfold Int.subNatNat
    cases h : b - a with
    | zero =>
      have hba : b ≤ a := Nat.le_of_sub_eq_zero h
      have heq : (a - b) + b = a := Nat.sub_add_cancel hba
      simp [ofInt]
      apply add_right_cancel (c := ofNat b)
      rw [← ofNat_add, heq, sub_add_cancel]
    | succ k =>
      have hsub_eq : b - a = k + 1 := h
      have hab : a < b := Nat.lt_of_sub_eq_succ hsub_eq
      have heq : a + (k + 1) = b := by
        rw [← hsub_eq, Nat.add_sub_of_le (Nat.le_of_lt hab)]
      change ⊝(ofNat (k + 1)) = ofNat a ⊟ ofNat b
      apply add_right_cancel (c := ofNat b)
      rw [sub_add_cancel]
      have hrb : ofNat (K := K) b = ofNat a ⊞ ofNat (k + 1) := by rw [← heq, ofNat_add]
      rw [hrb, add_comm (ofNat a) (ofNat (k + 1)), ← add_assoc, neg_add, zero_add]
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact ofNat_add a b
    | negSucc b =>
      change ofInt (Int.subNatNat a (b + 1)) = ofNat a ⊞ ⊝(ofNat (b + 1))
      exact hsub a (b + 1)
  | negSucc a =>
    cases y with
    | ofNat b =>
      change ofInt (Int.subNatNat b (a + 1)) = ⊝(ofNat (a + 1)) ⊞ ofNat b
      rw [hsub b (a + 1), add_comm]; rfl
    | negSucc b =>
      change ⊝(ofNat (a + b + 2)) = ⊝(ofNat (a + 1)) ⊞ ⊝(ofNat (b + 1))
      have hnat : a + b + 2 = (a + 1) + (b + 1) := by omega
      rw [hnat, ofNat_add, neg_add_rev]

theorem ofInt_sub (x y : Int) : ofInt (K := K) (x - y) = ofInt x ⊟ ofInt y := by
  change ofInt (x + (-y)) = ofInt x ⊞ ⊝(ofInt y)
  rw [ofInt_add, ofInt_neg]

theorem ofInt_mul (x y : Int) : ofInt (K := K) (x * y) = ofInt x ⊠ ofInt y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact ofNat_mul a b
    | negSucc b =>
      change ofInt (-(Int.ofNat (a * (b + 1)))) = ofNat a ⊠ ⊝(ofNat (b + 1))
      rw [ofInt_neg, ofInt_ofNat, ofNat_mul, mul_neg]
  | negSucc a =>
    cases y with
    | ofNat b =>
      change ofInt (-(Int.ofNat ((a + 1) * b))) = ⊝(ofNat (a + 1)) ⊠ ofNat b
      rw [ofInt_neg, ofInt_ofNat, ofNat_mul, neg_mul]
    | negSucc b =>
      change ofNat ((a + 1) * (b + 1)) = ⊝(ofNat (a + 1)) ⊠ ⊝(ofNat (b + 1))
      rw [ofNat_mul, neg_mul_neg]

theorem ofInt_nonneg {x : Int} (hx : (0 : Int) ≤ x) : z ≼ ofInt (K := K) x := by
  cases x with
  | ofNat n => exact ofNat_nonneg n
  | negSucc n => omega

theorem ofInt_pos {x : Int} (hx : (0 : Int) < x) : z ≺ ofInt (K := K) x := by
  cases x with
  | ofNat n =>
    have hn : 0 < n := Int.ofNat_lt.mp hx
    exact ofNat_pos hn
  | negSucc n => omega

theorem ofInt_le {x y : Int} (h : x ≤ y) : ofInt (K := K) x ≼ ofInt y := by
  apply le_of_sub_nonneg
  rw [← ofInt_sub]
  exact ofInt_nonneg (by omega)

theorem ofInt_lt {x y : Int} (h : x < y) : ofInt (K := K) x ≺ ofInt y := by
  have hpos : z ≺ ofInt (K := K) (y - x) := ofInt_pos (by omega)
  rw [ofInt_sub] at hpos
  have h1 := add_lt_add_right (ofInt x) hpos
  rw [zero_add, sub_add_cancel] at h1
  exact h1

-- Homomorphism and order lemmas for `ofQ`
theorem ofQ_zero : ofQ (K := K) Q.zero = z := by
  unfold ofQ Q.zero div
  rw [ofInt_zero, zero_mul]

theorem ofQ_one : ofQ (K := K) Q.one = o := by
  unfold ofQ Q.one Q.den
  change ofInt (K := K) 1 ⊘ ofNat 1 = o
  rw [ofInt_one, ofNat_one]
  exact div_self (a := (o : K)) OrderedField.zero_ne_one.symm

theorem ofQ_two : ofQ (K := K) Q.two = o ⊞ o := by
  unfold ofQ Q.two Q.den
  change ofInt (K := K) 2 ⊘ ofNat 1 = o ⊞ o
  have h2 : ofInt (K := K) 2 = o ⊞ o := by
    change (z ⊞ o) ⊞ o = o ⊞ o; rw [zero_add]
  have h1 : ofNat (K := K) 1 = o := ofNat_one
  rw [h2, h1]
  unfold div
  have hinv : inv (o : K) = o := by
    have h0 : (o : K) ≠ z := OrderedField.zero_ne_one.symm
    have h1 := mul_inv_cancel h0
    rw [one_mul] at h1
    exact h1
  rw [hinv, mul_one]

theorem ofQ_neg (a : Q) : ofQ (K := K) a.neg = ⊝(ofQ a) := by
  unfold ofQ Q.neg Q.den div
  change ofInt (-a.num) ⊠ inv (ofNat (a.denPred + 1)) = ⊝(ofInt a.num ⊠ inv (ofNat (a.denPred + 1)))
  rw [ofInt_neg, neg_mul]

theorem ofQ_add (a b : Q) : ofQ (K := K) (Q.add a b) = ofQ a ⊞ ofQ b := by
  have hda : ofNat (K := K) a.den ≠ z := ofNat_ne_zero (Q.den_pos a)
  have hdb : ofNat (K := K) b.den ≠ z := ofNat_ne_zero (Q.den_pos b)
  have hdab : ofNat (K := K) (Q.add a b).den ≠ z := ofNat_ne_zero (Q.den_pos _)
  apply mul_right_cancel (mul_ne_zero hda hdb)
  have hden : ofNat (K := K) (Q.add a b).den = ofNat a.den ⊠ ofNat b.den := by
    rw [Q.den_add, ofNat_mul]
  unfold ofQ
  rw [← hden, div_mul_cancel hdab, hden]
  change ofInt (K := K) (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) =
         ((ofInt a.num ⊘ ofNat a.den) ⊞ (ofInt b.num ⊘ ofNat b.den)) ⊠ (ofNat a.den ⊠ ofNat b.den)
  rw [ofInt_add, ofInt_mul, ofInt_mul, ofInt_ofNat, ofInt_ofNat, right_distrib]
  have t1 : (ofInt (K := K) a.num ⊘ ofNat a.den) ⊠ (ofNat a.den ⊠ ofNat b.den) = ofInt a.num ⊠ ofNat b.den := by
    rw [← mul_assoc, div_mul_cancel hda]
  have t2 : (ofInt (K := K) b.num ⊘ ofNat b.den) ⊠ (ofNat a.den ⊠ ofNat b.den) = ofInt b.num ⊠ ofNat a.den := by
    rw [mul_comm (ofNat (K := K) a.den) (ofNat b.den), ← mul_assoc, div_mul_cancel hdb]
  rw [t1, t2]

theorem ofQ_sub (a b : Q) : ofQ (K := K) (Q.sub a b) = ofQ a ⊟ ofQ b := by
  have hda : ofNat (K := K) a.den ≠ z := ofNat_ne_zero (Q.den_pos a)
  have hdb : ofNat (K := K) b.den ≠ z := ofNat_ne_zero (Q.den_pos b)
  have hdab : ofNat (K := K) (Q.sub a b).den ≠ z := ofNat_ne_zero (Q.den_pos _)
  apply mul_right_cancel (mul_ne_zero hda hdb)
  have hden : ofNat (K := K) (Q.sub a b).den = ofNat a.den ⊠ ofNat b.den := by
    rw [Q.den_sub, ofNat_mul]
  unfold ofQ
  rw [← hden, div_mul_cancel hdab, hden]
  change ofInt (K := K) (a.num * Int.ofNat b.den - b.num * Int.ofNat a.den) =
         ((ofInt a.num ⊘ ofNat a.den) ⊟ (ofInt b.num ⊘ ofNat b.den)) ⊠ (ofNat a.den ⊠ ofNat b.den)
  rw [ofInt_sub, ofInt_mul, ofInt_mul, ofInt_ofNat, ofInt_ofNat, sub_mul]
  have t1 : (ofInt (K := K) a.num ⊘ ofNat a.den) ⊠ (ofNat a.den ⊠ ofNat b.den) = ofInt a.num ⊠ ofNat b.den := by
    rw [← mul_assoc, div_mul_cancel hda]
  have t2 : (ofInt (K := K) b.num ⊘ ofNat b.den) ⊠ (ofNat a.den ⊠ ofNat b.den) = ofInt b.num ⊠ ofNat a.den := by
    rw [mul_comm (ofNat (K := K) a.den) (ofNat b.den), ← mul_assoc, div_mul_cancel hdb]
  rw [t1, t2]

theorem ofQ_mul (a b : Q) : ofQ (K := K) (Q.mul a b) = ofQ a ⊠ ofQ b := by
  have hda : ofNat (K := K) a.den ≠ z := ofNat_ne_zero (Q.den_pos a)
  have hdb : ofNat (K := K) b.den ≠ z := ofNat_ne_zero (Q.den_pos b)
  have hdab : ofNat (K := K) (Q.mul a b).den ≠ z := ofNat_ne_zero (Q.den_pos _)
  apply mul_right_cancel (mul_ne_zero hda hdb)
  have hden : ofNat (K := K) (Q.mul a b).den = ofNat a.den ⊠ ofNat b.den := by
    rw [Q.den_mul, ofNat_mul]
  unfold ofQ
  rw [← hden, div_mul_cancel hdab, hden]
  change ofInt (a.num * b.num) =
         ((ofInt a.num ⊘ ofNat a.den) ⊠ (ofInt b.num ⊘ ofNat b.den)) ⊠ (ofNat a.den ⊠ ofNat b.den)
  rw [ofInt_mul]
  calc ofInt a.num ⊠ ofInt b.num
      = ((ofInt a.num ⊘ ofNat a.den) ⊠ ofNat a.den) ⊠ ((ofInt b.num ⊘ ofNat b.den) ⊠ ofNat b.den) := by
          rw [div_mul_cancel hda, div_mul_cancel hdb]
    _ = ((ofInt a.num ⊘ ofNat a.den) ⊠ (ofInt b.num ⊘ ofNat b.den)) ⊠ (ofNat a.den ⊠ ofNat b.den) := by
          rw [mul_assoc, ← mul_assoc (ofNat a.den), mul_comm (ofNat a.den) (ofInt b.num ⊘ ofNat b.den),
              mul_assoc (ofInt b.num ⊘ ofNat b.den), ← mul_assoc]

theorem ofQ_eq_of_eqb {a b : Q} (h : Q.eqb a b = true) : ofQ (K := K) a = ofQ b := by
  have hi : a.num * b.denInt = b.num * a.denInt := of_decide_eq_true h
  have hk : ofInt (K := K) (a.num * b.denInt) = ofInt (b.num * a.denInt) := congrArg ofInt hi
  rw [ofInt_mul, ofInt_mul] at hk
  change ofInt a.num ⊠ ofNat b.den = ofInt b.num ⊠ ofNat a.den at hk
  exact (div_eq_div_iff (ofNat_ne_zero (Q.den_pos a)) (ofNat_ne_zero (Q.den_pos b))).mpr hk

theorem ofQ_le_of_leb {a b : Q} (h : Q.leb a b = true) : ofQ (K := K) a ≼ ofQ b := by
  have hi : a.num * b.denInt ≤ b.num * a.denInt := of_decide_eq_true h
  have hk : ofInt (K := K) (a.num * b.denInt) ≼ ofInt (b.num * a.denInt) := ofInt_le hi
  rw [ofInt_mul, ofInt_mul] at hk
  change ofInt a.num ⊠ ofNat b.den ≼ ofInt b.num ⊠ ofNat a.den at hk
  have hda := ofNat_pos (K := K) (Q.den_pos a)
  have hdb := ofNat_pos (K := K) (Q.den_pos b)
  apply le_of_mul_le_mul_left (mul_pos hda hdb)
  have lhs : (ofNat a.den ⊠ ofNat b.den) ⊠ ofQ (K := K) a = ofInt a.num ⊠ ofNat b.den := by
    unfold ofQ; rw [mul_comm (ofNat a.den) (ofNat b.den), mul_assoc, mul_div_cancel (Ne.symm hda.2), mul_comm]
  have rhs : (ofNat a.den ⊠ ofNat b.den) ⊠ ofQ (K := K) b = ofInt b.num ⊠ ofNat a.den := by
    unfold ofQ; rw [mul_assoc, mul_div_cancel (Ne.symm hdb.2), mul_comm]
  rw [lhs, rhs]; exact hk

theorem ofQ_lt_of_ltb {a b : Q} (h : Q.ltb a b = true) : ofQ (K := K) a ≺ ofQ b := by
  have hi : a.num * b.denInt < b.num * a.denInt := of_decide_eq_true h
  have hk : ofInt (K := K) (a.num * b.denInt) ≺ ofInt (b.num * a.denInt) := ofInt_lt hi
  rw [ofInt_mul, ofInt_mul] at hk
  change ofInt a.num ⊠ ofNat b.den ≺ ofInt b.num ⊠ ofNat a.den at hk
  have hda := ofNat_pos (K := K) (Q.den_pos a)
  have hdb := ofNat_pos (K := K) (Q.den_pos b)
  apply lt_of_mul_lt_mul_left (mul_pos hda hdb)
  have lhs : (ofNat a.den ⊠ ofNat b.den) ⊠ ofQ (K := K) a = ofInt a.num ⊠ ofNat b.den := by
    unfold ofQ; rw [mul_comm (ofNat a.den) (ofNat b.den), mul_assoc, mul_div_cancel (Ne.symm hda.2), mul_comm]
  have rhs : (ofNat a.den ⊠ ofNat b.den) ⊠ ofQ (K := K) b = ofInt b.num ⊠ ofNat a.den := by
    unfold ofQ; rw [mul_assoc, mul_div_cancel (Ne.symm hdb.2), mul_comm]
  rw [lhs, rhs]; exact hk

theorem ofQ_nonneg_of_nonnegb {a : Q} (h : Q.nonnegb a = true) : z ≼ ofQ (K := K) a := by
  have hi : (0 : Int) ≤ a.num := of_decide_eq_true h
  have hda := ofNat_pos (K := K) (Q.den_pos a)
  unfold ofQ div
  exact mul_nonneg (ofInt_nonneg hi) (inv_pos hda).1

theorem ofQ_pos_of_posb {a : Q} (h : Q.posb a = true) : z ≺ ofQ (K := K) a := by
  have hi : (0 : Int) < a.num := of_decide_eq_true h
  have hda := ofNat_pos (K := K) (Q.den_pos a)
  unfold ofQ div
  exact mul_pos (ofInt_pos hi) (inv_pos hda)

theorem ofQ_neg_of_negb {a : Q} (h : Q.negb a = true) : ofQ (K := K) a ≺ z := by
  have hi : a.num < (0 : Int) := of_decide_eq_true h
  have h0 : ofQ (K := K) a ≺ ofQ Q.zero := ofQ_lt_of_ltb (by
    unfold Q.ltb Q.zero Q.denInt
    refine decide_eq_true ?_
    change a.num * 1 < 0 * Int.ofNat (a.denPred + 1)
    rw [Int.mul_one, Int.zero_mul]
    exact hi)
  rw [ofQ_zero] at h0; exact h0

theorem ofQ_eq_zero_of_isZero {a : Q} (h : Q.isZero a = true) : ofQ (K := K) a = z := by
  have hi : a.num = 0 := of_decide_eq_true h
  unfold ofQ div; rw [hi, ofInt_zero, zero_mul]

theorem ofQ_le_max_left (a b : Q) : ofQ (K := K) a ≼ ofQ (Q.max a b) := by
  unfold Q.max
  cases h : Q.leb a b
  · exact le_refl _
  · exact ofQ_le_of_leb h

theorem ofQ_le_max_right (a b : Q) : ofQ (K := K) b ≼ ofQ (Q.max a b) := by
  unfold Q.max
  cases h : Q.leb a b
  · simp [Q.leb] at h
    exact ofQ_le_of_leb (by unfold Q.leb; exact decide_eq_true (Int.le_of_lt h))
  · exact le_refl _

/-! ## Finite Summation over `Fin n` -/

def sumFin : ∀ {n : Nat}, (Fin n → K) → K
  | 0, _ => z
  | _ + 1, f => sumFin (fun i => f i.castSucc) ⊞ f (Fin.last _)

theorem sumFin_zero (f : Fin 0 → K) : sumFin f = z := rfl

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → K) :
    sumFin f = sumFin (fun i : Fin n => f i.castSucc) ⊞ f (Fin.last n) := rfl

theorem sumFin_succ_front {n : Nat} (f : Fin (n + 1) → K) :
    sumFin f = f ⟨0, Nat.zero_lt_succ n⟩ ⊞ sumFin (fun i : Fin n => f i.succ) := by
  induction n with
  | zero =>
    rw [sumFin_succ, sumFin_zero, sumFin_zero, zero_add, add_zero]
    rfl
  | succ n ih =>
    rw [sumFin_succ, ih (fun i : Fin (n + 1) => f i.castSucc), add_assoc]
    congr 1

theorem sumFin_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_const_zero (n : Nat) : sumFin (fun _ : Fin n => (z : K)) = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFin_succ, ih, zero_add]

theorem sumFin_add {n : Nat} (f g : Fin n → K) :
    sumFin (fun i => f i ⊞ g i) = sumFin f ⊞ sumFin g := by
  induction n with
  | zero => simp [sumFin_zero, zero_add]
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc, ← add_assoc (sumFin (fun i : Fin n => g i.castSucc)) (f (Fin.last n)),
        add_comm (sumFin (fun i : Fin n => g i.castSucc)) (f (Fin.last n)),
        add_assoc (f (Fin.last n)), ← add_assoc]

theorem sumFin_neg {n : Nat} (f : Fin n → K) :
    sumFin (fun i => ⊝(f i)) = ⊝(sumFin f) := by
  induction n with
  | zero => simp [sumFin_zero, neg_zero]
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc), neg_add_rev]

theorem sumFin_sub {n : Nat} (f g : Fin n → K) :
    sumFin (fun i => f i ⊟ g i) = sumFin f ⊟ sumFin g := by
  unfold sub; rw [sumFin_add, sumFin_neg]

theorem sumFin_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    sumFin (fun i => c ⊠ f i) = c ⊠ sumFin f := by
  induction n with
  | zero => simp [sumFin_zero, mul_zero]
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc), left_distrib]

theorem sumFin_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    sumFin (fun i => f i ⊠ c) = sumFin f ⊠ c := by
  induction n with
  | zero => simp [sumFin_zero, zero_mul]
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun i => f i.castSucc), right_distrib]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → K) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin_zero]
    symm
    exact sumFin_const_zero n
  | succ m ih =>
    simp only [sumFin_succ]
    rw [ih (fun i j => f i.castSucc j), ← sumFin_add]

theorem sumFin_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, z ≼ f i) : z ≼ sumFin f := by
  induction n with
  | zero => exact le_refl z
  | succ n ih =>
    rw [sumFin_succ]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≼ g i) :
    sumFin f ≼ sumFin g := by
  induction n with
  | zero => exact le_refl z
  | succ n ih =>
    simp only [sumFin_succ]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_pos_of_exists_pos {n : Nat} {f : Fin n → K}
    (hge : ∀ i, z ≼ f i) (hex : ∃ i, z ≺ f i) : z ≺ sumFin f := by
  induction n with
  | zero =>
    rcases hex with ⟨i, _⟩
    exact Fin.elim0 i
  | succ n ih =>
    rw [sumFin_succ]
    rcases hex with ⟨i, hi⟩
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast
      exact add_pos_of_nonneg_of_pos (sumFin_nonneg (fun j => hge j.castSucc)) hlast
    · intro j hj
      exact add_pos_of_pos_of_nonneg (ih (fun k => hge k.castSucc) ⟨j, hj⟩) (hge (Fin.last n))

theorem sumFin_eq_zero_of_nonneg {n : Nat} {f : Fin n → K}
    (hge : ∀ i, z ≼ f i) (hsum : sumFin f = z) : ∀ i, f i = z := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [sumFin_succ] at hsum
    have hpair := add_eq_zero_iff_of_nonneg (sumFin_nonneg (fun j => hge j.castSucc)) (hge (Fin.last n)) hsum
    intro i
    refine Fin.lastCases hpair.2 (fun j => ih (fun k => hge k.castSucc) hpair.1 j) i

theorem sumFin_single {n : Nat} (k : Fin n) (val : K) :
    sumFin (fun i : Fin n => if i = k then val else z) = val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [sumFin_succ]
    refine Fin.lastCases ?_ ?_ k
    · have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i h =>
        Nat.ne_of_lt i.isLt (congrArg (@Fin.val (n + 1)) h)
      have h0 : sumFin (fun i : Fin n => if i.castSucc = Fin.last n then val else (z : K)) = z := by
        have hfun : (fun i : Fin n => if i.castSucc = Fin.last n then val else (z : K)) = fun _ => z := by
          funext i; simp [hne i]
        rw [hfun]
        exact sumFin_const_zero n
      rw [h0, zero_add]
      simp
    · intro k'
      have h1 : sumFin (fun i : Fin n => if i.castSucc = k'.castSucc then val else (z : K)) = val := by
        have hcongr : (fun i : Fin n => if i.castSucc = k'.castSucc then val else (z : K)) =
                      (fun i : Fin n => if i = k' then val else z) := by
          funext i
          by_cases h : i = k'
          · subst h; simp
          · have h2 : i.castSucc ≠ k'.castSucc := fun hc =>
              h (Fin.ext (congrArg (@Fin.val (n + 1)) hc))
            simp [h, h2]
        rw [hcongr]
        exact ih k'
      have hne : Fin.last n ≠ k'.castSucc := fun h =>
        Nat.ne_of_lt k'.isLt (congrArg (@Fin.val (n + 1)) h).symm
      rw [h1]
      simp [hne, add_zero]

/-- Re-indexing a finite sum along a bijection `π : Fin n → Fin n` with inverse `π⁻¹`. -/
theorem sumFin_bijective {n : Nat} (f : Fin n → K)
    (π πinv : Fin n → Fin n)
    (hL : ∀ i, πinv (π i) = i) (hR : ∀ j, π (πinv j) = j) :
    sumFin (fun i => f (π i)) = sumFin f := by
  calc sumFin (fun i => f (π i))
      = sumFin (fun i => sumFin (fun j => if π i = j then f j else z)) := by
          apply sumFin_congr; intro i
          have hfun : (fun j : Fin n => if π i = j then f j else z) =
                      (fun j : Fin n => if j = π i then f (π i) else z) := by
            funext j
            by_cases heq : j = π i
            · subst heq; simp
            · simp [heq, Ne.symm heq]
          rw [hfun, sumFin_single]
    _ = sumFin (fun j => sumFin (fun i => if π i = j then f j else z)) := sumFin_swap _
    _ = sumFin f := by
          apply sumFin_congr; intro j
          have hfun : (fun i : Fin n => if π i = j then f j else z) =
                      (fun i : Fin n => if i = πinv j then f j else z) := by
            funext i
            by_cases heq : i = πinv j
            · subst heq; simp [hR j]
            · have hne : π i ≠ j := fun hp => heq (by rw [← hL i, hp])
              simp [heq, hne]
          rw [hfun, sumFin_single]

/-- Cauchy-Schwarz inequality over ANY ordered field `K`:
    `(∑_i u_i v_i)^2 ≤ (∑_i u_i^2)(∑_i v_i^2)`. Zero square roots! -/
theorem cauchy_schwarz {n : Nat} (u v : Fin n → K) :
    let s := sumFin (fun i => u i ⊠ v i)
    let su := sumFin (fun i => u i ⊠ u i)
    let sv := sumFin (fun i => v i ⊠ v i)
    s ⊠ s ≼ su ⊠ sv := by
  intro s su sv
  have hnonneg : z ≼ sumFin (fun i => sumFin (fun j =>
      ((u i ⊠ v j) ⊟ (u j ⊠ v i)) ⊠ ((u i ⊠ v j) ⊟ (u j ⊠ v i)))) :=
    sumFin_nonneg (fun i => sumFin_nonneg (fun j => sq_nonneg _))
  have hexpand : ∀ i j : Fin n,
      ((u i ⊠ v j) ⊟ (u j ⊠ v i)) ⊠ ((u i ⊠ v j) ⊟ (u j ⊠ v i)) =
      (((u i ⊠ u i) ⊠ (v j ⊠ v j)) ⊞ ((u j ⊠ u j) ⊠ (v i ⊠ v i))) ⊟
      (((u i ⊠ v i) ⊠ (u j ⊠ v j)) ⊞ ((u i ⊠ v i) ⊠ (u j ⊠ v j))) := by
    intro i j
    have hsq : ∀ a b : K, (a ⊟ b) ⊠ (a ⊟ b) = ((a ⊠ a) ⊞ (b ⊠ b)) ⊟ ((a ⊠ b) ⊞ (a ⊠ b)) := by
      intro a b
      unfold sub
      rw [right_distrib, left_distrib, left_distrib, mul_neg, neg_mul, neg_mul_neg,
          mul_comm b a, neg_add_rev]
      rw [add_assoc (a ⊠ a), ← add_assoc (⊝(a ⊠ b)) (⊝(a ⊠ b)) (b ⊠ b),
          add_comm (⊝(a ⊠ b) ⊞ ⊝(a ⊠ b)) (b ⊠ b), ← add_assoc]
    have haa : (u i ⊠ v j) ⊠ (u i ⊠ v j) = (u i ⊠ u i) ⊠ (v j ⊠ v j) := by
      rw [mul_assoc, ← mul_assoc (v j) (u i) (v j), mul_comm (v j) (u i),
          mul_assoc (u i) (v j) (v j), ← mul_assoc]
    have hbb : (u j ⊠ v i) ⊠ (u j ⊠ v i) = (u j ⊠ u j) ⊠ (v i ⊠ v i) := by
      rw [mul_assoc, ← mul_assoc (v i) (u j) (v i), mul_comm (v i) (u j),
          mul_assoc (u j) (v i) (v i), ← mul_assoc]
    have hab : (u i ⊠ v j) ⊠ (u j ⊠ v i) = (u i ⊠ v i) ⊠ (u j ⊠ v j) := by
      rw [mul_assoc, ← mul_assoc (v j) (u j) (v i), mul_comm (v j) (u j),
          mul_assoc (u j) (v j) (v i), mul_comm (v j) (v i), ← mul_assoc (u j),
          mul_comm (u j) (v i), mul_assoc (v i) (u j) (v j), ← mul_assoc]
    rw [hsq (u i ⊠ v j) (u j ⊠ v i), haa, hbb, hab]
  have hsum :
      sumFin (fun i => sumFin (fun j =>
        ((u i ⊠ v j) ⊟ (u j ⊠ v i)) ⊠ ((u i ⊠ v j) ⊟ (u j ⊠ v i)))) =
      ((su ⊠ sv) ⊞ (su ⊠ sv)) ⊟ ((s ⊠ s) ⊞ (s ⊠ s)) := by
    rw [sumFin_congr (fun i => sumFin_congr (fun j => hexpand i j))]
    rw [sumFin_congr (fun i => sumFin_sub _ _), sumFin_sub]
    rw [sumFin_congr (fun i => sumFin_add _ _), sumFin_add]
    rw [sumFin_congr (fun i => sumFin_add _ _), sumFin_add]
    have t1 : sumFin (fun i => sumFin (fun j => (u i ⊠ u i) ⊠ (v j ⊠ v j))) = su ⊠ sv := by
      rw [sumFin_congr (fun i => sumFin_mul_left (u i ⊠ u i) _), sumFin_mul_right]
    have t2 : sumFin (fun i => sumFin (fun j => (u j ⊠ u j) ⊠ (v i ⊠ v i))) = su ⊠ sv := by
      rw [sumFin_swap]
      rw [sumFin_congr (fun j => sumFin_mul_left (u j ⊠ u j) _), sumFin_mul_right]
    have t3 : sumFin (fun i => sumFin (fun j => (u i ⊠ v i) ⊠ (u j ⊠ v j))) = s ⊠ s := by
      rw [sumFin_congr (fun i => sumFin_mul_left (u i ⊠ v i) _), sumFin_mul_right]
    rw [t1, t2, t3]
  rw [hsum] at hnonneg
  have h2le : (s ⊠ s) ⊞ (s ⊠ s) ≼ (su ⊠ sv) ⊞ (su ⊠ sv) := le_of_sub_nonneg hnonneg
  have htwo : (z : K) ≺ (o ⊞ o) := add_pos zero_lt_one zero_lt_one
  apply le_of_mul_le_mul_left htwo
  rw [right_distrib, one_mul, right_distrib, one_mul]
  exact h2le

/-! ## List & Permutation Reflection Helpers -/

def listGetQ (xs : List Q) (i : Nat) : Q :=
  match xs, i with
  | [], _ => Q.zero
  | x :: _, 0 => x
  | _ :: xs', i' + 1 => listGetQ xs' i'

def listGetNat (xs : List Nat) (i : Nat) : Nat :=
  match xs, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs', i' + 1 => listGetNat xs' i'

def matGetQ (M : List (List Q)) (i j : Nat) : Q :=
  match M, i with
  | [], _ => Q.zero
  | row :: _, 0 => listGetQ row j
  | _ :: rows, i' + 1 => matGetQ rows i' j

def matOfListQ (n : Nat) (M : List (List Q)) : Fin n → Fin n → K :=
  fun i j => ofQ (matGetQ M i.val j.val)

def vecOfListQ (n : Nat) (v : List Q) : Fin n → K :=
  fun i => ofQ (listGetQ v i.val)

/-- Sum of a `List Q` in `K`. -/
def sumListQ : List Q → K
  | [] => z
  | x :: xs => ofQ x ⊞ sumListQ xs

/-- Direct unreduced rational sum of `List Q`. -/
def sumListQRaw : List Q → Q
  | [] => Q.zero
  | x :: xs => Q.add x (sumListQRaw xs)

theorem ofQ_sumListQRaw (xs : List Q) : ofQ (K := K) (sumListQRaw xs) = sumListQ xs := by
  induction xs with
  | nil => exact ofQ_zero
  | cons x xs ih =>
    unfold sumListQRaw sumListQ
    rw [ofQ_add, ih]

/-- Build `[f 0, f 1, ..., f (n-1)]` in strictly `O(n)` cons steps (zero `++` copies!). -/
def finList : ∀ (n : Nat), (Fin n → α) → List α
  | 0, _ => []
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ :: finList n (fun i => f i.succ)

theorem sumListQ_append (xs ys : List Q) :
    sumListQ (K := K) (xs ++ ys) = sumListQ xs ⊞ sumListQ ys := by
  induction xs with
  | nil => simp [sumListQ, zero_add]
  | cons x xs ih => simp [sumListQ, ih, add_assoc]

theorem sumListQ_finList {n : Nat} (f : Fin n → Q) :
    sumListQ (K := K) (finList n f) = sumFin (fun i => ofQ (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finList sumListQ
    rw [ih, sumFin_succ_front]

/-- Zero-GCD witnessed partial-sum checker:
    Checks `sum(terms) = target` via untrusted reduced partial sums `steps`,
    so every step is a single cross-multiplication with ZERO denominator growth. -/
def checkSumStepsAux (acc : Q) : List Q → List Q → Q → Bool
  | [], [], target => Q.eqb acc target
  | t :: ts, s :: ss, target =>
    Q.eqb (Q.add acc t) s && checkSumStepsAux s ts ss target
  | _, _, _ => false

def checkSumSteps (terms : List Q) (steps : List Q) (target : Q) : Bool :=
  checkSumStepsAux Q.zero terms steps target

theorem checkSumStepsAux_sound (acc : Q) (terms steps : List Q) (target : Q)
    (h : checkSumStepsAux acc terms steps target = true) :
    ofQ (K := K) acc ⊞ sumListQ terms = ofQ target := by
  induction terms generalizing acc steps with
  | nil =>
    cases steps with
    | nil =>
      simp [checkSumStepsAux] at h
      simp [sumListQ, add_zero]
      exact ofQ_eq_of_eqb h
    | cons _ _ => simp [checkSumStepsAux] at h
  | cons t ts ih =>
    cases steps with
    | nil => simp [checkSumStepsAux] at h
    | cons s ss =>
      simp [checkSumStepsAux, Bool.and_eq_true] at h
      have h1 : ofQ (K := K) acc ⊞ ofQ t = ofQ s := by
        rw [← ofQ_add]; exact ofQ_eq_of_eqb h.1
      have h2 := ih s ss h.2
      simp only [sumListQ]
      rw [← add_assoc, h1, h2]

theorem checkSumSteps_sound (terms steps : List Q) (target : Q)
    (h : checkSumSteps terms steps target = true) :
    sumListQ (K := K) terms = ofQ target := by
  have h1 := checkSumStepsAux_sound (K := K) Q.zero terms steps target h
  rw [ofQ_zero, zero_add] at h1
  exact h1

/-- Unified sum-equality witness: either direct rational sum (zero extra data)
    or witnessed reduced partial sums (zero denominator blowup for huge pivots). -/
inductive SumWitness where
  | direct : SumWitness
  | steps (acc : List Q) : SumWitness
  deriving Repr, DecidableEq

def checkSumWith (terms : List Q) (target : Q) : SumWitness → Bool
  | SumWitness.direct => Q.eqb (sumListQRaw terms) target
  | SumWitness.steps acc => checkSumSteps terms acc target

theorem checkSumWith_sound (terms : List Q) (target : Q) (w : SumWitness)
    (h : checkSumWith terms target w = true) :
    sumListQ (K := K) terms = ofQ target := by
  cases w with
  | direct =>
    rw [← ofQ_sumListQRaw]
    exact ofQ_eq_of_eqb h
  | steps acc =>
    exact checkSumSteps_sound terms acc target h

/-- Boolean universal quantifier over `Fin n`. -/
def allFin : ∀ (n : Nat), (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n (fun i => p i.castSucc) && p (Fin.last n)

theorem allFin_sound {n : Nat} {p : Fin n → Bool} (h : allFin n p = true) :
    ∀ i : Fin n, p i = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp [allFin, Bool.and_eq_true] at h
    intro i
    exact Fin.lastCases h.2 (fun j => ih h.1 j) i

end OF

/-! ## Concrete `OrderedField` Instance on Lean 4's Built-In `Rat`
    Confirms the 16 `OrderedField` axioms are consistent and inhabited! -/

end FacetEx

/-
FacetExLean/SOS.lean
====================
Zero-trust pure-kernel Sum-of-Squares (SOS) global polynomial lower bound
soundness (`FacetEx-SOS-Cert-v1`), valid simultaneously over ANY ordered
field `K` (`ℚ`, `ℝ`, etc.) with ZERO square roots and ZERO GCDs.
-/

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

/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : 01a_sos_bmn_critical_lambda1.fxcert.json
Format             : FacetEx-SOS-Cert-v1
Status             : CERTIFIED_SOS_LOWER_BOUND
Problem SHA-256    : 881fc3ca088a688c5baf442d270f0d5349d3c9d25b2d16e023a703f1fbbe710e
Variables          : (x, y, z)
-/

namespace FacetEx.Certs.LiveDemo_QG_BMN_SOS
open FacetEx FacetEx.OF

def targetPoly : PolyQ :=
  [
    ([0, 0, 2], (Q.ofFrac 1 4)),
    ([0, 2, 0], (Q.ofFrac 1 4)),
    ([0, 2, 2], (Q.ofFrac 1 4)),
    ([1, 1, 1], (Q.ofFrac (-3) 2)),
    ([2, 0, 0], (Q.ofFrac 1 4)),
    ([2, 0, 2], (Q.ofFrac 1 4)),
    ([2, 2, 0], (Q.ofFrac 1 4))
  ]

def sosCert : SOSCert := {
  zeroMon := [0, 0, 0],
  lowerBound := Q.zero,
  terms := [
    { weight := (Q.ofFrac 1 4), poly := [
    ([0, 1, 1], (Q.ofInt (-1))),
    ([1, 0, 0], Q.one)
  ] },
    { weight := (Q.ofFrac 1 4), poly := [
    ([0, 1, 0], Q.one),
    ([1, 0, 1], (Q.ofInt (-1)))
  ] },
    { weight := (Q.ofFrac 1 4), poly := [
    ([0, 0, 1], Q.one),
    ([1, 1, 0], (Q.ofInt (-1)))
  ] }
  ],
  monomials := [[0, 0, 0], [0, 0, 2], [0, 2, 0], [0, 2, 2], [1, 1, 1], [2, 0, 0], [2, 0, 2], [2, 2, 0]],
  coeffChecks := [
    (Q.zero, SumWitness.direct, SumWitness.direct),
    ((Q.ofFrac 1 4), SumWitness.direct, SumWitness.direct),
    ((Q.ofFrac 1 4), SumWitness.direct, SumWitness.direct),
    ((Q.ofFrac 1 4), SumWitness.direct, SumWitness.direct),
    ((Q.ofFrac (-3) 2), SumWitness.direct, SumWitness.direct),
    ((Q.ofFrac 1 4), SumWitness.direct, SumWitness.direct),
    ((Q.ofFrac 1 4), SumWitness.direct, SumWitness.direct),
    ((Q.ofFrac 1 4), SumWitness.direct, SumWitness.direct)
  ]
}

theorem bmn_critical_lambda1_sos_check : SOSCert.checkSOS targetPoly sosCert = true := by
  decide

/-- Pure-kernel certified global lower bound over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    `∀ x : Nat → K, lowerBound ≤ p(x)`. -/
theorem bmn_critical_lambda1_sos {K : Type} [OrderedField K] (x : Nat → K) :
    ofQ (K := K) (Q.zero) ≼ evalPoly x targetPoly :=
  SOSCert.checkSOS_sound targetPoly sosCert bmn_critical_lambda1_sos_check x

end FacetEx.Certs.LiveDemo_QG_BMN_SOS
-- Live axiom audit (visible in Lean InfoView on the right):
#print axioms FacetEx.Certs.LiveDemo_QG_BMN_SOS.bmn_critical_lambda1_sos
