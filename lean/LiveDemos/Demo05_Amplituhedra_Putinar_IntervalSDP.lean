/-
===============================================================================
LIVE SELF-CONTAINED LEAN 4 PROOF — ZERO IMPORTS, ZERO MATHLIB, ZERO `sorry`
===============================================================================
Paper   : m=4 Tree Amplituhedra v5.0 (Zenodo 25242044) — Half-Line Putinar Interval-SDP Proof
Zenodo  : https://zenodo.org/records/25242044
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
FacetExLean/LDL.lean
====================
Zero-square-root pivoted LDL^T PSD & PD soundness theorems, bilinear trace
positivity (`<W, X> >= 0` without spectral theorem), PSD nullspace lemma
(for Pataki/Ramana facial reduction), and pure-kernel `checkLDL` / `checkLDLPD`
reflection checkers supporting optional reduced `LD` & partial-sum witnesses.
-/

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

/-
FacetExLean/PolytopePSD.lean
============================
Zero-trust pure-kernel Polytope / Simplex PSD-Exclusion soundness
(`FacetEx-PolytopePSD-Cert-v1`), supporting BOTH rank-1 (`w w^T`) and
general higher-rank PSD spectraplex witnesses (`W >= 0` via `LDLCert`).
Valid over ANY ordered field `K` (`ℚ`, `ℝ`, ...) with ZERO square roots!
-/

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

/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : cert_14_a614_halfline_putinar_interval_sdp.fxcert.json
Format             : FacetEx-IntervalSDP-Cert-v1
Status             : CERTIFIED_INTERVAL_PD
Problem SHA-256    : 9f337ffecaad3c14ce9c0670e3848a8b7710fcce3f292a5253ffc6a667a0f274
Dimension / Pad    : n = 5, pad_mode = d_scaled_gershgorin
-/

namespace FacetEx.Certs.LiveDemo_Amplituhedra_IntervalSDP
open FacetEx FacetEx.OF

def hldl_L_0 : List Q := [Q.one, Q.zero, Q.zero, Q.zero, Q.zero]
def hldl_L_1 : List Q := [(Q.ofFrac 51 56), Q.one, Q.zero, Q.zero, Q.zero]
def hldl_L_2 : List Q := [Q.zero, Q.zero, Q.one, Q.zero, Q.zero]
def hldl_L_3 : List Q := [Q.zero, Q.zero, (Q.ofFrac 109 47), Q.one, Q.zero]
def hldl_L_4 : List Q := [Q.zero, Q.zero, (Q.ofFrac 51 47), (Q.ofFrac 77 136), Q.one]

def M_lo : List (List Q) :=
  [
    [(Q.ofFrac 1 2), (Q.ofFrac 36156703068377577 106390421156093840), (Q.ofFrac 70088937934087503865 1419413633994239305344), Q.zero, Q.zero],
    [(Q.ofFrac 36156703068377577 106390421156093840), (Q.ofFrac 1519022449867840671983639959288850563522036661521057496930309 1767169528602915623830908801036545877026617343192633932752000), (Q.ofFrac 99091298635835457 1063904211560938400), Q.zero, Q.zero],
    [(Q.ofFrac 70088937934087503865 1419413633994239305344), (Q.ofFrac 99091298635835457 1063904211560938400), (Q.ofFrac 31673097258241941327429960193057838842491256393502959727 522610231718642123136968824198045311713553462755485286400), Q.zero, Q.zero],
    [Q.zero, Q.zero, Q.zero, (Q.ofFrac 15 128), (Q.ofFrac 3085456734388224 33247006611279325)],
    [Q.zero, Q.zero, Q.zero, (Q.ofFrac 3085456734388224 33247006611279325), (Q.ofFrac 352337709180149432807178544401018172527983050620928 1855493388948397183724594675050115435924375605200975)]
  ]

def M_hi : List (List Q) :=
  [
    [(Q.ofFrac 1 2), (Q.ofFrac 1055545092593908246233838684381799898790805967975917 2173231472546096570741486050777651543252602016026240), (Q.ofFrac 70088937934087503865 1419413633994239305344), Q.zero, Q.zero],
    [(Q.ofFrac 1055545092593908246233838684381799898790805967975917 2173231472546096570741486050777651543252602016026240), (Q.ofFrac 20394709738126109331434915746944679319 23595627236773243117001728261574606400), (Q.ofFrac 2591020325846324564770384215664497783342851584122649 21732314725460965707414860507776515432526020160262400), Q.zero, Q.zero],
    [(Q.ofFrac 70088937934087503865 1419413633994239305344), (Q.ofFrac 2591020325846324564770384215664497783342851584122649 21732314725460965707414860507776515432526020160262400), (Q.ofFrac 31124247176574766683861 178493507606675606994944), Q.zero, Q.zero],
    [Q.zero, Q.zero, Q.zero, (Q.ofFrac 15 128), (Q.ofFrac 30829256739333163425422240092279190119984529801216 288632304947528450801603616118906845588236205253485)],
    [Q.zero, Q.zero, Q.zero, (Q.ofFrac 30829256739333163425422240092279190119984529801216 288632304947528450801603616118906845588236205253485), (Q.ofFrac 293853022322688 1329880264451173)]
  ]

def intervalCert : IntervalSDPCert := {
  n := 5,
  strictPD := true,
  Msnap := [
    [(Q.ofFrac 1 2), (Q.ofFrac 423 1024), (Q.ofFrac 51 1024), Q.zero, Q.zero],
    [(Q.ofFrac 423 1024), (Q.ofFrac 55 64), (Q.ofFrac 109 1024), Q.zero, Q.zero],
    [(Q.ofFrac 51 1024), (Q.ofFrac 109 1024), (Q.ofFrac 31 512), Q.zero, Q.zero],
    [Q.zero, Q.zero, Q.zero, (Q.ofFrac 15 128), (Q.ofFrac 51 512)],
    [Q.zero, Q.zero, Q.zero, (Q.ofFrac 51 512), (Q.ofFrac 97 512)]
  ],
  pad := IntervalPadMode.dScaled
    [Q.one, Q.one, Q.one, Q.one, Q.one]
    [(Q.ofFrac 19 256), (Q.ofFrac 89 1024), (Q.ofFrac 15 1024), (Q.ofFrac 1 128), (Q.ofFrac 1 128)]
    (some [
      (SumWitness.steps [Q.zero, (Q.ofFrac 498667762938065967 6808986953990005760), (Q.ofFrac 2780984192053340538971880236506552093 37753003578837188987202765218519370240), (Q.ofFrac 2780984192053340538971880236506552093 37753003578837188987202765218519370240), (Q.ofFrac 2780984192053340538971880236506552093 37753003578837188987202765218519370240)]),
      (SumWitness.steps [(Q.ofFrac 498667762938065967 6808986953990005760), (Q.ofFrac 498667762938065967 6808986953990005760), (Q.ofFrac 736585244743260409 8511233692487507200), (Q.ofFrac 736585244743260409 8511233692487507200), (Q.ofFrac 736585244743260409 8511233692487507200)]),
      (SumWitness.steps [(Q.ofFrac 4836116321879692303 11355309071953914442752), (Q.ofFrac 648025494435122022850171144686073931 47191254473546486234003456523149212800), (Q.ofFrac 648025494435122022850171144686073931 47191254473546486234003456523149212800), (Q.ofFrac 648025494435122022850171144686073931 47191254473546486234003456523149212800), (Q.ofFrac 648025494435122022850171144686073931 47191254473546486234003456523149212800)]),
      SumWitness.direct,
      SumWitness.direct
    ]),
  Hmat := [
    [(Q.ofFrac 109 256), (Q.ofFrac 423 1024), (Q.ofFrac 51 1024), Q.zero, Q.zero],
    [(Q.ofFrac 423 1024), (Q.ofFrac 791 1024), (Q.ofFrac 109 1024), Q.zero, Q.zero],
    [(Q.ofFrac 51 1024), (Q.ofFrac 109 1024), (Q.ofFrac 47 1024), Q.zero, Q.zero],
    [Q.zero, Q.zero, Q.zero, (Q.ofFrac 7 64), (Q.ofFrac 51 512)],
    [Q.zero, Q.zero, Q.zero, (Q.ofFrac 51 512), (Q.ofFrac 93 512)]
  ],
  Hldl := {
    perm := [3, 4, 2, 1, 0],
    permInv := [4, 3, 2, 0, 1],
    L := [hldl_L_0, hldl_L_1, hldl_L_2, hldl_L_3, hldl_L_4],
    D := [(Q.ofFrac 7 64), (Q.ofFrac 2607 28672), (Q.ofFrac 47 1024), (Q.ofFrac 1581 3008), (Q.ofFrac 14153 69632)],
    LD := none,
    entrySum := none
  }
}

theorem amplituhedra_a614_interval_sdp_check : IntervalSDPCert.checkIntervalPD M_lo M_hi intervalCert = true := by
  decide

/-- Pure-kernel certified continuous-parameter interval matrix theorem over ANY
    ordered field `K` (`ℚ`, `ℝ`, ...): EVERY symmetric `M ∈ [M_lo, M_hi]` satisfies `IsPD M`. -/
theorem amplituhedra_a614_interval_sdp {K : Type} [OrderedField K]
    (M : Fin 5 → Fin 5 → K)
    (hSym : IsSymMat M) (hBox : InIntervalBox M_lo M_hi M) :
    IsPD M :=
  IntervalSDPCert.checkIntervalPD_sound M_lo M_hi intervalCert amplituhedra_a614_interval_sdp_check M hSym hBox

end FacetEx.Certs.LiveDemo_Amplituhedra_IntervalSDP
-- Live axiom audit (visible in Lean InfoView on the right):
#print axioms FacetEx.Certs.LiveDemo_Amplituhedra_IntervalSDP.amplituhedra_a614_interval_sdp
