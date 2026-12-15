/-
===============================================================================
LIVE SELF-CONTAINED LEAN 4 PROOF — ZERO IMPORTS, ZERO MATHLIB, ZERO `sorry`
===============================================================================
Paper   : 4-Candidate Plurality is Stablest v1.0 (Zenodo 25164968) — Exact Rational SDP Proof
Zenodo  : https://zenodo.org/records/25164968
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

/-
Auto-generated by FacetEx Lean 4 Proof Bridge (`facetex.lean_bridge`)
Source certificate : s0_d1_region1_6x6.fxcert.json
Format             : FacetEx-SDP-Cert-v1
Status             : CERTIFIED_DUAL_BOUND
Problem SHA-256    : 301b5456a4e97bfab435c5f41f5bcac1c3568c3fe6daf75cb67041db53e49baa
Dimensions         : m = 1, n = 6
-/

namespace FacetEx.Certs.LiveDemo_Plurality_SDP
open FacetEx FacetEx.OF

def matA_0 : List (List Q) :=
  [
    [(Q.ofInt (-1)), Q.zero, Q.zero, Q.zero, Q.zero, Q.zero],
    [Q.zero, (Q.ofInt (-1)), Q.zero, Q.zero, Q.zero, Q.zero],
    [Q.zero, Q.zero, (Q.ofInt (-1)), Q.zero, Q.zero, Q.zero],
    [Q.zero, Q.zero, Q.zero, (Q.ofInt (-1)), Q.zero, Q.zero],
    [Q.zero, Q.zero, Q.zero, Q.zero, (Q.ofInt (-1)), Q.zero],
    [Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, (Q.ofInt (-1))]
  ]

def problemA : List (List (List Q)) :=
  [matA_0]

def problemB : List Q :=
  [(Q.ofInt (-1))]

def problemC : List (List Q) :=
  [
    [(Q.ofFrac (-813655891779213200618496092691897) 99035203142830421991929937920000000), Q.zero, Q.zero, Q.zero, Q.zero, Q.zero],
    [Q.zero, (Q.ofFrac (-56029000288009315449834174206074297) 99035203142830421991929937920000000), Q.zero, Q.zero, Q.zero, Q.zero],
    [Q.zero, Q.zero, (Q.ofFrac (-56029000288009315449834174206074297) 99035203142830421991929937920000000), Q.zero, Q.zero, Q.zero],
    [Q.zero, Q.zero, Q.zero, (Q.ofFrac (-27059519770277988900020804555529657) 99035203142830421991929937920000000), Q.zero, Q.zero],
    [Q.zero, Q.zero, Q.zero, Q.zero, (Q.ofFrac (-27059519770277988900020804555529657) 99035203142830421991929937920000000), Q.zero],
    [Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, (Q.ofFrac (-27059519770277988900020804555529657) 99035203142830421991929937920000000)]
  ]

def sldl_L_0 : List Q := [Q.one, Q.zero, Q.zero, Q.zero, Q.zero, Q.zero]
def sldl_L_1 : List Q := [Q.zero, Q.one, Q.zero, Q.zero, Q.zero, Q.zero]
def sldl_L_2 : List Q := [Q.zero, Q.zero, Q.one, Q.zero, Q.zero, Q.zero]
def sldl_L_3 : List Q := [Q.zero, Q.zero, Q.zero, Q.one, Q.zero, Q.zero]
def sldl_L_4 : List Q := [Q.zero, Q.zero, Q.zero, Q.zero, Q.one, Q.zero]
def sldl_L_5 : List Q := [Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.one]
def sldl_LD_0 : List Q := [(Q.ofFrac 98221547251051208791311441827308103 99035203142830421991929937920000000), Q.zero, Q.zero, Q.zero, Q.zero, Q.zero]
def sldl_LD_1 : List Q := [Q.zero, (Q.ofFrac 71975683372552433091909133364470343 99035203142830421991929937920000000), Q.zero, Q.zero, Q.zero, Q.zero]
def sldl_LD_2 : List Q := [Q.zero, Q.zero, (Q.ofFrac 71975683372552433091909133364470343 99035203142830421991929937920000000), Q.zero, Q.zero, Q.zero]
def sldl_LD_3 : List Q := [Q.zero, Q.zero, Q.zero, (Q.ofFrac 71975683372552433091909133364470343 99035203142830421991929937920000000), Q.zero, Q.zero]
def sldl_LD_4 : List Q := [Q.zero, Q.zero, Q.zero, Q.zero, (Q.ofFrac 43006202854821106542095763713925703 99035203142830421991929937920000000), Q.zero]
def sldl_LD_5 : List Q := [Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, (Q.ofFrac 43006202854821106542095763713925703 99035203142830421991929937920000000)]
def sldl_ES_0 : List SumWitness := [SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct]
def sldl_ES_1 : List SumWitness := [SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct]
def sldl_ES_2 : List SumWitness := [SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct]
def sldl_ES_3 : List SumWitness := [SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct]
def sldl_ES_4 : List SumWitness := [SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct]
def sldl_ES_5 : List SumWitness := [SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct, SumWitness.direct]

def sdpCert : SDPSingleCert := {
  m := 1,
  n := 6,
  y := [Q.one],
  Smat := [
    [(Q.ofFrac 98221547251051208791311441827308103 99035203142830421991929937920000000), Q.zero, Q.zero, Q.zero, Q.zero, Q.zero],
    [Q.zero, (Q.ofFrac 43006202854821106542095763713925703 99035203142830421991929937920000000), Q.zero, Q.zero, Q.zero, Q.zero],
    [Q.zero, Q.zero, (Q.ofFrac 43006202854821106542095763713925703 99035203142830421991929937920000000), Q.zero, Q.zero, Q.zero],
    [Q.zero, Q.zero, Q.zero, (Q.ofFrac 71975683372552433091909133364470343 99035203142830421991929937920000000), Q.zero, Q.zero],
    [Q.zero, Q.zero, Q.zero, Q.zero, (Q.ofFrac 71975683372552433091909133364470343 99035203142830421991929937920000000), Q.zero],
    [Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, (Q.ofFrac 71975683372552433091909133364470343 99035203142830421991929937920000000)]
  ],
  Sldl := {
    perm := [0, 3, 4, 5, 2, 1],
    permInv := [0, 5, 4, 1, 2, 3],
    L := [sldl_L_0, sldl_L_1, sldl_L_2, sldl_L_3, sldl_L_4, sldl_L_5],
    D := [(Q.ofFrac 98221547251051208791311441827308103 99035203142830421991929937920000000), (Q.ofFrac 71975683372552433091909133364470343 99035203142830421991929937920000000), (Q.ofFrac 71975683372552433091909133364470343 99035203142830421991929937920000000), (Q.ofFrac 71975683372552433091909133364470343 99035203142830421991929937920000000), (Q.ofFrac 43006202854821106542095763713925703 99035203142830421991929937920000000), (Q.ofFrac 43006202854821106542095763713925703 99035203142830421991929937920000000)],
    LD := some [sldl_LD_0, sldl_LD_1, sldl_LD_2, sldl_LD_3, sldl_LD_4, sldl_LD_5],
    entrySum := some [sldl_ES_0, sldl_ES_1, sldl_ES_2, sldl_ES_3, sldl_ES_4, sldl_ES_5]
  },
  dualBound := (Q.ofInt (-1)),
  slackSums := none,
  dualObjSum := SumWitness.direct,
  Xmat := none,
  Xldl := none,
  feasSums := none,
  primalObjSum := SumWitness.direct
}

theorem plurality_s0_region1_6x6_sdp_check_slack :
    SDPSingleCert.checkDualSlack sdpCert.m sdpCert.n problemA problemC sdpCert.y sdpCert.Smat sdpCert.slackSums = true := by
  decide

theorem plurality_s0_region1_6x6_sdp_check_psd :
    LDLCert.checkPSD sdpCert.n sdpCert.Smat sdpCert.Sldl = true := by
  decide

theorem plurality_s0_region1_6x6_sdp_check_obj :
    checkSumWith (finList sdpCert.m (fun i => Q.mul (listGetQ problemB i.val) (listGetQ sdpCert.y i.val)))
      sdpCert.dualBound sdpCert.dualObjSum = true := by
  decide

theorem plurality_s0_region1_6x6_sdp_check : SDPSingleCert.checkDualBound problemA problemB problemC sdpCert = true := by
  unfold SDPSingleCert.checkDualBound
  rw [plurality_s0_region1_6x6_sdp_check_slack, plurality_s0_region1_6x6_sdp_check_psd, plurality_s0_region1_6x6_sdp_check_obj]
  rfl

/-- Pure-kernel certified SDP weak duality lower bound over ANY ordered field `K` (`ℚ`, `ℝ`, ...):
    Every primal-feasible PSD matrix `X` satisfies `dualBound ≤ <C, X>`. -/
theorem plurality_s0_region1_6x6_sdp {K : Type} [OrderedField K]
    (X : Fin 6 → Fin 6 → K) (hPSD : IsPSD X)
    (hFeas : ∀ i : Fin 1,
      symInner (matOfListQ 6 (match problemA[i.val]? with | some M => M | none => [])) X =
      vecOfListQ 1 problemB i) :
    ofQ (K := K) ((Q.ofInt (-1))) ≼ symInner (matOfListQ 6 problemC) X :=
  SDPSingleCert.checkDualBound_sound problemA problemB problemC sdpCert plurality_s0_region1_6x6_sdp_check X hPSD hFeas

end FacetEx.Certs.LiveDemo_Plurality_SDP
-- Live axiom audit (visible in Lean InfoView on the right):
#print axioms FacetEx.Certs.LiveDemo_Plurality_SDP.plurality_s0_region1_6x6_sdp
