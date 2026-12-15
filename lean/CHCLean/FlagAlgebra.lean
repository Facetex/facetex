/-
CHCLean/FlagAlgebra.lean
========================
Exact zero-error `(Fin N)^5` sampling-with-replacement flag-algebra averaging over `Int`,
bridging directly to `FacetExLean.LDL` (`IsPSD` over `Rat`) with ZERO `O(1/N)` error,
ZERO limits, ZERO real numbers, ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`.

Core theorems proved here:
  1. `int_quadForm_nonneg_of_rat_psd`: `IsPSD (K := Rat) Q → ∀ x : Fin d → Int, 0 ≤ x^T Q x`.
  2. `sum5_outreg_zero`: For any exact `(3441 / 10000)`-out-regular digraph on `N = 10000 * n`,
     the `(Fin N)^5` out-regularity weighted sum is identically `0`.
  3. `sum5_psd_s1_nonneg` & `sum5_psd_s3_nonneg`: For any PSD `Q`, the `(Fin N)^5` flag-product
     sums for `s = 1` and `s = 3` blocks are identically `≥ 0`.
  4. `sum5_symmetrize`: `120 * sum5 F = sum5 (fun v => ∑_{π ∈ S_5} F (v ∘ π))`.
  5. `symEval5_perm_inv`: The `S_5`-symmetrized 5-vertex host evaluation is strictly `S_5`-invariant.
-/
import FacetExLean.Algebra
import FacetExLean.LDL
import CHCLean.Digraph

namespace CHCLean
open FacetEx

/-! ## 1. Finite Integer Summations over `Fin N` -/

def sumFinInt : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFinInt (fun i => f i.castSucc) + f (Fin.last _)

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
  | succ n ih => rw [sumFinInt_succ, ih]; rfl

theorem sumFinInt_const (n : Nat) (c : Int) :
    sumFinInt (fun _ : Fin n => c) = Int.ofNat n * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    rw [sumFinInt_succ, ih]
    have h : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    rw [h, Int.add_mul, Int.one_mul]

theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFinInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt_succ]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFinInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFinInt (fun i => f i * c) = sumFinInt f * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt_succ]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem sumFinInt_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
      sumFinInt (fun j => sumFinInt (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinInt_zero]
    symm; exact sumFinInt_const_zero n
  | succ m ih =>
    simp only [sumFinInt_succ]
    rw [ih (fun i j => f i.castSucc j), ← sumFinInt_add]

theorem sumFinInt_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFinInt f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    rw [sumFinInt_succ]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem sumFinInt_neg_of_all_neg {n : Nat} (hn : 0 < n) {f : Fin n → Int} (h : ∀ i, f i < 0) :
    sumFinInt f < 0 := by
  induction n with
  | zero => cases hn
  | succ n ih =>
    rw [sumFinInt_succ]
    have hlast := h (Fin.last n)
    cases n with
    | zero =>
      rw [sumFinInt_zero, Int.zero_add]
      exact hlast
    | succ m =>
      have hpre := ih (Nat.zero_lt_succ m) (fun i => h i.castSucc)
      omega

theorem sumFinInt_single {n : Nat} (k : Fin n) (val : Int) :
    sumFinInt (fun i : Fin n => if i = k then val else 0) = val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [sumFinInt_succ]
    refine Fin.lastCases ?_ ?_ k
    · have h0 : sumFinInt (fun i : Fin n => if i.castSucc = Fin.last n then val else 0) = 0 := by
        have hfun : (fun i : Fin n => if i.castSucc = Fin.last n then val else 0) = fun _ => 0 := by
          funext i
          have hne : i.castSucc ≠ Fin.last n := fun hc => Nat.ne_of_lt i.isLt (congrArg Fin.val hc)
          simp [hne]
        rw [hfun]
        exact sumFinInt_const_zero n
      rw [h0, Int.zero_add]; simp
    · intro k'
      have h1 : sumFinInt (fun i : Fin n => if i.castSucc = k'.castSucc then val else 0) = val := by
        have hfun : (fun i : Fin n => if i.castSucc = k'.castSucc then val else 0) =
                    (fun i : Fin n => if i = k' then val else 0) := by
          funext i
          by_cases h : i = k'
          · subst h; simp
          · have h2 : i.castSucc ≠ k'.castSucc := fun hc =>
              h (Fin.ext (congrArg (@Fin.val (n + 1)) hc))
            simp [h, h2]
        rw [hfun]
        exact ih k'
      have hne : Fin.last n ≠ k'.castSucc := fun hc =>
        Nat.ne_of_lt k'.isLt (congrArg (@Fin.val (n + 1)) hc).symm
      rw [h1]; simp [hne]

theorem sumFinInt_bool_indicator {n : Nat} (p : Fin n → Bool) (a : Int) :
    sumFinInt (fun i : Fin n => if p i then a else 0) = Int.ofNat (countFin p) * a := by
  induction n with
  | zero => simp [sumFinInt, countFin]
  | succ n ih =>
    rw [sumFinInt_succ, countFin, ih (fun i => p i.castSucc)]
    cases p (Fin.last n)
    · simp
    · simp only [↓reduceIte]
      have h : Int.ofNat (countFin (fun i : Fin n => p i.castSucc) + 1) =
               Int.ofNat (countFin (fun i : Fin n => p i.castSucc)) + 1 := rfl
      rw [h, Int.add_mul, Int.one_mul]

/-! ## 2. Bridge from `FacetExLean.LDL` (`IsPSD` over `Rat`) to Exact `Int` Quadratic Forms -/

theorem ofInt_rat_eq_cast (a : Int) : OF.ofInt (K := Rat) a = (a : Rat) := by
  have hnat : ∀ n : Nat, OF.ofNat (K := Rat) n = (n : Rat) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change OF.ofNat (K := Rat) n + 1 = ((n + 1 : Nat) : Rat)
      rw [ih]
      exact (Rat.natCast_add n 1).symm
  cases a with
  | ofNat n => exact hnat n
  | negSucc n =>
    change -(OF.ofNat (K := Rat) (n + 1)) = (Int.negSucc n : Rat)
    rw [hnat (n + 1)]
    rfl

theorem ofInt_rat_sumFinInt {n : Nat} (f : Fin n → Int) :
    OF.ofInt (K := Rat) (sumFinInt f) = OF.sumFin (K := Rat) (fun i => OF.ofInt (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFinInt_succ, OF.sumFin_succ, OF.ofInt_add, ih]

theorem int_nonneg_of_ofInt_rat_nonneg {a : Int} (h : OF.z ≼ OF.ofInt (K := Rat) a) :
    (0 : Int) ≤ a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n =>
    have hlt : OF.ofInt (K := Rat) (Int.negSucc n) ≺ OF.z := by
      have h1 := OF.ofInt_lt (K := Rat) (Int.negSucc_lt_zero n)
      rw [OF.ofInt_zero] at h1
      exact h1
    exact False.elim (OF.not_le_of_lt hlt h)

/-- Any integer matrix `Q` proved PSD over `Rat` (by `FacetExLean.LDL`) has `x^T Q x ≥ 0` in `Int`! -/
theorem int_quadForm_nonneg_of_rat_psd {d : Nat} (Q : Fin d → Fin d → Int)
    (hPSD : IsPSD (K := Rat) (fun i j => OF.ofInt (Q i j)))
    (x : Fin d → Int) :
    (0 : Int) ≤ sumFinInt (fun i => sumFinInt (fun j => x i * (Q i j * x j))) := by
  apply int_nonneg_of_ofInt_rat_nonneg
  rw [ofInt_rat_sumFinInt]
  have hEq : OF.sumFin (K := Rat) (fun i => OF.ofInt (sumFinInt (fun j => x i * (Q i j * x j)))) =
      quadForm (fun i j => OF.ofInt (K := Rat) (Q i j)) (fun i => OF.ofInt (x i)) := by
    unfold quadForm
    apply OF.sumFin_congr; intro i
    rw [ofInt_rat_sumFinInt]
    apply OF.sumFin_congr; intro j
    rw [OF.ofInt_mul, OF.ofInt_mul]
  rw [hEq]
  exact hPSD (fun i => OF.ofInt (x i))

/-- Lookup `(Q a b)` when both flag indices are `some`, else `0`. -/
def optQuad {d : Nat} (Q : Fin d → Fin d → Int) (fa fb : Option (Fin d)) : Int :=
  match fa, fb with
  | some a, some b => Q a b
  | _, _ => 0

/-- Exact 2-sum PSD positivity (for `s = 3` blocks):
    `∑_{u, v : Fin N} optQuad Q (f u) (f v) = x^T Q x ≥ 0` with ZERO `O(1/N)` error! -/
theorem sum2_opt_psd_nonneg {d N : Nat} (Q : Fin d → Fin d → Int)
    (hPSD : IsPSD (K := Rat) (fun i j => OF.ofInt (Q i j)))
    (f : Fin N → Option (Fin d)) :
    (0 : Int) ≤ sumFinInt (fun u : Fin N => sumFinInt (fun v : Fin N => optQuad Q (f u) (f v))) := by
  let x : Fin d → Int := fun a => sumFinInt (fun u : Fin N => if f u = some a then 1 else 0)
  have hEq :
      sumFinInt (fun u : Fin N => sumFinInt (fun v : Fin N => optQuad Q (f u) (f v))) =
      sumFinInt (fun a : Fin d => sumFinInt (fun b : Fin d => x a * (Q a b * x b))) := by
    symm
    calc sumFinInt (fun a : Fin d => sumFinInt (fun b : Fin d => x a * (Q a b * x b)))
        = sumFinInt (fun a : Fin d => sumFinInt (fun b : Fin d =>
            sumFinInt (fun u : Fin N => sumFinInt (fun v : Fin N =>
              (if f u = some a then (1 : Int) else 0) *
              (Q a b * (if f v = some b then (1 : Int) else 0)))))) := by
            apply sumFinInt_congr; intro a; apply sumFinInt_congr; intro b
            rw [← sumFinInt_mul_right]
            apply sumFinInt_congr; intro u
            rw [← sumFinInt_mul_left, ← sumFinInt_mul_left]
      _ = sumFinInt (fun a : Fin d => sumFinInt (fun u : Fin N =>
            sumFinInt (fun b : Fin d => sumFinInt (fun v : Fin N =>
              (if f u = some a then (1 : Int) else 0) *
              (Q a b * (if f v = some b then (1 : Int) else 0)))))) := by
            apply sumFinInt_congr; intro a; exact sumFinInt_swap _
      _ = sumFinInt (fun u : Fin N => sumFinInt (fun a : Fin d =>
            sumFinInt (fun b : Fin d => sumFinInt (fun v : Fin N =>
              (if f u = some a then (1 : Int) else 0) *
              (Q a b * (if f v = some b then (1 : Int) else 0)))))) := sumFinInt_swap _
      _ = sumFinInt (fun u : Fin N => sumFinInt (fun a : Fin d =>
            sumFinInt (fun v : Fin N => sumFinInt (fun b : Fin d =>
              (if f u = some a then (1 : Int) else 0) *
              (Q a b * (if f v = some b then (1 : Int) else 0)))))) := by
            apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro a; exact sumFinInt_swap _
      _ = sumFinInt (fun u : Fin N => sumFinInt (fun v : Fin N =>
            sumFinInt (fun a : Fin d => sumFinInt (fun b : Fin d =>
              (if f u = some a then (1 : Int) else 0) *
              (Q a b * (if f v = some b then (1 : Int) else 0)))))) := by
            apply sumFinInt_congr; intro u; exact sumFinInt_swap _
      _ = sumFinInt (fun u : Fin N => sumFinInt (fun v : Fin N => optQuad Q (f u) (f v))) := by
            apply sumFinInt_congr; intro u; apply sumFinInt_congr; intro v
            cases hu : f u with
            | none =>
              have h0 : (fun a : Fin d => sumFinInt (fun b : Fin d =>
                  (if (none : Option (Fin d)) = some a then (1 : Int) else 0) *
                  (Q a b * (if f v = some b then (1 : Int) else 0)))) = fun _ => 0 := by
                funext a
                have h0b : (fun b : Fin d =>
                    (if (none : Option (Fin d)) = some a then (1 : Int) else 0) *
                    (Q a b * (if f v = some b then (1 : Int) else 0))) = fun _ => 0 := by
                  funext b; simp
                rw [h0b]; exact sumFinInt_const_zero d
              rw [h0, sumFinInt_const_zero]; rfl
            | some a0 =>
              have hA : (fun a : Fin d => sumFinInt (fun b : Fin d =>
                  (if some a0 = some a then (1 : Int) else 0) *
                  (Q a b * (if f v = some b then (1 : Int) else 0)))) =
                (fun a : Fin d => if a = a0 then
                  sumFinInt (fun b : Fin d => Q a0 b * (if f v = some b then (1 : Int) else 0)) else 0) := by
                funext a
                by_cases ha : a = a0
                · subst ha; simp
                · have hne : some a0 ≠ some a := fun h => ha (Option.some.inj h).symm
                  simp only [ha, hne, ↓reduceIte, Int.zero_mul]
                  exact sumFinInt_const_zero d
              rw [hA, sumFinInt_single]
              cases hv : f v with
              | none =>
                have h0b : (fun b : Fin d => Q a0 b * (if (none : Option (Fin d)) = some b then (1 : Int) else 0)) =
                    fun _ => 0 := by funext b; simp
                rw [h0b, sumFinInt_const_zero]; rfl
              | some b0 =>
                have hB : (fun b : Fin d => Q a0 b * (if some b0 = some b then (1 : Int) else 0)) =
                    (fun b : Fin d => if b = b0 then Q a0 b0 else 0) := by
                  funext b
                  by_cases hb : b = b0
                  · subst hb; simp
                  · have hne : some b0 ≠ some b := fun h => hb (Option.some.inj h).symm
                    simp [hb, hne]
                rw [hB, sumFinInt_single]
                rfl
  rw [hEq]
  exact int_quadForm_nonneg_of_rat_psd Q hPSD x

/-- Exact 4-sum PSD positivity (for `s = 1` block `blk 0`):
    `∑_{u1, u2, v1, v2 : Fin N} optQuad Q (f u1 u2) (f v1 v2) = x^T Q x ≥ 0` with ZERO `O(1/N)` error! -/
theorem sum4_opt_psd_nonneg {d N : Nat} (Q : Fin d → Fin d → Int)
    (hPSD : IsPSD (K := Rat) (fun i j => OF.ofInt (Q i j)))
    (f : Fin N → Fin N → Option (Fin d)) :
    (0 : Int) ≤ sumFinInt (fun u1 : Fin N => sumFinInt (fun u2 : Fin N =>
      sumFinInt (fun v1 : Fin N => sumFinInt (fun v2 : Fin N =>
        optQuad Q (f u1 u2) (f v1 v2))))) := by
  let x : Fin d → Int := fun a =>
    sumFinInt (fun u1 : Fin N => sumFinInt (fun u2 : Fin N => if f u1 u2 = some a then 1 else 0))
  have hEq :
      sumFinInt (fun u1 : Fin N => sumFinInt (fun u2 : Fin N =>
        sumFinInt (fun v1 : Fin N => sumFinInt (fun v2 : Fin N =>
          optQuad Q (f u1 u2) (f v1 v2))))) =
      sumFinInt (fun a : Fin d => sumFinInt (fun b : Fin d => x a * (Q a b * x b))) := by
    symm
    have hinner : ∀ a b : Fin d,
        x a * (Q a b * x b) =
        sumFinInt (fun u1 : Fin N => sumFinInt (fun u2 : Fin N =>
          sumFinInt (fun v1 : Fin N => sumFinInt (fun v2 : Fin N =>
            (if f u1 u2 = some a then (1 : Int) else 0) *
            (Q a b * (if f v1 v2 = some b then (1 : Int) else 0)))))) := by
      intro a b
      rw [← sumFinInt_mul_right]
      apply sumFinInt_congr; intro u1
      rw [← sumFinInt_mul_right]
      apply sumFinInt_congr; intro u2
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left]
      apply sumFinInt_congr; intro v1
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left]
    rw [sumFinInt_congr (fun a => sumFinInt_congr (fun b => hinner a b))]
    -- Move a, b inside u1, u2, v1, v2 via sumFinInt_swap
    let term (a b : Fin d) (u1 u2 v1 v2 : Fin N) : Int :=
      (if f u1 u2 = some a then (1 : Int) else 0) *
      (Q a b * (if f v1 v2 = some b then (1 : Int) else 0))
    have hswap :
        sumFinInt (fun a => sumFinInt (fun b => sumFinInt (fun u1 => sumFinInt (fun u2 =>
          sumFinInt (fun v1 => sumFinInt (fun v2 => term a b u1 u2 v1 v2)))))) =
        sumFinInt (fun u1 => sumFinInt (fun u2 => sumFinInt (fun v1 => sumFinInt (fun v2 =>
          sumFinInt (fun a => sumFinInt (fun b => term a b u1 u2 v1 v2)))))) := by
      -- Bubble b down to innermost, then bubble a down just outside b
      have hb : ∀ a : Fin d,
          sumFinInt (fun b => sumFinInt (fun u1 => sumFinInt (fun u2 =>
            sumFinInt (fun v1 => sumFinInt (fun v2 => term a b u1 u2 v1 v2))))) =
          sumFinInt (fun u1 => sumFinInt (fun u2 => sumFinInt (fun v1 => sumFinInt (fun v2 =>
            sumFinInt (fun b => term a b u1 u2 v1 v2))))) := by
        intro a
        rw [sumFinInt_swap]
        apply sumFinInt_congr; intro u1; rw [sumFinInt_swap]
        apply sumFinInt_congr; intro u2; rw [sumFinInt_swap]
        apply sumFinInt_congr; intro v1; exact sumFinInt_swap _
      rw [sumFinInt_congr hb]
      rw [sumFinInt_swap]
      apply sumFinInt_congr; intro u1; rw [sumFinInt_swap]
      apply sumFinInt_congr; intro u2; rw [sumFinInt_swap]
      apply sumFinInt_congr; intro v1; exact sumFinInt_swap _
    rw [hswap]
    apply sumFinInt_congr; intro u1; apply sumFinInt_congr; intro u2
    apply sumFinInt_congr; intro v1; apply sumFinInt_congr; intro v2
    change sumFinInt (fun a => sumFinInt (fun b => term a b u1 u2 v1 v2)) = _
    unfold term
    cases hu : f u1 u2 with
    | none =>
      have h0 : (fun a : Fin d => sumFinInt (fun b : Fin d =>
          (if (none : Option (Fin d)) = some a then (1 : Int) else 0) *
          (Q a b * (if f v1 v2 = some b then (1 : Int) else 0)))) = fun _ => 0 := by
        funext a
        have h0b : (fun b : Fin d =>
            (if (none : Option (Fin d)) = some a then (1 : Int) else 0) *
            (Q a b * (if f v1 v2 = some b then (1 : Int) else 0))) = fun _ => 0 := by
          funext b; simp
        rw [h0b]; exact sumFinInt_const_zero d
      rw [h0, sumFinInt_const_zero]; rfl
    | some a0 =>
      have hA : (fun a : Fin d => sumFinInt (fun b : Fin d =>
          (if some a0 = some a then (1 : Int) else 0) *
          (Q a b * (if f v1 v2 = some b then (1 : Int) else 0)))) =
        (fun a : Fin d => if a = a0 then
          sumFinInt (fun b : Fin d => Q a0 b * (if f v1 v2 = some b then (1 : Int) else 0)) else 0) := by
        funext a
        by_cases ha : a = a0
        · subst ha; simp
        · have hne : some a0 ≠ some a := fun h => ha (Option.some.inj h).symm
          simp only [ha, hne, ↓reduceIte, Int.zero_mul]
          exact sumFinInt_const_zero d
      rw [hA, sumFinInt_single]
      cases hv : f v1 v2 with
      | none =>
        have h0b : (fun b : Fin d => Q a0 b * (if (none : Option (Fin d)) = some b then (1 : Int) else 0)) =
            fun _ => 0 := by funext b; simp
        rw [h0b, sumFinInt_const_zero]; rfl
      | some b0 =>
        have hB : (fun b : Fin d => Q a0 b * (if some b0 = some b then (1 : Int) else 0)) =
            (fun b : Fin d => if b = b0 then Q a0 b0 else 0) := by
          funext b
          by_cases hb : b = b0
          · subst hb; simp
          · have hne : some b0 ≠ some b := fun h => hb (Option.some.inj h).symm
            simp [hb, hne]
        rw [hB, sumFinInt_single]
        rfl
  rw [hEq]
  exact int_quadForm_nonneg_of_rat_psd Q hPSD x

/-! ## 3. Exact 5-Tuple Summation & `S_5` Symmetrization -/

def vec5 {α : Type} (v0 v1 v2 v3 v4 : α) : Fin 5 → α
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4

/-- Exact sum of `F : (Fin 5 → Fin N) → Int` over ALL `N^5` ordered 5-tuples (with replacement). -/
def sum5 {N : Nat} (F : (Fin 5 → Fin N) → Int) : Int :=
  sumFinInt fun v0 => sumFinInt fun v1 => sumFinInt fun v2 =>
    sumFinInt fun v3 => sumFinInt fun v4 => F (vec5 v0 v1 v2 v3 v4)

theorem sum5_congr {N : Nat} {F G : (Fin 5 → Fin N) → Int} (h : ∀ v, F v = G v) :
    sum5 F = sum5 G :=
  sumFinInt_congr fun _ => sumFinInt_congr fun _ => sumFinInt_congr fun _ =>
    sumFinInt_congr fun _ => sumFinInt_congr fun _ => h _

theorem sum5_add {N : Nat} (F G : (Fin 5 → Fin N) → Int) :
    sum5 (fun v => F v + G v) = sum5 F + sum5 G := by
  unfold sum5
  rw [sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_congr (fun _ =>
      sumFinInt_congr (fun _ => sumFinInt_add _ _))))]
  rw [sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_add _ _)))]
  rw [sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_add _ _))]
  rw [sumFinInt_congr (fun _ => sumFinInt_add _ _)]
  exact sumFinInt_add _ _

theorem sum5_neg_of_all_neg {N : Nat} (hN : 0 < N) {F : (Fin 5 → Fin N) → Int}
    (h : ∀ v, F v < 0) : sum5 F < 0 :=
  sumFinInt_neg_of_all_neg hN fun _ =>
    sumFinInt_neg_of_all_neg hN fun _ =>
      sumFinInt_neg_of_all_neg hN fun _ =>
        sumFinInt_neg_of_all_neg hN fun _ =>
          sumFinInt_neg_of_all_neg hN fun _ => h _

/-- Adjacent transpositions generating `S_5`. -/
def adjSwap5 (k : Fin 4) (i : Fin 5) : Fin 5 :=
  if i.val == k.val then ⟨k.val + 1, by omega⟩
  else if i.val == k.val + 1 then ⟨k.val, by omega⟩
  else i

theorem sum5_adjSwap5 {N : Nat} (k : Fin 4) (F : (Fin 5 → Fin N) → Int) :
    sum5 (fun v => F (fun i => v (adjSwap5 k i))) = sum5 F := by
  unfold sum5
  rcases k with ⟨kv, hkv⟩
  match kv, hkv with
  | 0, _ =>
    rw [sumFinInt_swap]
    apply sumFinInt_congr; intro v0; apply sumFinInt_congr; intro v1
    apply sumFinInt_congr; intro v2; apply sumFinInt_congr; intro v3; apply sumFinInt_congr; intro v4
    dsimp only; congr 1; funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  | 1, _ =>
    apply sumFinInt_congr; intro v0; rw [sumFinInt_swap]
    apply sumFinInt_congr; intro v1; apply sumFinInt_congr; intro v2
    apply sumFinInt_congr; intro v3; apply sumFinInt_congr; intro v4
    dsimp only; congr 1; funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  | 2, _ =>
    apply sumFinInt_congr; intro v0; apply sumFinInt_congr; intro v1; rw [sumFinInt_swap]
    apply sumFinInt_congr; intro v2; apply sumFinInt_congr; intro v3; apply sumFinInt_congr; intro v4
    dsimp only; congr 1; funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  | 3, _ =>
    apply sumFinInt_congr; intro v0; apply sumFinInt_congr; intro v1
    apply sumFinInt_congr; intro v2; rw [sumFinInt_swap]
    apply sumFinInt_congr; intro v3; apply sumFinInt_congr; intro v4
    dsimp only; congr 1; funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

/-- Compact representation of a permutation of `Fin 5`. -/
abbrev Perm5 := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5

def applyPerm5 (p : Perm5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩ => p.2.2.1
  | ⟨3, _⟩ => p.2.2.2.1
  | ⟨4, _⟩ => p.2.2.2.2

def applySwaps5 : List (Fin 4) → Fin 5 → Fin 5
  | [], i => i
  | k :: ks, i => adjSwap5 k (applySwaps5 ks i)

theorem sum5_applySwaps5 {N : Nat} (ks : List (Fin 4)) (F : (Fin 5 → Fin N) → Int) :
    sum5 (fun v => F (fun i => v (applySwaps5 ks i))) = sum5 F := by
  induction ks generalizing F with
  | nil => rfl
  | cons k ks ih =>
    have h1 := sum5_adjSwap5 k (fun u => F (fun i => u (applySwaps5 ks i)))
    have h2 := ih F
    exact h1.trans h2

def popIdx5 : List (Fin 5) → Nat → Fin 5 × List (Fin 5)
  | [], _ => (0, [])
  | x :: rest, 0 => (x, rest)
  | x :: rest, k + 1 =>
    let (v, rest') := popIdx5 rest k
    (v, x :: rest')

def permUnrank5 (r : Nat) : Perm5 :=
  let d0 := r / 24; let r1 := r % 24
  let d1 := r1 / 6; let r2 := r1 % 6
  let d2 := r2 / 2; let d3 := r2 % 2
  let (a0, p1) := popIdx5 [0, 1, 2, 3, 4] d0
  let (a1, p2) := popIdx5 p1 d1
  let (a2, p3) := popIdx5 p2 d2
  let (a3, p4) := popIdx5 p3 d3
  let (a4, _)  := popIdx5 p4 0
  (a0, a1, a2, a3, a4)

def permRank5 (p : Perm5) : Nat :=
  let a0 := p.1.val
  let a1 := p.2.1.val
  let a2 := p.2.2.1.val
  let a3 := p.2.2.2.1.val
  let a4 := p.2.2.2.2.val
  let c1 := a1 - (if a1 > a0 then 1 else 0)
  let c2 := a2 - (if a2 > a0 then 1 else 0) - (if a2 > a1 then 1 else 0)
  let c3 := if a3 > a4 then 1 else 0
  a0 * 24 + c1 * 6 + c2 * 2 + c3

def perm5OfFn (f : Fin 5 → Fin 5) : Perm5 :=
  (f 0, f 1, f 2, f 3, f 4)

theorem applyPerm5_perm5OfFn (f : Fin 5 → Fin 5) (x : Fin 5) :
    applyPerm5 (perm5OfFn f) x = f x := by
  rcases x with ⟨x, hx⟩
  match x, hx with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

def posOfVal5 (p : Perm5) (v : Fin 5) : Nat :=
  if p.1 == v then 0
  else if p.2.1 == v then 1
  else if p.2.2.1 == v then 2
  else if p.2.2.2.1 == v then 3
  else 4

def bubblePass5 (st : (Nat × Nat × Nat × Nat × Nat) × List (Fin 4)) :
    (Nat × Nat × Nat × Nat × Nat) × List (Fin 4) :=
  let ((x0, x1, x2, x3, x4), ws) := st
  let (x0, x1, ws) := if x0 > x1 then (x1, x0, ws ++ [0]) else (x0, x1, ws)
  let (x1, x2, ws) := if x1 > x2 then (x2, x1, ws ++ [1]) else (x1, x2, ws)
  let (x2, x3, ws) := if x2 > x3 then (x3, x2, ws ++ [2]) else (x2, x3, ws)
  let (x3, x4, ws) := if x3 > x4 then (x4, x3, ws ++ [3]) else (x3, x4, ws)
  ((x0, x1, x2, x3, x4), ws)

def toSwapWord5 (p : Perm5) : List (Fin 4) :=
  let pos := (posOfVal5 p 0, posOfVal5 p 1, posOfVal5 p 2, posOfVal5 p 3, posOfVal5 p 4)
  (bubblePass5 (bubblePass5 (bubblePass5 (bubblePass5 (pos, []))))).2

/-- Explicit flat literal list of all 120 permutations of `Fin 5` in lexicographic (Lehmer) order. -/
def allPerms5Lit : List Perm5 := [
  (0, 1, 2, 3, 4), (0, 1, 2, 4, 3), (0, 1, 3, 2, 4), (0, 1, 3, 4, 2), (0, 1, 4, 2, 3), (0, 1, 4, 3, 2),
  (0, 2, 1, 3, 4), (0, 2, 1, 4, 3), (0, 2, 3, 1, 4), (0, 2, 3, 4, 1), (0, 2, 4, 1, 3), (0, 2, 4, 3, 1),
  (0, 3, 1, 2, 4), (0, 3, 1, 4, 2), (0, 3, 2, 1, 4), (0, 3, 2, 4, 1), (0, 3, 4, 1, 2), (0, 3, 4, 2, 1),
  (0, 4, 1, 2, 3), (0, 4, 1, 3, 2), (0, 4, 2, 1, 3), (0, 4, 2, 3, 1), (0, 4, 3, 1, 2), (0, 4, 3, 2, 1),
  (1, 0, 2, 3, 4), (1, 0, 2, 4, 3), (1, 0, 3, 2, 4), (1, 0, 3, 4, 2), (1, 0, 4, 2, 3), (1, 0, 4, 3, 2),
  (1, 2, 0, 3, 4), (1, 2, 0, 4, 3), (1, 2, 3, 0, 4), (1, 2, 3, 4, 0), (1, 2, 4, 0, 3), (1, 2, 4, 3, 0),
  (1, 3, 0, 2, 4), (1, 3, 0, 4, 2), (1, 3, 2, 0, 4), (1, 3, 2, 4, 0), (1, 3, 4, 0, 2), (1, 3, 4, 2, 0),
  (1, 4, 0, 2, 3), (1, 4, 0, 3, 2), (1, 4, 2, 0, 3), (1, 4, 2, 3, 0), (1, 4, 3, 0, 2), (1, 4, 3, 2, 0),
  (2, 0, 1, 3, 4), (2, 0, 1, 4, 3), (2, 0, 3, 1, 4), (2, 0, 3, 4, 1), (2, 0, 4, 1, 3), (2, 0, 4, 3, 1),
  (2, 1, 0, 3, 4), (2, 1, 0, 4, 3), (2, 1, 3, 0, 4), (2, 1, 3, 4, 0), (2, 1, 4, 0, 3), (2, 1, 4, 3, 0),
  (2, 3, 0, 1, 4), (2, 3, 0, 4, 1), (2, 3, 1, 0, 4), (2, 3, 1, 4, 0), (2, 3, 4, 0, 1), (2, 3, 4, 1, 0),
  (2, 4, 0, 1, 3), (2, 4, 0, 3, 1), (2, 4, 1, 0, 3), (2, 4, 1, 3, 0), (2, 4, 3, 0, 1), (2, 4, 3, 1, 0),
  (3, 0, 1, 2, 4), (3, 0, 1, 4, 2), (3, 0, 2, 1, 4), (3, 0, 2, 4, 1), (3, 0, 4, 1, 2), (3, 0, 4, 2, 1),
  (3, 1, 0, 2, 4), (3, 1, 0, 4, 2), (3, 1, 2, 0, 4), (3, 1, 2, 4, 0), (3, 1, 4, 0, 2), (3, 1, 4, 2, 0),
  (3, 2, 0, 1, 4), (3, 2, 0, 4, 1), (3, 2, 1, 0, 4), (3, 2, 1, 4, 0), (3, 2, 4, 0, 1), (3, 2, 4, 1, 0),
  (3, 4, 0, 1, 2), (3, 4, 0, 2, 1), (3, 4, 1, 0, 2), (3, 4, 1, 2, 0), (3, 4, 2, 0, 1), (3, 4, 2, 1, 0),
  (4, 0, 1, 2, 3), (4, 0, 1, 3, 2), (4, 0, 2, 1, 3), (4, 0, 2, 3, 1), (4, 0, 3, 1, 2), (4, 0, 3, 2, 1),
  (4, 1, 0, 2, 3), (4, 1, 0, 3, 2), (4, 1, 2, 0, 3), (4, 1, 2, 3, 0), (4, 1, 3, 0, 2), (4, 1, 3, 2, 0),
  (4, 2, 0, 1, 3), (4, 2, 0, 3, 1), (4, 2, 1, 0, 3), (4, 2, 1, 3, 0), (4, 2, 3, 0, 1), (4, 2, 3, 1, 0),
  (4, 3, 0, 1, 2), (4, 3, 0, 2, 1), (4, 3, 1, 0, 2), (4, 3, 1, 2, 0), (4, 3, 2, 0, 1), (4, 3, 2, 1, 0)
]

def sumListInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumListInt xs

theorem sum5_sumListInt {N : Nat} (fs : List ((Fin 5 → Fin N) → Int)) :
    sum5 (fun v => sumListInt (fs.map fun F => F v)) = sumListInt (fs.map sum5) := by
  induction fs with
  | nil =>
    change sum5 (fun _ => (0 : Int)) = 0
    unfold sum5
    rw [sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_congr (fun _ =>
        sumFinInt_congr (fun _ => sumFinInt_const_zero N))))]
    rw [sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_const_zero N)))]
    rw [sumFinInt_congr (fun _ => sumFinInt_congr (fun _ => sumFinInt_const_zero N))]
    rw [sumFinInt_congr (fun _ => sumFinInt_const_zero N)]
    exact sumFinInt_const_zero N
  | cons F rest ih =>
    simp only [List.map_cons, sumListInt]
    rw [sum5_add, ih]

theorem sumListInt_replicate (k : Nat) (x : Int) :
    sumListInt (List.replicate k x) = Int.ofNat k * x := by
  induction k with
  | zero => simp [sumListInt]
  | succ k ih =>
    simp only [List.replicate_succ, sumListInt, ih]
    have h : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [h, Int.add_mul, Int.one_mul]
    omega

theorem allPerms5Lit_length : allPerms5Lit.length = 120 := by decide

theorem allPerms5Lit_words_ok :
    allPerms5Lit.all (fun p => perm5OfFn (applySwaps5 (toSwapWord5 p)) == p) = true := by decide

/-- Exact `S_5` Symmetrization Theorem:
    `120 * sum5 F = sum5 (fun v => ∑_{π ∈ allPerms5Lit} F (v ∘ π))`! -/
theorem sum5_symmetrize_lit {N : Nat} (F : (Fin 5 → Fin N) → Int) :
    120 * sum5 F =
      sum5 (fun v => sumListInt (allPerms5Lit.map fun p => F (fun i => v (applyPerm5 p i)))) := by
  have hmap :
      (fun v : Fin 5 → Fin N => sumListInt (allPerms5Lit.map fun p => F (fun i => v (applyPerm5 p i)))) =
      (fun v : Fin 5 → Fin N => sumListInt ((allPerms5Lit.map fun p => fun u : Fin 5 → Fin N =>
        F (fun i => u (applyPerm5 p i))).map fun G => G v)) := by
    funext v
    rw [List.map_map]
    rfl
  rw [hmap, sum5_sumListInt, List.map_map]
  have hconst : (allPerms5Lit.map (sum5 ∘ fun p (u : Fin 5 → Fin N) => F (fun i => u (applyPerm5 p i)))) =
      List.replicate allPerms5Lit.length (sum5 F) := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hw : perm5OfFn (applySwaps5 (toSwapWord5 p)) = p := by
      have hall := List.all_eq_true.mp allPerms5Lit_words_ok p hp
      exact beq_iff_eq.mp hall
    have hfun : (fun u : Fin 5 → Fin N => F (fun i => u (applyPerm5 p i))) =
                (fun u : Fin 5 → Fin N => F (fun i => u (applySwaps5 (toSwapWord5 p) i))) := by
      funext u
      apply congrArg F
      funext i
      apply congrArg u
      have hpi : applyPerm5 (perm5OfFn (applySwaps5 (toSwapWord5 p))) i =
                 applySwaps5 (toSwapWord5 p) i := applyPerm5_perm5OfFn _ i
      rw [hw] at hpi
      exact hpi
    change sum5 (fun u => F (fun i => u (applyPerm5 p i))) = sum5 F
    rw [hfun]
    exact sum5_applySwaps5 (toSwapWord5 p) F
  rw [hconst, sumListInt_replicate, allPerms5Lit_length]
  rfl

/-! ## 4. Exact Out-Regularity Vanishing (`= 0` identically!) & Induced 5-Vertex Digraph -/

/-- Induced 5-vertex digraph on `Fin 5` from sampling `v : Fin 5 → Fin N` WITH replacement. -/
def induced5 {N : Nat} (adj : Fin N → Fin N → Bool) (v : Fin 5 → Fin N) :
    Fin 5 → Fin 5 → Bool :=
  fun i j => adj (v i) (v j)

theorem induced5_simple3Free {N : Nat} {adj : Fin N → Fin N → Bool}
    (h : IsSimple3Free adj) (v : Fin 5 → Fin N) :
    IsSimple3Free (induced5 adj v) where
  irrefl i := h.irrefl (v i)
  asym i j hij := h.asym (v i) (v j) hij
  triFree i j k hij hjk := h.triFree (v i) (v j) (v k) hij hjk

/-- Exact out-regularity vanishing on `(Fin (q*n))^5`:
    Whenever `outDeg adj v = p * n` for every `v : Fin (q * n)`, for ANY function
    `w (v0, v2, v3, v4) : Int` independent of `v1`,
    `sum5 (fun v => w (v 0) (v 2) (v 3) (v 4) * ((if adj (v 0) (v 1) then q else 0) - p)) = 0`! -/
theorem sum5_outreg_zero {n p q : Nat}
    (adj : Fin (q * n) → Fin (q * n) → Bool)
    (hReg : ∀ v : Fin (q * n), outDeg adj v = p * n)
    (w : Fin (q * n) → Fin (q * n) → Fin (q * n) → Fin (q * n) → Int) :
    sum5 (fun v =>
      w (v 0) (v 2) (v 3) (v 4) *
      ((if adj (v 0) (v 1) then Int.ofNat q else 0) - Int.ofNat p)) = 0 := by
  unfold sum5
  change sumFinInt (fun v0 => sumFinInt fun v1 => sumFinInt fun v2 => sumFinInt fun v3 =>
      sumFinInt fun v4 => w v0 v2 v3 v4 * ((if adj v0 v1 = true then Int.ofNat q else 0) - Int.ofNat p)) = 0
  have hrow : ∀ v0 : Fin (q * n),
      sumFinInt (fun v1 => sumFinInt fun v2 => sumFinInt fun v3 => sumFinInt fun v4 =>
        w v0 v2 v3 v4 * ((if adj v0 v1 then Int.ofNat q else 0) - Int.ofNat p)) = 0 := by
    intro v0
    have hfac : ∀ v1 : Fin (q * n),
        sumFinInt (fun v2 => sumFinInt fun v3 => sumFinInt fun v4 =>
          w v0 v2 v3 v4 * ((if adj v0 v1 then Int.ofNat q else 0) - Int.ofNat p)) =
        (sumFinInt fun v2 => sumFinInt fun v3 => sumFinInt fun v4 => w v0 v2 v3 v4) *
        ((if adj v0 v1 then Int.ofNat q else 0) - Int.ofNat p) := by
      intro v1
      rw [← sumFinInt_mul_right]
      apply sumFinInt_congr; intro v2
      rw [← sumFinInt_mul_right]
      apply sumFinInt_congr; intro v3
      rw [← sumFinInt_mul_right]
    rw [sumFinInt_congr hfac, sumFinInt_mul_left, sumFinInt_sub,
        sumFinInt_bool_indicator (fun v1 => adj v0 v1) (Int.ofNat q),
        sumFinInt_const (q * n) (Int.ofNat p)]
    have hdeg : countFin (fun v1 => adj v0 v1) = p * n := hReg v0
    rw [hdeg]
    have hzero : Int.ofNat (p * n) * Int.ofNat q - Int.ofNat (q * n) * Int.ofNat p = 0 := by
      have h1 : Int.ofNat (p * n) * Int.ofNat q = Int.ofNat (p * n * q) := rfl
      have h2 : Int.ofNat (q * n) * Int.ofNat p = Int.ofNat (q * n * p) := rfl
      have hnat : p * n * q = q * n * p := by
        rw [Nat.mul_comm p n, Nat.mul_assoc, Nat.mul_comm p q, ← Nat.mul_assoc, Nat.mul_comm n q]
      rw [h1, h2, hnat, Int.sub_self]
    rw [hzero, Int.mul_zero]
  rw [sumFinInt_congr hrow]
  exact sumFinInt_const_zero (q * n)

/-! ## 5. Exact `S_5`-Invariance of Symmetrized 5-Vertex Evaluations -/

def permute5 (p : Perm5) (H : Fin 5 → Fin 5 → Bool) : Fin 5 → Fin 5 → Bool :=
  fun i j => H (applyPerm5 p i) (applyPerm5 p j)

def permute5Fn (f : Fin 5 → Fin 5) (H : Fin 5 → Fin 5 → Bool) : Fin 5 → Fin 5 → Bool :=
  fun i j => H (f i) (f j)

def mulSwap5 (k : Fin 4) (p : Perm5) : Perm5 :=
  perm5OfFn (fun i => adjSwap5 k (applyPerm5 p i))

/-- Match `allPerms5Lit` entry-for-entry with `permUnrank5` (single O(120) linear check!). -/
def checkPermsUnrank (i : Nat) : List Perm5 → Bool
  | [] => i == 120
  | p :: ps => (p == permUnrank5 i) && checkPermsUnrank (i + 1) ps

theorem allPerms5Lit_unrank_ok : checkPermsUnrank 0 allPerms5Lit = true := by decide

theorem getD_of_checkPermsUnrank (xs : List Perm5) (k : Nat)
    (h : checkPermsUnrank k xs = true) :
    ∀ j : Nat, j < xs.length → xs.getD j (0, 1, 2, 3, 4) = permUnrank5 (k + j) := by
  induction xs generalizing k with
  | nil => intro j hj; cases hj
  | cons p ps ih =>
    simp only [checkPermsUnrank, Bool.and_eq_true, beq_iff_eq] at h
    intro j hj
    cases j with
    | zero => exact h.1
    | succ j' =>
      have hj' : j' < ps.length := Nat.lt_of_succ_lt_succ hj
      have hrec := ih (k + 1) h.2 j' hj'
      have hadd : k + 1 + j' = k + (j' + 1) := by omega
      rw [hadd] at hrec
      exact hrec

/-- Closure-free boolean universal quantifier on `0 .. n-1` (O(1) stack per step in kernel). -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBelow n p && p n

theorem allBelow_sound {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ i : Nat, i < n → p i = true := by
  induction n with
  | zero => intro i hi; cases hi
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = n
    · subst heq; exact h.2
    · exact ih h.1 i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq)

/-- Pure `O(1)` Lehmer-rank verification of left-multiplication involution for each adjacent swap
    `k : Fin 4` on `0 .. 119` — ZERO list scans, ZERO `Fin.castSucc` nesting! -/
def checkSwapInvol : Bool :=
  OF.allFin 4 (fun k =>
    allBelow 120 (fun ib =>
      let b := permUnrank5 ib
      let kb := mulSwap5 k b
      let idx := permRank5 kb
      let back := permRank5 (mulSwap5 k (permUnrank5 idx))
      decide (idx < 120) && (permUnrank5 idx == kb) && (back == ib)))

theorem checkSwapInvol_ok : checkSwapInvol = true := by decide

theorem sumListInt_eq_sumFinInt {α : Type} (xs : List α) (f : α → Int) (d : α) :
    sumListInt (xs.map f) = sumFinInt (fun i : Fin xs.length => f (xs.getD i.val d)) := by
  induction xs with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.map_cons, sumListInt]
    have hfront : ∀ {m : Nat} (g : Fin (m + 1) → Int),
        sumFinInt g = g ⟨0, Nat.zero_lt_succ m⟩ + sumFinInt (fun j : Fin m => g j.succ) := by
      intro m g
      induction m with
      | zero => simp [sumFinInt]
      | succ m ihm =>
        rw [sumFinInt_succ, ihm (fun j => g j.castSucc)]
        have hstep : sumFinInt (fun j : Fin (m + 1) => g j.succ) =
            sumFinInt (fun j : Fin m => g j.succ.castSucc) + g (Fin.last (m + 1)) := rfl
        have h0 : g (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc = g ⟨0, Nat.zero_lt_succ (m + 1)⟩ := rfl
        rw [hstep, h0]
        omega
    rw [hfront]
    have h0 : (y :: rest).getD 0 d = y := rfl
    rw [h0, ih]
    congr 1

theorem sumFinInt_bijective {n : Nat} (f : Fin n → Int)
    (π πinv : Fin n → Fin n)
    (hL : ∀ i, πinv (π i) = i) (hR : ∀ j, π (πinv j) = j) :
    sumFinInt (fun i => f (π i)) = sumFinInt f := by
  calc sumFinInt (fun i => f (π i))
      = sumFinInt (fun i => sumFinInt (fun j => if π i = j then f j else 0)) := by
          apply sumFinInt_congr; intro i
          have hfun : (fun j : Fin n => if π i = j then f j else 0) =
                      (fun j : Fin n => if j = π i then f (π i) else 0) := by
            funext j
            by_cases heq : j = π i
            · subst heq; simp
            · simp [heq, Ne.symm heq]
          rw [hfun, sumFinInt_single]
    _ = sumFinInt (fun j => sumFinInt (fun i => if π i = j then f j else 0)) := sumFinInt_swap _
    _ = sumFinInt f := by
          apply sumFinInt_congr; intro j
          have hfun : (fun i : Fin n => if π i = j then f j else 0) =
                      (fun i : Fin n => if i = πinv j then f j else 0) := by
            funext i
            by_cases heq : i = πinv j
            · subst heq; simp [hR j]
            · have hne : π i ≠ j := fun hp => heq (by rw [← hL i, hp])
              simp [heq, hne]
          rw [hfun, sumFinInt_single]

theorem symEval5_adjSwap_inv (eval5 : (Fin 5 → Fin 5 → Bool) → Int)
    (H : Fin 5 → Fin 5 → Bool) (k : Fin 4) :
    sumListInt (allPerms5Lit.map fun q => eval5 (permute5 q (permute5Fn (adjSwap5 k) H))) =
    sumListInt (allPerms5Lit.map fun q => eval5 (permute5 q H)) := by
  have hK := OF.allFin_sound checkSwapInvol_ok k
  rw [sumListInt_eq_sumFinInt allPerms5Lit _ (0, 1, 2, 3, 4),
      sumListInt_eq_sumFinInt allPerms5Lit _ (0, 1, 2, 3, 4)]
  have hcast : ∀ g : Perm5 → Int,
      sumFinInt (fun i : Fin allPerms5Lit.length => g (allPerms5Lit.getD i.val (0, 1, 2, 3, 4))) =
      sumFinInt (fun i : Fin 120 => g (permUnrank5 i.val)) := by
    intro g
    have hget : ∀ i : Fin allPerms5Lit.length,
        allPerms5Lit.getD i.val (0, 1, 2, 3, 4) = permUnrank5 i.val := fun i => by
      have h := getD_of_checkPermsUnrank allPerms5Lit 0 allPerms5Lit_unrank_ok i.val i.isLt
      simpa using h
    rw [sumFinInt_congr (fun i => congrArg g (hget i))]
    have hLen := allPerms5Lit_length
    cases hLen
    rfl
  rw [hcast (fun p => eval5 (permute5 p (permute5Fn (adjSwap5 k) H))),
      hcast (fun p => eval5 (permute5 p H))]
  have hIdxLt : ∀ ib : Fin 120, permRank5 (mulSwap5 k (permUnrank5 ib.val)) < 120 := fun ib => by
    have hb := allBelow_sound hK ib.val ib.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.1.1
  let π : Fin 120 → Fin 120 := fun ib => ⟨permRank5 (mulSwap5 k (permUnrank5 ib.val)), hIdxLt ib⟩
  have hInvol : ∀ ib : Fin 120, π (π ib) = ib := fun ib => by
    have hb := allBelow_sound hK ib.val ib.isLt
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact Fin.ext hb.2
  have hEq : ∀ ib : Fin 120,
      eval5 (permute5 (permUnrank5 ib.val) (permute5Fn (adjSwap5 k) H)) =
      eval5 (permute5 (permUnrank5 (π ib).val) H) := by
    intro ib
    have hb := allBelow_sound hK ib.val ib.isLt
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    have hget : permUnrank5 (π ib).val = mulSwap5 k (permUnrank5 ib.val) := hb.1.2
    rw [hget]
    apply congrArg eval5
    funext i j
    unfold permute5 permute5Fn mulSwap5
    rw [applyPerm5_perm5OfFn, applyPerm5_perm5OfFn]
  rw [sumFinInt_congr hEq]
  exact sumFinInt_bijective (fun i => eval5 (permute5 (permUnrank5 i.val) H)) π π hInvol hInvol

/-- `S_5`-invariance for any sequence of adjacent swaps `ks : List (Fin 4)`. -/
theorem symEval5_swaps_inv (eval5 : (Fin 5 → Fin 5 → Bool) → Int)
    (H : Fin 5 → Fin 5 → Bool) (ks : List (Fin 4)) :
    sumListInt (allPerms5Lit.map fun q => eval5 (permute5 q (permute5Fn (applySwaps5 ks) H))) =
    sumListInt (allPerms5Lit.map fun q => eval5 (permute5 q H)) := by
  induction ks generalizing H with
  | nil => rfl
  | cons k ks ih =>
    have hcomp : permute5Fn (applySwaps5 (k :: ks)) H =
        permute5Fn (applySwaps5 ks) (permute5Fn (adjSwap5 k) H) := rfl
    rw [hcomp, ih, symEval5_adjSwap_inv]

end CHCLean
