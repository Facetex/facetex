/-
CHCLean/Digraph.lean
====================
Elementary finite simple 3-free digraphs and the Exact Blowup-Regularization Lemma
(Paper Lemma 2.1, zero limits, zero real analysis, zero Mathlib):
  If there exists a finite simple 3-free digraph D on n > 0 vertices with
    p * n ≤ q * outDeg D v   for all v : Fin n,
  then there exists a finite simple 3-free digraph D0 on N = q * n > 0 vertices with
    outDeg D0 v = p * n      for all v : Fin N (exact p/q-out-regular!).
-/

namespace CHCLean

/-- Count elements `i : Fin n` satisfying predicate `p`. -/
def countFin : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, p => countFin (fun i => p i.castSucc) + (if p (Fin.last _) then 1 else 0)

/-- Out-degree of vertex `v` in a directed graph `adj : Fin n → Fin n → Bool`. -/
def outDeg {n : Nat} (adj : Fin n → Fin n → Bool) (v : Fin n) : Nat :=
  countFin (fun u => adj v u)

/-- A finite simple 3-free (triangle-free, loop-free, 2-cycle-free) digraph on `Fin n`. -/
structure IsSimple3Free {n : Nat} (adj : Fin n → Fin n → Bool) : Prop where
  irrefl  : ∀ v : Fin n, adj v v = false
  asym    : ∀ u v : Fin n, adj u v = true → adj v u = false
  triFree : ∀ u v w : Fin n, adj u v = true → adj v w = true → adj w u = false

/-- Prefix count of elements `j < k` satisfying `p`. -/
def countPrefix {n : Nat} (p : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => countPrefix p k (Nat.le_of_succ_le hk) + (if p ⟨k, hk⟩ then 1 else 0)

theorem countPrefix_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i)
    (k : Nat) (hk : k ≤ n) : countPrefix p k hk = countPrefix q k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold countPrefix
    rw [ih (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

theorem countPrefix_full {n : Nat} (p : Fin n → Bool) :
    countPrefix p n (Nat.le_refl n) = countFin p := by
  have hgen : ∀ (m : Nat) (hm : m ≤ n),
      countPrefix p m hm = countFin (fun i : Fin m => p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold countPrefix countFin
      rw [ih (Nat.le_of_succ_le hm)]
      rfl
  exact hgen n (Nat.le_refl n)

theorem countPrefix_add {n : Nat} (p : Fin n → Bool) (a b : Nat) (hab : a + b ≤ n) :
    countPrefix p (a + b) hab =
      countPrefix p a (Nat.le_trans (Nat.le_add_right a b) hab) +
      countFin (fun j : Fin b => p ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp [countFin]
  | succ b ih =>
    have hab' : a + b ≤ n := by omega
    have hstep : countPrefix p (a + (b + 1)) hab =
        countPrefix p (a + b) hab' + (if p ⟨a + b, hab⟩ then 1 else 0) := rfl
    have hfin : countFin (fun j : Fin (b + 1) => p ⟨a + j.val, by omega⟩) =
        countFin (fun j : Fin b => p ⟨a + j.val, by omega⟩) + (if p ⟨a + b, hab⟩ then 1 else 0) := rfl
    rw [hstep, ih hab', hfin, Nat.add_assoc]

/-! ## 1. Balanced `q`-Blowup (Preserves Simplicity, 3-Freeness, Scales Out-Degrees by `q`) -/

def blowupAdj {n : Nat} (q : Nat) (hn : 0 < n) (adj : Fin n → Fin n → Bool) :
    Fin (q * n) → Fin (q * n) → Bool :=
  fun x y => adj ⟨x.val % n, Nat.mod_lt x.val hn⟩ ⟨y.val % n, Nat.mod_lt y.val hn⟩

theorem countPrefix_eq_of_eq {n : Nat} (p : Fin n → Bool) {k1 k2 : Nat}
    (h : k1 = k2) (hk1 : k1 ≤ n) (hk2 : k2 ≤ n) :
    countPrefix p k1 hk1 = countPrefix p k2 hk2 := by
  subst h; rfl

theorem blowupAdj_simple3Free {n : Nat} (q : Nat) (hn : 0 < n)
    {adj : Fin n → Fin n → Bool} (h : IsSimple3Free adj) :
    IsSimple3Free (blowupAdj q hn adj) where
  irrefl _ := h.irrefl _
  asym _ _ hxy := h.asym _ _ hxy
  triFree _ _ _ hxy hyz := h.triFree _ _ _ hxy hyz

theorem outDeg_blowupAdj {n : Nat} (q : Nat) (hn : 0 < n)
    (adj : Fin n → Fin n → Bool) (x : Fin (q * n)) :
    outDeg (blowupAdj q hn adj) x = q * outDeg adj ⟨x.val % n, Nat.mod_lt x.val hn⟩ := by
  let vx : Fin n := ⟨x.val % n, Nat.mod_lt x.val hn⟩
  have hgen : ∀ (k : Nat) (hk : k * n ≤ q * n),
      countPrefix (fun y : Fin (q * n) => blowupAdj q hn adj x y) (k * n) hk =
        k * outDeg adj vx := by
    intro k hk
    induction k with
    | zero =>
      rw [countPrefix_eq_of_eq _ (Nat.zero_mul n) hk (Nat.zero_le _), Nat.zero_mul]
      rfl
    | succ k ih =>
      have hk_eq : (k + 1) * n = k * n + n := Nat.succ_mul k n
      rw [countPrefix_eq_of_eq _ hk_eq hk (hk_eq ▸ hk), countPrefix_add]
      rw [ih (Nat.le_trans (Nat.le_add_right (k * n) n) (hk_eq ▸ hk))]
      have htail :
          countFin (fun j : Fin n => blowupAdj q hn adj x ⟨k * n + j.val, by omega⟩) =
            outDeg adj vx := by
        unfold blowupAdj outDeg
        have hfun : (fun j : Fin n => adj vx ⟨(k * n + j.val) % n, Nat.mod_lt _ hn⟩) =
                    (fun j : Fin n => adj vx j) := by
          funext j
          congr 1
          apply Fin.ext
          dsimp only
          rw [Nat.mul_comm k n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        rw [hfun]
      rw [htail, Nat.succ_mul]
  unfold outDeg
  rw [← countPrefix_full]
  exact hgen q (Nat.le_refl (q * n))

/-! ## 2. Exact Out-Degree Pruning (`pruneAdj`: Deletes Excess Out-Arcs Per Vertex) -/

def prunePred {N : Nat} (p : Fin N → Bool) (target : Nat) : Fin N → Bool :=
  fun u => p u && decide (countPrefix p u.val (Nat.le_of_lt u.isLt) < target)

theorem countPrefix_prunePred {N : Nat} (p : Fin N → Bool) (target : Nat)
    (k : Nat) (hk : k ≤ N) :
    countPrefix (prunePred p target) k hk = min (countPrefix p k hk) target := by
  induction k with
  | zero => simp [countPrefix]
  | succ k ih =>
    unfold countPrefix
    rw [ih (Nat.le_of_succ_le hk)]
    unfold prunePred
    cases hp : p ⟨k, hk⟩
    · simp
    · simp only [Bool.true_and]
      by_cases hlt : countPrefix p k (Nat.le_of_succ_le hk) < target
      · simp only [decide_eq_true hlt, ↓reduceIte]
        rw [Nat.min_eq_left (Nat.le_of_lt hlt), Nat.min_eq_left hlt]
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), Nat.add_zero]

theorem countFin_prunePred {N : Nat} (p : Fin N → Bool) (target : Nat)
    (hle : target ≤ countFin p) :
    countFin (prunePred p target) = target := by
  rw [← countPrefix_full, countPrefix_prunePred, countPrefix_full]
  exact Nat.min_eq_right hle

def pruneAdj {N : Nat} (adj : Fin N → Fin N → Bool) (target : Nat) :
    Fin N → Fin N → Bool :=
  fun v u => prunePred (fun w => adj v w) target u

theorem pruneAdj_sub {N : Nat} (adj : Fin N → Fin N → Bool) (target : Nat)
    (v u : Fin N) (h : pruneAdj adj target v u = true) : adj v u = true := by
  unfold pruneAdj prunePred at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem pruneAdj_simple3Free {N : Nat} {adj : Fin N → Fin N → Bool}
    (h : IsSimple3Free adj) (target : Nat) :
    IsSimple3Free (pruneAdj adj target) where
  irrefl v := by
    cases hv : pruneAdj adj target v v
    · rfl
    · have h1 := pruneAdj_sub adj target v v hv
      rw [h.irrefl v] at h1; cases h1
  asym u v huv := by
    cases hvu : pruneAdj adj target v u
    · rfl
    · have h1 := pruneAdj_sub adj target u v huv
      have h2 := pruneAdj_sub adj target v u hvu
      rw [h.asym u v h1] at h2; cases h2
  triFree u v w huv hvw := by
    cases hwu : pruneAdj adj target w u
    · rfl
    · have h1 := pruneAdj_sub adj target u v huv
      have h2 := pruneAdj_sub adj target v w hvw
      have h3 := pruneAdj_sub adj target w u hwu
      rw [h.triFree u v w h1 h2] at h3; cases h3

theorem outDeg_pruneAdj {N : Nat} (adj : Fin N → Fin N → Bool) (target : Nat)
    (v : Fin N) (hle : target ≤ outDeg adj v) :
    outDeg (pruneAdj adj target) v = target :=
  countFin_prunePred (fun w => adj v w) target hle

/-! ## 3. Exact Blowup-Regularization Lemma (Zero Limits, Purely Finite!) -/

/-- Lemma 2.1 (Finite Blowup-Regularization):
    Any finite simple 3-free digraph on `n > 0` vertices with `q * d^+(v) ≥ p * n`
    for all `v` yields a finite simple 3-free digraph on `N = q * n > 0` vertices
    that is **exact `(p/q)`-out-regular** (`d^+(v) = p * n` for every `v : Fin N`). -/
theorem exists_exact_outreg {n : Nat} (hn : 0 < n) (p q : Nat) (_hq : 0 < q)
    {adj : Fin n → Fin n → Bool} (hSF : IsSimple3Free adj)
    (hMinDeg : ∀ v : Fin n, p * n ≤ q * outDeg adj v) :
    ∃ adj0 : Fin (q * n) → Fin (q * n) → Bool,
      IsSimple3Free adj0 ∧ ∀ v : Fin (q * n), outDeg adj0 v = p * n := by
  let B := blowupAdj q hn adj
  refine ⟨pruneAdj B (p * n), pruneAdj_simple3Free (blowupAdj_simple3Free q hn hSF) (p * n), ?_⟩
  intro v
  apply outDeg_pruneAdj B (p * n) v
  rw [outDeg_blowupAdj]
  exact hMinDeg ⟨v.val % n, Nat.mod_lt v.val hn⟩

end CHCLean
