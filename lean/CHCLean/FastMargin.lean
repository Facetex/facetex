/-
CHCLean/FastMargin.lean
=======================
Exact proved algebraic factorization of `symEval5 (graph5Adj g)` exploiting the exact
stabilizer symmetries of the Order-5 flag-algebra certificate:
  - `evalOutreg`: invariant under `S_3` on `(v2, v3, v4)` -> `120` terms collapse to `20 × 6`
  - `evalBlk0`:   invariant under `(S_2 × S_2) ⋊ S_2` on `((v1,v2),(v3,v4))` -> `120` terms collapse to `15 × 8`
  - `evalBlk1_6`: invariant under `S_2` on `(v3, v4)` -> `120` terms collapse to `60 × 2` (and 47 of 60 short-circuit to 0)
  - Direct `graph5Edge` lookup (no double `graph5Adj` branching) + zero-mod `QgetFast0..6`

Proves `symEval5 (graph5Adj g) = symEval5Fast g` identically for EVERY `g : Graph5`!
-/
import CHCLean.Data

namespace CHCLean

/-! ## 1. Direct `Graph5` Edge Lookup & Flip Symmetry -/

def flipEdge : EdgeState → EdgeState
  | .none => .none
  | .fwd  => .bwd
  | .bwd  => .fwd

theorem flipEdge_flip (e : EdgeState) : flipEdge (flipEdge e) = e := by
  cases e <;> rfl

def graph5Edge (g : Graph5) (i j : Fin 5) : EdgeState :=
  match i.val, j.val with
  | 0, 1 => g.e01          | 1, 0 => flipEdge g.e01
  | 0, 2 => g.e02          | 2, 0 => flipEdge g.e02
  | 0, 3 => g.e03          | 3, 0 => flipEdge g.e03
  | 0, 4 => g.e04          | 4, 0 => flipEdge g.e04
  | 1, 2 => g.e12          | 2, 1 => flipEdge g.e12
  | 1, 3 => g.e13          | 3, 1 => flipEdge g.e13
  | 1, 4 => g.e14          | 4, 1 => flipEdge g.e14
  | 2, 3 => g.e23          | 3, 2 => flipEdge g.e23
  | 2, 4 => g.e24          | 4, 2 => flipEdge g.e24
  | 3, 4 => g.e34          | 4, 3 => flipEdge g.e34
  | _, _ => .none

theorem edgeState_graph5Adj (g : Graph5) (i j : Fin 5) :
    edgeState (graph5Adj g) i j = graph5Edge g i j := by
  unfold edgeState graph5Adj graph5Edge
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  match iv, jv, hiv, hjv with
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ | 3, 3, _, _ | 4, 4, _, _ => rfl
  | 0, 1, _, _ | 1, 0, _, _ => cases g.e01 <;> rfl
  | 0, 2, _, _ | 2, 0, _, _ => cases g.e02 <;> rfl
  | 0, 3, _, _ | 3, 0, _, _ => cases g.e03 <;> rfl
  | 0, 4, _, _ | 4, 0, _, _ => cases g.e04 <;> rfl
  | 1, 2, _, _ | 2, 1, _, _ => cases g.e12 <;> rfl
  | 1, 3, _, _ | 3, 1, _, _ => cases g.e13 <;> rfl
  | 1, 4, _, _ | 4, 1, _, _ => cases g.e14 <;> rfl
  | 2, 3, _, _ | 3, 2, _, _ => cases g.e23 <;> rfl
  | 2, 4, _, _ | 4, 2, _, _ => cases g.e24 <;> rfl
  | 3, 4, _, _ | 4, 3, _, _ => cases g.e34 <;> rfl

theorem graph5Edge_swap (g : Graph5) (i j : Fin 5) :
    graph5Edge g j i = flipEdge (graph5Edge g i j) := by
  unfold graph5Edge
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  match iv, jv, hiv, hjv with
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ | 3, 3, _, _ | 4, 4, _, _ => rfl
  | 0, 1, _, _ | 1, 0, _, _ => cases g.e01 <;> rfl
  | 0, 2, _, _ | 2, 0, _, _ => cases g.e02 <;> rfl
  | 0, 3, _, _ | 3, 0, _, _ => cases g.e03 <;> rfl
  | 0, 4, _, _ | 4, 0, _, _ => cases g.e04 <;> rfl
  | 1, 2, _, _ | 2, 1, _, _ => cases g.e12 <;> rfl
  | 1, 3, _, _ | 3, 1, _, _ => cases g.e13 <;> rfl
  | 1, 4, _, _ | 4, 1, _, _ => cases g.e14 <;> rfl
  | 2, 3, _, _ | 3, 2, _, _ => cases g.e23 <;> rfl
  | 2, 4, _, _ | 4, 2, _, _ => cases g.e24 <;> rfl
  | 3, 4, _, _ | 4, 3, _, _ => cases g.e34 <;> rfl

theorem graph5Adj_eq_isFwd (g : Graph5) (i j : Fin 5) :
    graph5Adj g i j = (graph5Edge g i j == .fwd) := by
  unfold graph5Adj graph5Edge
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  match iv, jv, hiv, hjv with
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ | 3, 3, _, _ | 4, 4, _, _ => rfl
  | 0, 1, _, _ | 1, 0, _, _ => cases g.e01 <;> rfl
  | 0, 2, _, _ | 2, 0, _, _ => cases g.e02 <;> rfl
  | 0, 3, _, _ | 3, 0, _, _ => cases g.e03 <;> rfl
  | 0, 4, _, _ | 4, 0, _, _ => cases g.e04 <;> rfl
  | 1, 2, _, _ | 2, 1, _, _ => cases g.e12 <;> rfl
  | 1, 3, _, _ | 3, 1, _, _ => cases g.e13 <;> rfl
  | 1, 4, _, _ | 4, 1, _, _ => cases g.e14 <;> rfl
  | 2, 3, _, _ | 3, 2, _, _ => cases g.e23 <;> rfl
  | 2, 4, _, _ | 4, 2, _, _ => cases g.e24 <;> rfl
  | 3, 4, _, _ | 4, 3, _, _ => cases g.e34 <;> rfl

/-! ## 2. Zero-Mod / Zero-Decide Fast `BinTree` Matrix Lookups -/

def binLookup4Fast {α : Type} (d : α) (t : BinTree α) (i : Nat) : α :=
  let (t1, r1) := if Nat.ble 8 i then (t.step true, i - 8) else (t.step false, i)
  let (t2, r2) := if Nat.ble 4 r1 then (t1.step true, r1 - 4) else (t1.step false, r1)
  let (t3, r3) := if Nat.ble 2 r2 then (t2.step true, r2 - 2) else (t2.step false, r2)
  let t4 := if Nat.ble 1 r3 then t3.step true else t3.step false
  t4.get d

def binLookup5Fast {α : Type} (d : α) (t : BinTree α) (i : Nat) : α :=
  let (t0, r0) := if Nat.ble 16 i then (t.step true, i - 16) else (t.step false, i)
  binLookup4Fast d t0 r0

def QgetFast0 (i j : Fin 14) : Int :=
  binLookup4Fast 0 (binLookup4Fast (BinTree.leaf 0) Q0_tree i.val) j.val
def QgetFast1 (i j : Fin 27) : Int :=
  binLookup5Fast 0 (binLookup5Fast (BinTree.leaf 0) Q1_tree i.val) j.val
def QgetFast2 (i j : Fin 24) : Int :=
  binLookup5Fast 0 (binLookup5Fast (BinTree.leaf 0) Q2_tree i.val) j.val
def QgetFast3 (i j : Fin 22) : Int :=
  binLookup5Fast 0 (binLookup5Fast (BinTree.leaf 0) Q3_tree i.val) j.val
def QgetFast4 (i j : Fin 21) : Int :=
  binLookup5Fast 0 (binLookup5Fast (BinTree.leaf 0) Q4_tree i.val) j.val
def QgetFast5 (i j : Fin 22) : Int :=
  binLookup5Fast 0 (binLookup5Fast (BinTree.leaf 0) Q5_tree i.val) j.val
def QgetFast6 (i j : Fin 20) : Int :=
  binLookup5Fast 0 (binLookup5Fast (BinTree.leaf 0) Q6_tree i.val) j.val

theorem binLookup4Fast_eq {α : Type} (d : α) (t : BinTree α) (i : Nat) (hi : i < 16) :
    binLookup4Fast d t i = binLookup4 d t i := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem binLookup5Fast_eq {α : Type} (d : α) (t : BinTree α) (i : Nat) (hi : i < 32) :
    binLookup5Fast d t i = binLookup5 d t i := by
  unfold binLookup5Fast binLookup5
  by_cases h16 : i < 16
  · have hble : Nat.ble 16 i = false := by
      cases h : Nat.ble 16 i
      · rfl
      · have := Nat.ble_eq.mp h; omega
    have hdec : decide (i ≥ 16) = false := decide_eq_false (by omega)
    have hmod : i % 16 = i := Nat.mod_eq_of_lt h16
    simp only [hble, hdec, hmod]
    exact binLookup4Fast_eq d (t.step false) i h16
  · have hble : Nat.ble 16 i = true := Nat.ble_eq.mpr (by omega)
    have hdec : decide (i ≥ 16) = true := decide_eq_true (by omega)
    have hmod : i % 16 = i - 16 := by omega
    simp only [hble, hdec, hmod]
    exact binLookup4Fast_eq d (t.step true) (i - 16) (by omega)

theorem Qget0_eq_fast (i j : Fin 14) : Qget0 i j = QgetFast0 i j := by
  unfold Qget0 QgetFast0
  rw [binLookup4Fast_eq _ _ i.val (by omega), binLookup4Fast_eq _ _ j.val (by omega)]

theorem Qget1_eq_fast (i j : Fin 27) : Qget1 i j = QgetFast1 i j := by
  unfold Qget1 QgetFast1
  rw [binLookup5Fast_eq _ _ i.val (by omega), binLookup5Fast_eq _ _ j.val (by omega)]

theorem Qget2_eq_fast (i j : Fin 24) : Qget2 i j = QgetFast2 i j := by
  unfold Qget2 QgetFast2
  rw [binLookup5Fast_eq _ _ i.val (by omega), binLookup5Fast_eq _ _ j.val (by omega)]

theorem Qget3_eq_fast (i j : Fin 22) : Qget3 i j = QgetFast3 i j := by
  unfold Qget3 QgetFast3
  rw [binLookup5Fast_eq _ _ i.val (by omega), binLookup5Fast_eq _ _ j.val (by omega)]

theorem Qget4_eq_fast (i j : Fin 21) : Qget4 i j = QgetFast4 i j := by
  unfold Qget4 QgetFast4
  rw [binLookup5Fast_eq _ _ i.val (by omega), binLookup5Fast_eq _ _ j.val (by omega)]

theorem Qget5_eq_fast (i j : Fin 22) : Qget5 i j = QgetFast5 i j := by
  unfold Qget5 QgetFast5
  rw [binLookup5Fast_eq _ _ i.val (by omega), binLookup5Fast_eq _ _ j.val (by omega)]

theorem Qget6_eq_fast (i j : Fin 20) : Qget6 i j = QgetFast6 i j := by
  unfold Qget6 QgetFast6
  rw [binLookup5Fast_eq _ _ i.val (by omega), binLookup5Fast_eq _ _ j.val (by omega)]

/-! ## 3. Verified Table Symmetries (`yTree`, `flagTree0`, `QgetFast0..6`) -/

def allEdges (p : EdgeState → Bool) : Bool :=
  p .none && p .fwd && p .bwd

theorem allEdges_sound {p : EdgeState → Bool} (h : allEdges p = true) (e : EdgeState) :
    p e = true := by
  unfold allEdges at h
  simp only [Bool.and_eq_true] at h
  cases e
  · exact h.1.1
  · exact h.1.2
  · exact h.2

def checkYTreeSym : Bool :=
  allEdges fun a => allEdges fun b => allEdges fun c =>
  allEdges fun d => allEdges fun e => allEdges fun f =>
    let v := lookup6 0 yTree a b c d e f
    (lookup6 0 yTree b a c (flipEdge d) f e == v) &&
    (lookup6 0 yTree a c b e d (flipEdge f) == v)

theorem checkYTreeSym_ok : checkYTreeSym = true := by decide

theorem yTree_swap23 (a b c d e f : EdgeState) :
    lookup6 0 yTree b a c (flipEdge d) f e = lookup6 0 yTree a b c d e f := by
  have h := allEdges_sound (allEdges_sound (allEdges_sound (allEdges_sound
    (allEdges_sound (allEdges_sound checkYTreeSym_ok a) b) c) d) e) f
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem yTree_swap34 (a b c d e f : EdgeState) :
    lookup6 0 yTree a c b e d (flipEdge f) = lookup6 0 yTree a b c d e f := by
  have h := allEdges_sound (allEdges_sound (allEdges_sound (allEdges_sound
    (allEdges_sound (allEdges_sound checkYTreeSym_ok a) b) c) d) e) f
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

def checkFlag0Sym : Bool :=
  allEdges fun a => allEdges fun b => allEdges fun c =>
    lookup3 none flagTree0 b a (flipEdge c) == lookup3 none flagTree0 a b c

theorem checkFlag0Sym_ok : checkFlag0Sym = true := by decide

theorem flagTree0_swap (a b c : EdgeState) :
    lookup3 none flagTree0 b a (flipEdge c) = lookup3 none flagTree0 a b c := by
  have h := allEdges_sound (allEdges_sound (allEdges_sound checkFlag0Sym_ok a) b) c
  exact beq_iff_eq.mp h

def checkQSym {d : Nat} (Q : Fin d → Fin d → Int) : Bool :=
  allBelow d fun i => allBelow d fun j =>
    if hi : i < d then
      if hj : j < d then Q ⟨i, hi⟩ ⟨j, hj⟩ == Q ⟨j, hj⟩ ⟨i, hi⟩ else false
    else false

theorem checkQSym_sound {d : Nat} {Q : Fin d → Fin d → Int} (h : checkQSym Q = true)
    (i j : Fin d) : Q i j = Q j i := by
  have hij := allBelow_sound (allBelow_sound h i.val i.isLt) j.val j.isLt
  simp only [i.isLt, j.isLt, ↓reduceDIte, beq_iff_eq] at hij
  exact hij

theorem QgetFast0_sym : ∀ i j : Fin 14, QgetFast0 i j = QgetFast0 j i :=
  checkQSym_sound (by decide : checkQSym QgetFast0 = true)
theorem QgetFast1_sym : ∀ i j : Fin 27, QgetFast1 i j = QgetFast1 j i :=
  checkQSym_sound (by decide : checkQSym QgetFast1 = true)
theorem QgetFast2_sym : ∀ i j : Fin 24, QgetFast2 i j = QgetFast2 j i :=
  checkQSym_sound (by decide : checkQSym QgetFast2 = true)
theorem QgetFast3_sym : ∀ i j : Fin 22, QgetFast3 i j = QgetFast3 j i :=
  checkQSym_sound (by decide : checkQSym QgetFast3 = true)
theorem QgetFast4_sym : ∀ i j : Fin 21, QgetFast4 i j = QgetFast4 j i :=
  checkQSym_sound (by decide : checkQSym QgetFast4 = true)
theorem QgetFast5_sym : ∀ i j : Fin 22, QgetFast5 i j = QgetFast5 j i :=
  checkQSym_sound (by decide : checkQSym QgetFast5 = true)
theorem QgetFast6_sym : ∀ i j : Fin 20, QgetFast6 i j = QgetFast6 j i :=
  checkQSym_sound (by decide : checkQSym QgetFast6 = true)

/-! ## 4. Direct `Graph5` Per-Component Evaluators & Stabilizer Lemmas -/

def evalOutregG (g : Graph5) (v0 v1 v2 v3 v4 : Fin 5) : Int :=
  let yv := lookup6 0 yTree
    (graph5Edge g v0 v2) (graph5Edge g v0 v3) (graph5Edge g v0 v4)
    (graph5Edge g v2 v3) (graph5Edge g v2 v4) (graph5Edge g v3 v4)
  yv * ((if graph5Edge g v0 v1 == .fwd then (10000 : Int) else 0) - 3441)

theorem evalOutreg_permute_graph5 (g : Graph5) (p : Perm5) :
    evalOutreg (permute5 p (graph5Adj g)) = evalOutregG g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold evalOutreg evalOutregG permute5
  have he : ∀ i j : Fin 5,
      edgeState (fun a b => graph5Adj g (applyPerm5 p a) (applyPerm5 p b)) i j =
      graph5Edge g (applyPerm5 p i) (applyPerm5 p j) :=
    fun i j => edgeState_graph5Adj g (applyPerm5 p i) (applyPerm5 p j)
  rw [he 0 2, he 0 3, he 0 4, he 2 3, he 2 4, he 3 4]
  change lookup6 0 yTree (graph5Edge g p.1 p.2.2.1) (graph5Edge g p.1 p.2.2.2.1) (graph5Edge g p.1 p.2.2.2.2)
         (graph5Edge g p.2.2.1 p.2.2.2.1) (graph5Edge g p.2.2.1 p.2.2.2.2) (graph5Edge g p.2.2.2.1 p.2.2.2.2) *
         ((if graph5Adj g p.1 p.2.1 = true then (10000 : Int) else 0) - 3441) = _
  rw [graph5Adj_eq_isFwd g p.1 p.2.1]

theorem evalOutregG_swap23 (g : Graph5) (v0 v1 a b c : Fin 5) :
    evalOutregG g v0 v1 b a c = evalOutregG g v0 v1 a b c := by
  unfold evalOutregG
  rw [graph5Edge_swap g a b, yTree_swap23]

theorem evalOutregG_swap34 (g : Graph5) (v0 v1 a b c : Fin 5) :
    evalOutregG g v0 v1 a c b = evalOutregG g v0 v1 a b c := by
  unfold evalOutregG
  rw [graph5Edge_swap g b c, yTree_swap34]

def evalBlk0G (g : Graph5) (r a b c d : Fin 5) : Int :=
  let fa := lookup3 none flagTree0 (graph5Edge g r a) (graph5Edge g r b) (graph5Edge g a b)
  let fb := lookup3 none flagTree0 (graph5Edge g r c) (graph5Edge g r d) (graph5Edge g c d)
  optQuad QgetFast0 fa fb

theorem evalBlk0_permute_graph5 (g : Graph5) (p : Perm5) :
    evalBlk0 (permute5 p (graph5Adj g)) = evalBlk0G g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold evalBlk0 evalBlk0G permute5
  have he : ∀ i j : Fin 5,
      edgeState (fun a b => graph5Adj g (applyPerm5 p a) (applyPerm5 p b)) i j =
      graph5Edge g (applyPerm5 p i) (applyPerm5 p j) :=
    fun i j => edgeState_graph5Adj g (applyPerm5 p i) (applyPerm5 p j)
  rw [he 0 1, he 0 2, he 1 2, he 0 3, he 0 4, he 3 4]
  have hQ : Qget0 = QgetFast0 := funext fun i => funext fun j => Qget0_eq_fast i j
  rw [hQ]; rfl

theorem evalBlk0G_swap12 (g : Graph5) (r a b c d : Fin 5) :
    evalBlk0G g r b a c d = evalBlk0G g r a b c d := by
  unfold evalBlk0G; rw [graph5Edge_swap g a b, flagTree0_swap]

theorem evalBlk0G_swap34 (g : Graph5) (r a b c d : Fin 5) :
    evalBlk0G g r a b d c = evalBlk0G g r a b c d := by
  unfold evalBlk0G; rw [graph5Edge_swap g c d, flagTree0_swap]

theorem evalBlk0G_swapPairs (g : Graph5) (r a b c d : Fin 5) :
    evalBlk0G g r c d a b = evalBlk0G g r a b c d := by
  unfold evalBlk0G optQuad
  cases lookup3 none flagTree0 (graph5Edge g r a) (graph5Edge g r b) (graph5Edge g a b) <;>
  cases lookup3 none flagTree0 (graph5Edge g r c) (graph5Edge g r d) (graph5Edge g c d)
  · rfl
  · rfl
  · rfl
  · exact QgetFast0_sym _ _

def evalBlk1_6G (g : Graph5) (v0 v1 v2 v3 v4 : Fin 5) : Int :=
  match graph5Edge g v0 v1, graph5Edge g v0 v2, graph5Edge g v1 v2 with
  | .none, .none, .none =>
      optQuad QgetFast1
        (lookup3 none flagTree1 (graph5Edge g v0 v3) (graph5Edge g v1 v3) (graph5Edge g v2 v3))
        (lookup3 none flagTree1 (graph5Edge g v0 v4) (graph5Edge g v1 v4) (graph5Edge g v2 v4))
  | .none, .none, .fwd =>
      optQuad QgetFast2
        (lookup3 none flagTree2 (graph5Edge g v0 v3) (graph5Edge g v1 v3) (graph5Edge g v2 v3))
        (lookup3 none flagTree2 (graph5Edge g v0 v4) (graph5Edge g v1 v4) (graph5Edge g v2 v4))
  | .none, .fwd, .fwd =>
      optQuad QgetFast3
        (lookup3 none flagTree3 (graph5Edge g v0 v3) (graph5Edge g v1 v3) (graph5Edge g v2 v3))
        (lookup3 none flagTree3 (graph5Edge g v0 v4) (graph5Edge g v1 v4) (graph5Edge g v2 v4))
  | .none, .fwd, .bwd =>
      optQuad QgetFast4
        (lookup3 none flagTree4 (graph5Edge g v0 v3) (graph5Edge g v1 v3) (graph5Edge g v2 v3))
        (lookup3 none flagTree4 (graph5Edge g v0 v4) (graph5Edge g v1 v4) (graph5Edge g v2 v4))
  | .none, .bwd, .bwd =>
      optQuad QgetFast5
        (lookup3 none flagTree5 (graph5Edge g v0 v3) (graph5Edge g v1 v3) (graph5Edge g v2 v3))
        (lookup3 none flagTree5 (graph5Edge g v0 v4) (graph5Edge g v1 v4) (graph5Edge g v2 v4))
  | .fwd, .fwd, .fwd =>
      optQuad QgetFast6
        (lookup3 none flagTree6 (graph5Edge g v0 v3) (graph5Edge g v1 v3) (graph5Edge g v2 v3))
        (lookup3 none flagTree6 (graph5Edge g v0 v4) (graph5Edge g v1 v4) (graph5Edge g v2 v4))
  | _, _, _ => 0

theorem evalBlk1_6_permute_graph5 (g : Graph5) (p : Perm5) :
    evalBlk1_6 (permute5 p (graph5Adj g)) = evalBlk1_6G g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold evalBlk1_6 evalBlk1_6G permute5
  have he : ∀ i j : Fin 5,
      edgeState (fun a b => graph5Adj g (applyPerm5 p a) (applyPerm5 p b)) i j =
      graph5Edge g (applyPerm5 p i) (applyPerm5 p j) :=
    fun i j => edgeState_graph5Adj g (applyPerm5 p i) (applyPerm5 p j)
  rw [he 0 1, he 0 2, he 1 2, he 0 3, he 1 3, he 2 3, he 0 4, he 1 4, he 2 4]
  have h1 : Qget1 = QgetFast1 := funext fun i => funext fun j => Qget1_eq_fast i j
  have h2 : Qget2 = QgetFast2 := funext fun i => funext fun j => Qget2_eq_fast i j
  have h3 : Qget3 = QgetFast3 := funext fun i => funext fun j => Qget3_eq_fast i j
  have h4 : Qget4 = QgetFast4 := funext fun i => funext fun j => Qget4_eq_fast i j
  have h5 : Qget5 = QgetFast5 := funext fun i => funext fun j => Qget5_eq_fast i j
  have h6 : Qget6 = QgetFast6 := funext fun i => funext fun j => Qget6_eq_fast i j
  rw [h1, h2, h3, h4, h5, h6]; rfl

theorem optQuad_sym {d : Nat} {Q : Fin d → Fin d → Int} (hQ : ∀ i j, Q i j = Q j i)
    (a b : Option (Fin d)) : optQuad Q a b = optQuad Q b a := by
  cases a <;> cases b <;> simp [optQuad]
  exact hQ _ _

theorem evalBlk1_6G_swap34 (g : Graph5) (v0 v1 v2 a b : Fin 5) :
    evalBlk1_6G g v0 v1 v2 b a = evalBlk1_6G g v0 v1 v2 a b := by
  unfold evalBlk1_6G
  cases graph5Edge g v0 v1 <;> cases graph5Edge g v0 v2 <;> cases graph5Edge g v1 v2
  all_goals
    first
    | rfl
    | exact optQuad_sym QgetFast1_sym _ _
    | exact optQuad_sym QgetFast2_sym _ _
    | exact optQuad_sym QgetFast3_sym _ _
    | exact optQuad_sym QgetFast4_sym _ _
    | exact optQuad_sym QgetFast5_sym _ _
    | exact optQuad_sym QgetFast6_sym _ _

/-! ## 5. Exact Orbit-Factored `symEval5Fast` & Equivalence Proof -/

def pairs20 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) := [
  (0, 1, 2, 3, 4), (0, 2, 1, 3, 4), (0, 3, 1, 2, 4), (0, 4, 1, 2, 3),
  (1, 0, 2, 3, 4), (1, 2, 0, 3, 4), (1, 3, 0, 2, 4), (1, 4, 0, 2, 3),
  (2, 0, 1, 3, 4), (2, 1, 0, 3, 4), (2, 3, 0, 1, 4), (2, 4, 0, 1, 3),
  (3, 0, 1, 2, 4), (3, 1, 0, 2, 4), (3, 2, 0, 1, 4), (3, 4, 0, 1, 2),
  (4, 0, 1, 2, 3), (4, 1, 0, 2, 3), (4, 2, 0, 1, 3), (4, 3, 0, 1, 2)
]

def expandS3 (t : Perm5) : List Perm5 :=
  let (v0, v1, a, b, c) := t
  [(v0, v1, a, b, c), (v0, v1, a, c, b), (v0, v1, b, a, c),
   (v0, v1, b, c, a), (v0, v1, c, a, b), (v0, v1, c, b, a)]

theorem allPerms5Lit_eq_pairs20 : allPerms5Lit = pairs20.flatMap expandS3 := by decide

def roots5 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) := [
  (0, 1, 2, 3, 4), (1, 0, 2, 3, 4), (2, 0, 1, 3, 4), (3, 0, 1, 2, 4), (4, 0, 1, 2, 3)
]

def expandS4 (t : Perm5) : List Perm5 :=
  let (r, a, b, c, d) := t
  [(r, a, b, c, d), (r, a, b, d, c), (r, a, c, b, d), (r, a, c, d, b), (r, a, d, b, c), (r, a, d, c, b),
   (r, b, a, c, d), (r, b, a, d, c), (r, b, c, a, d), (r, b, c, d, a), (r, b, d, a, c), (r, b, d, c, a),
   (r, c, a, b, d), (r, c, a, d, b), (r, c, b, a, d), (r, c, b, d, a), (r, c, d, a, b), (r, c, d, b, a),
   (r, d, a, b, c), (r, d, a, c, b), (r, d, b, a, c), (r, d, b, c, a), (r, d, c, a, b), (r, d, c, b, a)]

theorem allPerms5Lit_eq_roots5 : allPerms5Lit = roots5.flatMap expandS4 := by decide

def triples60 : List Perm5 := [
  (0, 1, 2, 3, 4), (0, 1, 3, 2, 4), (0, 1, 4, 2, 3),
  (0, 2, 1, 3, 4), (0, 2, 3, 1, 4), (0, 2, 4, 1, 3),
  (0, 3, 1, 2, 4), (0, 3, 2, 1, 4), (0, 3, 4, 1, 2),
  (0, 4, 1, 2, 3), (0, 4, 2, 1, 3), (0, 4, 3, 1, 2),
  (1, 0, 2, 3, 4), (1, 0, 3, 2, 4), (1, 0, 4, 2, 3),
  (1, 2, 0, 3, 4), (1, 2, 3, 0, 4), (1, 2, 4, 0, 3),
  (1, 3, 0, 2, 4), (1, 3, 2, 0, 4), (1, 3, 4, 0, 2),
  (1, 4, 0, 2, 3), (1, 4, 2, 0, 3), (1, 4, 3, 0, 2),
  (2, 0, 1, 3, 4), (2, 0, 3, 1, 4), (2, 0, 4, 1, 3),
  (2, 1, 0, 3, 4), (2, 1, 3, 0, 4), (2, 1, 4, 0, 3),
  (2, 3, 0, 1, 4), (2, 3, 1, 0, 4), (2, 3, 4, 0, 1),
  (2, 4, 0, 1, 3), (2, 4, 1, 0, 3), (2, 4, 3, 0, 1),
  (3, 0, 1, 2, 4), (3, 0, 2, 1, 4), (3, 0, 4, 1, 2),
  (3, 1, 0, 2, 4), (3, 1, 2, 0, 4), (3, 1, 4, 0, 2),
  (3, 2, 0, 1, 4), (3, 2, 1, 0, 4), (3, 2, 4, 0, 1),
  (3, 4, 0, 1, 2), (3, 4, 1, 0, 2), (3, 4, 2, 0, 1),
  (4, 0, 1, 2, 3), (4, 0, 2, 1, 3), (4, 0, 3, 1, 2),
  (4, 1, 0, 2, 3), (4, 1, 2, 0, 3), (4, 1, 3, 0, 2),
  (4, 2, 0, 1, 3), (4, 2, 1, 0, 3), (4, 2, 3, 0, 1),
  (4, 3, 0, 1, 2), (4, 3, 1, 0, 2), (4, 3, 2, 0, 1)
]

def expandS2 (t : Perm5) : List Perm5 :=
  let (v0, v1, v2, a, b) := t
  [(v0, v1, v2, a, b), (v0, v1, v2, b, a)]

theorem allPerms5Lit_eq_triples60 : allPerms5Lit = triples60.flatMap expandS2 := by decide

theorem sumListInt_append (xs ys : List Int) :
    sumListInt (xs ++ ys) = sumListInt xs + sumListInt ys := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x rest ih => simp [sumListInt, ih, Int.add_assoc]

theorem sumListInt_map_add {α : Type} (xs : List α) (f g : α → Int) :
    sumListInt (xs.map fun x => f x + g x) = sumListInt (xs.map f) + sumListInt (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, sumListInt, ih]
    omega

theorem sumListInt_map_mul {α : Type} (c : Int) (xs : List α) (f : α → Int) :
    sumListInt (xs.map fun x => c * f x) = c * sumListInt (xs.map f) := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x rest ih =>
    simp only [List.map_cons, sumListInt, ih, Int.mul_add]

theorem sumListInt_flatMap {α β : Type} (xs : List α) (expand : α → List β) (f : β → Int) :
    sumListInt ((xs.flatMap expand).map f) = sumListInt (xs.map fun x => sumListInt ((expand x).map f)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.map_append, sumListInt_append, List.map_cons, sumListInt, ih]

def sumOutreg20 (g : Graph5) : Int :=
  sumListInt (pairs20.map fun (v0, v1, a, b, c) => evalOutregG g v0 v1 a b c)

def sumBlk0_15 (g : Graph5) : Int :=
  sumListInt (roots5.map fun (r, a, b, c, d) =>
    evalBlk0G g r a b c d + evalBlk0G g r a c b d + evalBlk0G g r a d b c)

def sumBlk1_6_60 (g : Graph5) : Int :=
  sumListInt (triples60.map fun (v0, v1, v2, a, b) => evalBlk1_6G g v0 v1 v2 a b)

/-- Orbit-factored pure-Int evaluation (~10x faster than raw 120-perm loop, proved identically equal!). -/
def symEval5Fast (g : Graph5) : Int :=
  6 * sumOutreg20 g + 10000 * (8 * sumBlk0_15 g + 2 * sumBlk1_6_60 g)

theorem sum_expandS3_outreg (g : Graph5) (t : Perm5) :
    sumListInt ((expandS3 t).map fun p => evalOutregG g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) =
    6 * evalOutregG g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  rcases t with ⟨v0, v1, a, b, c⟩
  simp only [expandS3, List.map_cons, List.map_nil, sumListInt]
  have h1 : evalOutregG g v0 v1 a c b = evalOutregG g v0 v1 a b c := evalOutregG_swap34 g v0 v1 a b c
  have h2 : evalOutregG g v0 v1 b a c = evalOutregG g v0 v1 a b c := evalOutregG_swap23 g v0 v1 a b c
  have h3 : evalOutregG g v0 v1 b c a = evalOutregG g v0 v1 a b c := by
    rw [evalOutregG_swap34 g v0 v1 b a c, h2]
  have h4 : evalOutregG g v0 v1 c a b = evalOutregG g v0 v1 a b c := by
    rw [evalOutregG_swap23 g v0 v1 a c b, h1]
  have h5 : evalOutregG g v0 v1 c b a = evalOutregG g v0 v1 a b c := by
    rw [evalOutregG_swap34 g v0 v1 c a b, h4]
  rw [h1, h2, h3, h4, h5]
  omega

theorem sum_expandS4_blk0 (g : Graph5) (t : Perm5) :
    sumListInt ((expandS4 t).map fun p => evalBlk0G g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) =
    8 * (evalBlk0G g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 +
         evalBlk0G g t.1 t.2.1 t.2.2.2.1 t.2.2.1 t.2.2.2.2 +
         evalBlk0G g t.1 t.2.1 t.2.2.2.2 t.2.2.1 t.2.2.2.1) := by
  rcases t with ⟨r, a, b, c, d⟩
  simp only [expandS4, List.map_cons, List.map_nil, sumListInt]
  -- Group 1: {(a,b), (c,d)}
  have g1_2 : evalBlk0G g r a b d c = evalBlk0G g r a b c d := evalBlk0G_swap34 g r a b c d
  have g1_3 : evalBlk0G g r b a c d = evalBlk0G g r a b c d := evalBlk0G_swap12 g r a b c d
  have g1_4 : evalBlk0G g r b a d c = evalBlk0G g r a b c d := by rw [evalBlk0G_swap34, evalBlk0G_swap12]
  have g1_5 : evalBlk0G g r c d a b = evalBlk0G g r a b c d := evalBlk0G_swapPairs g r a b c d
  have g1_6 : evalBlk0G g r c d b a = evalBlk0G g r a b c d := by rw [evalBlk0G_swap34, evalBlk0G_swapPairs]
  have g1_7 : evalBlk0G g r d c a b = evalBlk0G g r a b c d := by rw [evalBlk0G_swap12, evalBlk0G_swapPairs]
  have g1_8 : evalBlk0G g r d c b a = evalBlk0G g r a b c d := by rw [evalBlk0G_swap34, evalBlk0G_swap12, evalBlk0G_swapPairs]
  -- Group 2: {(a,c), (b,d)}
  have g2_2 : evalBlk0G g r a c d b = evalBlk0G g r a c b d := evalBlk0G_swap34 g r a c b d
  have g2_3 : evalBlk0G g r c a b d = evalBlk0G g r a c b d := evalBlk0G_swap12 g r a c b d
  have g2_4 : evalBlk0G g r c a d b = evalBlk0G g r a c b d := by rw [evalBlk0G_swap34, evalBlk0G_swap12]
  have g2_5 : evalBlk0G g r b d a c = evalBlk0G g r a c b d := evalBlk0G_swapPairs g r a c b d
  have g2_6 : evalBlk0G g r b d c a = evalBlk0G g r a c b d := by rw [evalBlk0G_swap34, evalBlk0G_swapPairs]
  have g2_7 : evalBlk0G g r d b a c = evalBlk0G g r a c b d := by rw [evalBlk0G_swap12, evalBlk0G_swapPairs]
  have g2_8 : evalBlk0G g r d b c a = evalBlk0G g r a c b d := by rw [evalBlk0G_swap34, evalBlk0G_swap12, evalBlk0G_swapPairs]
  -- Group 3: {(a,d), (b,c)}
  have g3_2 : evalBlk0G g r a d c b = evalBlk0G g r a d b c := evalBlk0G_swap34 g r a d b c
  have g3_3 : evalBlk0G g r d a b c = evalBlk0G g r a d b c := evalBlk0G_swap12 g r a d b c
  have g3_4 : evalBlk0G g r d a c b = evalBlk0G g r a d b c := by rw [evalBlk0G_swap34, evalBlk0G_swap12]
  have g3_5 : evalBlk0G g r b c a d = evalBlk0G g r a d b c := evalBlk0G_swapPairs g r a d b c
  have g3_6 : evalBlk0G g r b c d a = evalBlk0G g r a d b c := by rw [evalBlk0G_swap34, evalBlk0G_swapPairs]
  have g3_7 : evalBlk0G g r c b a d = evalBlk0G g r a d b c := by rw [evalBlk0G_swap12, evalBlk0G_swapPairs]
  have g3_8 : evalBlk0G g r c b d a = evalBlk0G g r a d b c := by rw [evalBlk0G_swap34, evalBlk0G_swap12, evalBlk0G_swapPairs]
  rw [g1_2, g1_3, g1_4, g1_5, g1_6, g1_7, g1_8,
      g2_2, g2_3, g2_4, g2_5, g2_6, g2_7, g2_8,
      g3_2, g3_3, g3_4, g3_5, g3_6, g3_7, g3_8]
  omega

theorem sum_expandS2_blk1_6 (g : Graph5) (t : Perm5) :
    sumListInt ((expandS2 t).map fun p => evalBlk1_6G g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) =
    2 * evalBlk1_6G g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  rcases t with ⟨v0, v1, v2, a, b⟩
  simp only [expandS2, List.map_cons, List.map_nil, sumListInt]
  rw [evalBlk1_6G_swap34 g v0 v1 v2 a b]
  omega

/-- Exact identity connecting raw `symEval5 (graph5Adj g)` to the 10x faster orbit-factored `symEval5Fast g`! -/
theorem symEval5_eq_fast (g : Graph5) : symEval5 (graph5Adj g) = symEval5Fast g := by
  unfold symEval5 eval5
  rw [sumListInt_map_add, sumListInt_map_mul, sumListInt_map_add]
  -- Outreg component
  have hOut : sumListInt (allPerms5Lit.map fun p => evalOutreg (permute5 p (graph5Adj g))) = 6 * sumOutreg20 g := by
    have hm : (allPerms5Lit.map fun p => evalOutreg (permute5 p (graph5Adj g))) =
              (allPerms5Lit.map fun p => evalOutregG g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
      List.map_congr_left fun p _ => evalOutreg_permute_graph5 g p
    rw [hm, allPerms5Lit_eq_pairs20, sumListInt_flatMap]
    have hm2 : (pairs20.map fun t => sumListInt ((expandS3 t).map fun p => evalOutregG g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) =
               (pairs20.map fun t => 6 * evalOutregG g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) :=
      List.map_congr_left fun t _ => sum_expandS3_outreg g t
    rw [hm2, sumListInt_map_mul]
    rfl
  -- Block 0 component
  have hB0 : sumListInt (allPerms5Lit.map fun p => evalBlk0 (permute5 p (graph5Adj g))) = 8 * sumBlk0_15 g := by
    have hm : (allPerms5Lit.map fun p => evalBlk0 (permute5 p (graph5Adj g))) =
              (allPerms5Lit.map fun p => evalBlk0G g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
      List.map_congr_left fun p _ => evalBlk0_permute_graph5 g p
    rw [hm, allPerms5Lit_eq_roots5, sumListInt_flatMap]
    have hm2 : (roots5.map fun t => sumListInt ((expandS4 t).map fun p => evalBlk0G g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) =
               (roots5.map fun t => 8 * (evalBlk0G g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 +
                                          evalBlk0G g t.1 t.2.1 t.2.2.2.1 t.2.2.1 t.2.2.2.2 +
                                          evalBlk0G g t.1 t.2.1 t.2.2.2.2 t.2.2.1 t.2.2.2.1)) :=
      List.map_congr_left fun t _ => sum_expandS4_blk0 g t
    rw [hm2, sumListInt_map_mul]
    rfl
  -- Blocks 1..6 component
  have hB16 : sumListInt (allPerms5Lit.map fun p => evalBlk1_6 (permute5 p (graph5Adj g))) = 2 * sumBlk1_6_60 g := by
    have hm : (allPerms5Lit.map fun p => evalBlk1_6 (permute5 p (graph5Adj g))) =
              (allPerms5Lit.map fun p => evalBlk1_6G g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
      List.map_congr_left fun p _ => evalBlk1_6_permute_graph5 g p
    rw [hm, allPerms5Lit_eq_triples60, sumListInt_flatMap]
    have hm2 : (triples60.map fun t => sumListInt ((expandS2 t).map fun p => evalBlk1_6G g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) =
               (triples60.map fun t => 2 * evalBlk1_6G g t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) :=
      List.map_congr_left fun t _ => sum_expandS2_blk1_6 g t
    rw [hm2, sumListInt_map_mul]
    rfl
  rw [hOut, hB0, hB16]
  rfl

def checkHostMarginFast (i : Nat) : Bool :=
  decide (symEval5Fast (hostGraph i) < 0)

theorem hostAdj_neg_of_checkFast (hi : Fin 317) (h : checkHostMarginFast hi.val = true) :
    symEval5 (hostAdj hi) < 0 := by
  unfold hostAdj
  rw [symEval5_eq_fast]
  exact of_decide_eq_true h

end CHCLean
