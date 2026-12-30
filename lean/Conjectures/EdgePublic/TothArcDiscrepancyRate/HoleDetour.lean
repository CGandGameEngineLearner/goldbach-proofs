import Mathlib

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.HoleDetour

/-!
Section 4.1 of the Toth large-scale cycles paper:
1. 2-cycle parity proof on `ℤ^d` (`d ≥ 2`): for any finite `l1`-connected set `H` with
   `l1`-connected complement, the outer boundary `S_H` is `linfDist ≤ 1` connected.
2. Hole filling `H_C` for step-8 blocked components `C` via `L^∞`-4-neighborhoods `D_C`,
   disjointness/nesting of filled sets, maximal filled sets, rerouting map `ψ`,
   and blocked-avoiding simple `l1` detour paths `Γ_e` with explicit reach bounds.
-/

abbrev ZPt (d : ℕ) : Type := Fin d → ℤ

def linfDist {d : ℕ} (u v : ZPt d) : ℕ :=
  Finset.univ.sup (fun i : Fin d => (u i - v i).natAbs)

def eVec {d : ℕ} (i : Fin d) : ZPt d := fun j => if j = i then 1 else 0

def stepDir {d : ℕ} (s : Fin d × Bool) : ZPt d :=
  if s.2 then eVec s.1 else -eVec s.1

def l1Adj {d : ℕ} (u v : ZPt d) : Prop :=
  ∃ s : Fin d × Bool, v = u + stepDir s

instance {d : ℕ} (u v : ZPt d) : Decidable (l1Adj u v) := by
  unfold l1Adj
  infer_instance

theorem linfDist_self {d : ℕ} (u : ZPt d) : linfDist u u = 0 := by
  simp [linfDist]

theorem linfDist_comm {d : ℕ} (u v : ZPt d) : linfDist u v = linfDist v u := by
  unfold linfDist
  congr 1; funext i
  rw [← Int.natAbs_neg, neg_sub]

theorem linfDist_triangle {d : ℕ} (u v w : ZPt d) :
    linfDist u w ≤ linfDist u v + linfDist v w := by
  unfold linfDist
  rw [Finset.sup_le_iff]
  intro i _
  have h1 : (u i - w i).natAbs ≤ (u i - v i).natAbs + (v i - w i).natAbs := by
    have : u i - w i = (u i - v i) + (v i - w i) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  have h2 := Finset.le_sup (f := fun j : Fin d => (u j - v j).natAbs) (Finset.mem_univ i)
  have h3 := Finset.le_sup (f := fun j : Fin d => (v j - w j).natAbs) (Finset.mem_univ i)
  omega

theorem eq_of_linfDist_eq_zero {d : ℕ} {u v : ZPt d} (h : linfDist u v = 0) : u = v := by
  funext i
  have hi : (u i - v i).natAbs ≤ 0 := by
    rw [← h]
    exact Finset.le_sup (f := fun j => (u j - v j).natAbs) (Finset.mem_univ i)
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi))

theorem linfDist_add_stepDir {d : ℕ} (u : ZPt d) (s : Fin d × Bool) :
    linfDist u (u + stepDir s) ≤ 1 := by
  unfold linfDist
  rw [Finset.sup_le_iff]
  intro i _
  rcases s with ⟨j, b⟩
  cases b <;> by_cases hij : i = j <;> simp [stepDir, eVec, hij]

theorem l1Adj_symm {d : ℕ} {u v : ZPt d} (h : l1Adj u v) : l1Adj v u := by
  rcases h with ⟨⟨i, b⟩, rfl⟩
  refine ⟨⟨i, !b⟩, ?_⟩
  funext j
  cases b <;> by_cases hj : j = i <;> simp [stepDir, eVec, hj]

theorem l1Adj_linfDist {d : ℕ} {u v : ZPt d} (h : l1Adj u v) : linfDist u v ≤ 1 := by
  rcases h with ⟨s, rfl⟩
  exact linfDist_add_stepDir u s

theorem l1Adj_ne {d : ℕ} {u v : ZPt d} (h : l1Adj u v) : u ≠ v := by
  rcases h with ⟨⟨i, b⟩, rfl⟩
  intro heq
  have hi := congrFun heq i
  cases b <;> simp [stepDir, eVec] at hi

def boxZ (d : ℕ) (z : ZPt d) (r : ℕ) : Finset (ZPt d) :=
  Fintype.piFinset (fun i : Fin d => Finset.Icc (z i - (r : ℤ)) (z i + (r : ℤ)))

theorem mem_boxZ_iff {d : ℕ} (z y : ZPt d) (r : ℕ) :
    y ∈ boxZ d z r ↔ linfDist z y ≤ r := by
  simp only [boxZ, Fintype.mem_piFinset, Finset.mem_Icc, linfDist, Finset.sup_le_iff,
    Finset.mem_univ, true_implies]
  constructor
  · intro h i; have hi := h i; omega
  · intro h i; have hi := h i; omega

/-! ### Undirected edges, boundary equivalence classes, and 2-cycle parity -/

abbrev ZEdge (d : ℕ) : Type := ZPt d × Fin d

def edgeOfStep {d : ℕ} (x : ZPt d) (s : Fin d × Bool) : ZEdge d :=
  if s.2 then (x, s.1) else (x - eVec s.1, s.1)

def isBdryEdge {d : ℕ} (H : Finset (ZPt d)) (e : ZEdge d) : Bool :=
  xor (decide (e.1 ∈ H)) (decide (e.1 + eVec e.2 ∈ H))

theorem edgeOfStep_rev {d : ℕ} (x : ZPt d) (s : Fin d × Bool) :
    edgeOfStep (x + stepDir s) (s.1, !s.2) = edgeOfStep x s := by
  rcases s with ⟨i, b⟩
  cases b <;> simp only [edgeOfStep, stepDir, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, Prod.mk.injEq, and_true]
  · funext j; simp [eVec, sub_eq_add_neg]
  · funext j; simp [eVec]

theorem isBdryEdge_edgeOfStep {d : ℕ} (H : Finset (ZPt d)) (x : ZPt d) (s : Fin d × Bool) :
    isBdryEdge H (edgeOfStep x s) = xor (decide (x ∈ H)) (decide (x + stepDir s ∈ H)) := by
  rcases s with ⟨i, b⟩
  cases b
  · simp only [edgeOfStep, stepDir, Bool.false_eq_true, ↓reduceIte, isBdryEdge]
    have h1 : x - eVec i + eVec i = x := sub_add_cancel x (eVec i)
    have h2 : x + -eVec i = x - eVec i := (sub_eq_add_neg x (eVec i)).symm
    rw [h1, h2, Bool.xor_comm]
  · simp [edgeOfStep, stepDir, isBdryEdge]

/-- The 4 undirected edges of the unit 2-square spanned by `(y, i, j)`. -/
def sqEdges {d : ℕ} (y : ZPt d) (i j : Fin d) : Finset (ZEdge d) :=
  {(y, i), (y + eVec i, j), (y + eVec j, i), (y, j)}

def bdryAdj {d : ℕ} (H : Finset (ZPt d)) (e₁ e₂ : ZEdge d) : Prop :=
  isBdryEdge H e₁ = true ∧ isBdryEdge H e₂ = true ∧
  ∃ (y : ZPt d) (i j : Fin d), i ≠ j ∧ e₁ ∈ sqEdges y i j ∧ e₂ ∈ sqEdges y i j

def bdryEquiv {d : ℕ} (H : Finset (ZPt d)) : ZEdge d → ZEdge d → Prop :=
  Relation.EqvGen (bdryAdj H)

theorem bdryEquiv_isBdry {d : ℕ} {H : Finset (ZPt d)} {e₁ e₂ : ZEdge d}
    (h : bdryEquiv H e₁ e₂) : isBdryEdge H e₁ = true ↔ isBdryEdge H e₂ = true := by
  induction h with
  | rel a b hab => exact ⟨fun _ => hab.2.1, fun _ => hab.1⟩
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

theorem sqEdges_bdry_xor_false {d : ℕ} (H : Finset (ZPt d)) (y : ZPt d) (i j : Fin d) :
    xor (xor (isBdryEdge H (y, i)) (isBdryEdge H (y + eVec i, j)))
      (xor (isBdryEdge H (y + eVec j, i)) (isBdryEdge H (y, j))) = false := by
  have hcomm : y + eVec i + eVec j = y + eVec j + eVec i := by
    funext k; simp [eVec]; ring
  simp only [isBdryEdge, hcomm]
  generalize decide (y ∈ H) = a
  generalize decide (y + eVec i ∈ H) = b
  generalize decide (y + eVec j ∈ H) = c
  generalize decide (y + eVec j + eVec i ∈ H) = w
  cases a <;> cases b <;> cases c <;> cases w <;> decide

noncomputable def inBdryClass {d : ℕ} (H : Finset (ZPt d)) (e₀ e : ZEdge d) : Bool := by
  classical exact decide (bdryEquiv H e₀ e)

theorem inBdryClass_eq_false_of_not_bdry {d : ℕ} {H : Finset (ZPt d)} {e₀ e : ZEdge d}
    (he₀ : isBdryEdge H e₀ = true) (he : isBdryEdge H e = false) :
    inBdryClass H e₀ e = false := by
  classical
  simp only [inBdryClass, decide_eq_false_iff_not]
  intro hEq
  have htr := (bdryEquiv_isBdry hEq).mp he₀
  rw [he] at htr
  cases htr

theorem sqEdges_class_xor_false {d : ℕ} (H : Finset (ZPt d)) {e₀ : ZEdge d}
    (he₀ : isBdryEdge H e₀ = true) (y : ZPt d) (i j : Fin d) (hij : i ≠ j) :
    xor (xor (inBdryClass H e₀ (y, i)) (inBdryClass H e₀ (y + eVec i, j)))
      (xor (inBdryClass H e₀ (y + eVec j, i)) (inBdryClass H e₀ (y, j))) = false := by
  classical
  have hsame : ∀ e₁ e₂ : ZEdge d, e₁ ∈ sqEdges y i j → e₂ ∈ sqEdges y i j →
      isBdryEdge H e₁ = true → isBdryEdge H e₂ = true →
      inBdryClass H e₀ e₁ = inBdryClass H e₀ e₂ := by
    intro e₁ e₂ h1 h2 hb1 hb2
    have hadj : bdryEquiv H e₁ e₂ := Relation.EqvGen.rel e₁ e₂ ⟨hb1, hb2, y, i, j, hij, h1, h2⟩
    simp only [inBdryClass, decide_eq_decide]
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ h hadj,
      fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hadj)⟩
  by_cases hex : ∃ e ∈ sqEdges y i j, inBdryClass H e₀ e = true
  · rcases hex with ⟨e', he'mem, he'in⟩
    have he'b : isBdryEdge H e' = true := by
      cases hb : isBdryEdge H e' with
      | true => rfl
      | false =>
        have hf := inBdryClass_eq_false_of_not_bdry he₀ hb
        rw [hf] at he'in; cases he'in
    have hall : ∀ e ∈ sqEdges y i j, inBdryClass H e₀ e = isBdryEdge H e := by
      intro e he
      cases hb : isBdryEdge H e with
      | false => exact inBdryClass_eq_false_of_not_bdry he₀ hb
      | true => rw [← he'in]; exact hsame e e' he he'mem hb he'b
    have m1 : (y, i) ∈ sqEdges y i j := by simp [sqEdges]
    have m2 : (y + eVec i, j) ∈ sqEdges y i j := by simp [sqEdges]
    have m3 : (y + eVec j, i) ∈ sqEdges y i j := by simp [sqEdges]
    have m4 : (y, j) ∈ sqEdges y i j := by simp [sqEdges]
    rw [hall _ m1, hall _ m2, hall _ m3, hall _ m4]
    exact sqEdges_bdry_xor_false H y i j
  · push Not at hex
    have hall : ∀ e ∈ sqEdges y i j, inBdryClass H e₀ e = false := by
      intro e he
      cases h : inBdryClass H e₀ e with
      | false => rfl
      | true => exact absurd h (hex e he)
    have m1 : (y, i) ∈ sqEdges y i j := by simp [sqEdges]
    have m2 : (y + eVec i, j) ∈ sqEdges y i j := by simp [sqEdges]
    have m3 : (y + eVec j, i) ∈ sqEdges y i j := by simp [sqEdges]
    have m4 : (y, j) ∈ sqEdges y i j := by simp [sqEdges]
    rw [hall _ m1, hall _ m2, hall _ m3, hall _ m4]
    decide

/-! ### Walk parity in `ℤ^d` and cancellation/commutation of steps -/

def walkEnd {d : ℕ} (x : ZPt d) : List (Fin d × Bool) → ZPt d
  | [] => x
  | s :: rest => walkEnd (x + stepDir s) rest

theorem walkEnd_append {d : ℕ} (x : ZPt d) (w₁ w₂ : List (Fin d × Bool)) :
    walkEnd x (w₁ ++ w₂) = walkEnd (walkEnd x w₁) w₂ := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons s rest ih => exact ih (x + stepDir s)

theorem walkEnd_shift {d : ℕ} (x y : ZPt d) (w : List (Fin d × Bool)) :
    walkEnd (x + y) w = walkEnd x w + y := by
  induction w generalizing x with
  | nil => rfl
  | cons s rest ih =>
    simp only [walkEnd]
    have : x + y + stepDir s = (x + stepDir s) + y := by funext k; simp; ring
    rw [this, ih]

noncomputable def walkClassXor {d : ℕ} (H : Finset (ZPt d)) (e₀ : ZEdge d) (x : ZPt d) :
    List (Fin d × Bool) → Bool
  | [] => false
  | s :: rest => xor (inBdryClass H e₀ (edgeOfStep x s)) (walkClassXor H e₀ (x + stepDir s) rest)

theorem walkClassXor_append {d : ℕ} (H : Finset (ZPt d)) (e₀ : ZEdge d) (x : ZPt d)
    (w₁ w₂ : List (Fin d × Bool)) :
    walkClassXor H e₀ x (w₁ ++ w₂) =
      xor (walkClassXor H e₀ x w₁) (walkClassXor H e₀ (walkEnd x w₁) w₂) := by
  induction w₁ generalizing x with
  | nil => simp [walkClassXor, walkEnd]
  | cons s rest ih =>
    simp only [List.cons_append, walkClassXor, walkEnd, ih, Bool.xor_assoc]

theorem walkClassXor_cancel {d : ℕ} (H : Finset (ZPt d)) (e₀ : ZEdge d) (x : ZPt d)
    (i : Fin d) (b : Bool) (rest : List (Fin d × Bool)) :
    walkClassXor H e₀ x ((i, b) :: (i, !b) :: rest) = walkClassXor H e₀ x rest := by
  have hback : x + stepDir (i, b) + stepDir (i, !b) = x := by
    funext k; cases b <;> by_cases hk : k = i <;> simp [stepDir, eVec, hk]
  rw [walkClassXor, walkClassXor, edgeOfStep_rev x (i, b), hback, ← Bool.xor_assoc,
    Bool.xor_self, Bool.false_xor]

theorem walkEnd_cancel {d : ℕ} (x : ZPt d) (i : Fin d) (b : Bool) (rest : List (Fin d × Bool)) :
    walkEnd x ((i, b) :: (i, !b) :: rest) = walkEnd x rest := by
  have hback : x + stepDir (i, b) + stepDir (i, !b) = x := by
    funext k; cases b <;> by_cases hk : k = i <;> simp [stepDir, eVec, hk]
  simp only [walkEnd, hback]

theorem walkEnd_swap {d : ℕ} (x : ZPt d) (s₁ s₂ : Fin d × Bool) (rest : List (Fin d × Bool)) :
    walkEnd x (s₁ :: s₂ :: rest) = walkEnd x (s₂ :: s₁ :: rest) := by
  have hcomm : x + stepDir s₁ + stepDir s₂ = x + stepDir s₂ + stepDir s₁ := by
    funext k; simp; ring
  simp only [walkEnd, hcomm]

theorem walkClassXor_swap_ne {d : ℕ} (H : Finset (ZPt d)) {e₀ : ZEdge d}
    (he₀ : isBdryEdge H e₀ = true) (x : ZPt d) {i j : Fin d} (hij : i ≠ j)
    (b₁ b₂ : Bool) (rest : List (Fin d × Bool)) :
    walkClassXor H e₀ x ((i, b₁) :: (j, b₂) :: rest) =
      walkClassXor H e₀ x ((j, b₂) :: (i, b₁) :: rest) := by
  have hcomm : x + stepDir (i, b₁) + stepDir (j, b₂) = x + stepDir (j, b₂) + stepDir (i, b₁) := by
    funext k; simp; ring
  simp only [walkClassXor, hcomm, ← Bool.xor_assoc]
  congr 1
  -- Identify the corner y of the unit 2-square spanned by (i, j)
  let y : ZPt d := x - (if b₁ then 0 else eVec i) - (if b₂ then 0 else eVec j)
  have hsq := sqEdges_class_xor_false H he₀ y i j hij
  have heq_edges :
      xor (inBdryClass H e₀ (edgeOfStep x (i, b₁)))
        (inBdryClass H e₀ (edgeOfStep (x + stepDir (i, b₁)) (j, b₂))) =
      xor (inBdryClass H e₀ (edgeOfStep x (j, b₂)))
        (inBdryClass H e₀ (edgeOfStep (x + stepDir (j, b₂)) (i, b₁))) := by
    have hxor_iff : ∀ a₁ a₂ a₃ a₄ : Bool,
        xor (xor a₁ a₂) (xor a₃ a₄) = false → xor a₁ a₂ = xor a₃ a₄ := by
      intro a₁ a₂ a₃ a₄ h; cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> simp_all
    have h12 : ∀ a₁ a₂ a₃ a₄ : Bool,
        xor (xor a₁ a₂) (xor a₃ a₄) = false → xor a₁ a₄ = xor a₂ a₃ := by
      intro a₁ a₂ a₃ a₄ h; cases a₁ <;> cases a₂ <;> cases a₃ <;> cases a₄ <;> simp_all
    cases b₁ <;> cases b₂
    · -- (-i, -j): edges are (y+e_j, i), (y, j) vs (y+e_i, j), (y, i)
      have e1 : edgeOfStep x (i, false) = (y + eVec j, i) := by
        simp only [edgeOfStep, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]
      have e2 : edgeOfStep (x + stepDir (i, false)) (j, false) = (y, j) := by
        simp only [edgeOfStep, stepDir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]; ring
      have e3 : edgeOfStep x (j, false) = (y + eVec i, j) := by
        simp only [edgeOfStep, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]; ring
      have e4 : edgeOfStep (x + stepDir (j, false)) (i, false) = (y, i) := by
        simp only [edgeOfStep, stepDir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]; ring
      rw [e1, e2, e3, e4]
      have := hxor_iff _ _ _ _ hsq
      rw [Bool.xor_comm (inBdryClass H e₀ (y + eVec i, j)), ← this]
    · -- (-i, +j): edges are (y, i), (y, j) vs (y+e_i, j), (y+e_j, i)
      have e1 : edgeOfStep x (i, false) = (y, i) := by
        simp only [edgeOfStep, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]
      have e2 : edgeOfStep (x + stepDir (i, false)) (j, true) = (y, j) := by
        simp only [edgeOfStep, stepDir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]; ring
      have e3 : edgeOfStep x (j, true) = (y + eVec i, j) := by
        simp only [edgeOfStep, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]
      have e4 : edgeOfStep (x + stepDir (j, true)) (i, false) = (y + eVec j, i) := by
        simp only [edgeOfStep, stepDir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]; ring
      rw [e1, e2, e3, e4]
      exact h12 _ _ _ _ hsq
    · -- (+i, -j): edges are (y+e_j, i), (y+e_i, j) vs (y, j), (y, i)
      have e1 : edgeOfStep x (i, true) = (y + eVec j, i) := by
        simp only [edgeOfStep, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]
      have e2 : edgeOfStep (x + stepDir (i, true)) (j, false) = (y + eVec i, j) := by
        simp only [edgeOfStep, stepDir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]; ring
      have e3 : edgeOfStep x (j, false) = (y, j) := by
        simp only [edgeOfStep, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]
      have e4 : edgeOfStep (x + stepDir (j, false)) (i, true) = (y, i) := by
        simp only [edgeOfStep, stepDir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]; ring
      rw [e1, e2, e3, e4]
      rw [Bool.xor_comm (inBdryClass H e₀ (y + eVec j, i)),
        Bool.xor_comm (inBdryClass H e₀ (y, j))]
      exact (h12 _ _ _ _ hsq).symm
    · -- (+i, +j): edges are (y, i), (y+e_i, j) vs (y, j), (y+e_j, i)
      have e1 : edgeOfStep x (i, true) = (y, i) := by
        simp only [edgeOfStep, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]
      have e2 : edgeOfStep (x + stepDir (i, true)) (j, true) = (y + eVec i, j) := by
        simp only [edgeOfStep, stepDir, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]
      have e3 : edgeOfStep x (j, true) = (y, j) := by
        simp only [edgeOfStep, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]
      have e4 : edgeOfStep (x + stepDir (j, true)) (i, true) = (y + eVec j, i) := by
        simp only [edgeOfStep, stepDir, ↓reduceIte, Prod.mk.injEq, and_true, y]
        funext k; simp [eVec]
      rw [e1, e2, e3, e4, Bool.xor_comm (inBdryClass H e₀ (y, j))]
      exact hxor_iff _ _ _ _ hsq
  exact heq_edges

private theorem walkEnd_coord_mem_opp {d : ℕ} (x : ZPt d) (i : Fin d) (b : Bool)
    (rest : List (Fin d × Bool)) (hclosed : walkEnd x ((i, b) :: rest) = x) :
    (i, !b) ∈ rest := by
  by_contra hnot
  -- Along rest, coordinate i only moves in direction b (or 0), never !b
  have hmono : ∀ (y : ZPt d) (L : List (Fin d × Bool)), (i, !b) ∉ L →
      if b then y i ≤ walkEnd y L i else walkEnd y L i ≤ y i := by
    intro y L hL
    induction L generalizing y with
    | nil => cases b <;> simp [walkEnd]
    | cons s tail ih =>
      have hne : s ≠ (i, !b) := fun h => hL (h ▸ List.mem_cons_self)
      have htail : (i, !b) ∉ tail := fun h => hL (List.mem_cons_of_mem s h)
      have hstep := ih (y + stepDir s) htail
      rcases s with ⟨j, b'⟩
      by_cases hji : j = i
      · subst hji
        have hb' : b' = b := by
          cases b <;> cases b' <;> simp_all
        subst b'
        cases b <;> simp only [walkEnd, ↓reduceIte, Bool.false_eq_true] at hstep ⊢
        · have : (y + stepDir (j, false)) j = y j - 1 := by simp [stepDir, eVec, sub_eq_add_neg]
          omega
        · have : (y + stepDir (j, true)) j = y j + 1 := by simp [stepDir, eVec]
          omega
      · have hzero : (y + stepDir (j, b')) i = y i := by
          cases b' <;> simp [stepDir, eVec, Ne.symm hji]
        cases b <;> simp only [walkEnd, ↓reduceIte, Bool.false_eq_true] at hstep ⊢ <;> omega
  have h1 := hmono (x + stepDir (i, b)) rest hnot
  have h2 : walkEnd (x + stepDir (i, b)) rest i = x i := congrFun hclosed i
  rw [h2] at h1
  cases b
  · have : (x + stepDir (i, false)) i = x i - 1 := by simp [stepDir, eVec, sub_eq_add_neg]
    simp only [Bool.false_eq_true, ↓reduceIte] at h1; omega
  · have : (x + stepDir (i, true)) i = x i + 1 := by simp [stepDir, eVec]
    simp only [↓reduceIte] at h1; omega

/-- 2-cycle parity theorem: any closed `l1`-walk in `ℤ^d` crosses every boundary-edge
equivalence class an even number of times. -/
theorem closedWalk_classXor_false {d : ℕ} (H : Finset (ZPt d)) {e₀ : ZEdge d}
    (he₀ : isBdryEdge H e₀ = true) :
    ∀ (n : ℕ) (x : ZPt d) (w : List (Fin d × Bool)),
      w.length = n → walkEnd x w = x → walkClassXor H e₀ x w = false := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x w hlen hclosed
    cases w with
    | nil => rfl
    | cons s rest =>
      rcases s with ⟨i, b⟩
      have hmem : (i, !b) ∈ rest := walkEnd_coord_mem_opp x i b rest hclosed
      -- Split rest = pre ++ (i, !b) :: suf and move (i, !b) leftward until it cancels an (i, b)
      obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hmem
      -- Auxiliary induction on pre.length: given (i, b) :: pre ++ (i, !b) :: suf closed, xor = false
      have hmove : ∀ (k : ℕ) (pre' suf' : List (Fin d × Bool)),
          pre'.length = k →
          ((i, b) :: (pre' ++ (i, !b) :: suf')).length = n →
          walkEnd x ((i, b) :: (pre' ++ (i, !b) :: suf')) = x →
          walkClassXor H e₀ x ((i, b) :: (pre' ++ (i, !b) :: suf')) = false := by
        intro k
        induction k with
        | zero =>
          intro pre' suf' hk hlen' hcl'
          have hp : pre' = [] := List.eq_nil_of_length_eq_zero hk
          subst hp
          simp only [List.nil_append] at hlen' hcl' ⊢
          rw [walkClassXor_cancel]
          rw [walkEnd_cancel] at hcl'
          exact ih suf'.length (by simp at hlen'; omega) x suf' rfl hcl'
        | succ k' ihk =>
          intro pre' suf' hk hlen' hcl'
          -- Peel the last element of pre'
          have hne : pre' ≠ [] := by intro h; subst h; simp at hk
          let init := pre'.dropLast
          let last := pre'.getLast hne
          have hpre_eq : pre' = init ++ [last] := (List.dropLast_append_getLast hne).symm
          have hinit_len : init.length = k' := by
            dsimp only [init]; rw [List.length_dropLast]; omega
          rw [hpre_eq, List.append_assoc, List.singleton_append] at hlen' hcl' ⊢
          rcases last with ⟨j, b'⟩
          by_cases hji : j = i
          · subst hji
            by_cases hbb : b' = b
            · subst b'
              -- Cancel (j, b) and (j, !b) inside init ++ (j, b) :: (j, !b) :: suf'
              have hcl_short : walkEnd x ((j, b) :: (init ++ suf')) = x := by
                have h1 : (j, b) :: (init ++ (j, b) :: (j, !b) :: suf') =
                    ((j, b) :: init) ++ ((j, b) :: (j, !b) :: suf') := rfl
                have h2 : (j, b) :: (init ++ suf') = ((j, b) :: init) ++ suf' := rfl
                rw [h1, walkEnd_append, walkEnd_cancel] at hcl'
                rw [h2, walkEnd_append]
                exact hcl'
              have hxor_eq : walkClassXor H e₀ x ((j, b) :: (init ++ (j, b) :: (j, !b) :: suf')) =
                  walkClassXor H e₀ x ((j, b) :: (init ++ suf')) := by
                have h1 : (j, b) :: (init ++ (j, b) :: (j, !b) :: suf') =
                    ((j, b) :: init) ++ ((j, b) :: (j, !b) :: suf') := rfl
                have h2 : (j, b) :: (init ++ suf') = ((j, b) :: init) ++ suf' := rfl
                rw [h1, h2, walkClassXor_append, walkClassXor_append, walkClassXor_cancel]
              rw [hxor_eq]
              exact ih ((j, b) :: (init ++ suf')).length (by simp at hlen' ⊢; omega) x _ rfl hcl_short
            · -- b' = !b, so init ++ [(j, !b)] ++ (j, !b) :: suf' has an earlier (j, !b)!
              have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
              subst hb'
              exact ihk init ((j, !b) :: suf') hinit_len hlen' hcl'
          · -- j ≠ i: swap (j, b') and (i, !b)
            have hcl_sw : walkEnd x ((i, b) :: (init ++ (i, !b) :: (j, b') :: suf')) = x := by
              have h1 : (i, b) :: (init ++ (j, b') :: (i, !b) :: suf') =
                  ((i, b) :: init) ++ ((j, b') :: (i, !b) :: suf') := rfl
              have h2 : (i, b) :: (init ++ (i, !b) :: (j, b') :: suf') =
                  ((i, b) :: init) ++ ((i, !b) :: (j, b') :: suf') := rfl
              rw [h1, walkEnd_append, walkEnd_swap] at hcl'
              rw [h2, walkEnd_append]
              exact hcl'
            have hxor_sw : walkClassXor H e₀ x ((i, b) :: (init ++ (j, b') :: (i, !b) :: suf')) =
                walkClassXor H e₀ x ((i, b) :: (init ++ (i, !b) :: (j, b') :: suf')) := by
              have h1 : (i, b) :: (init ++ (j, b') :: (i, !b) :: suf') =
                  ((i, b) :: init) ++ ((j, b') :: (i, !b) :: suf') := rfl
              have h2 : (i, b) :: (init ++ (i, !b) :: (j, b') :: suf') =
                  ((i, b) :: init) ++ ((i, !b) :: (j, b') :: suf') := rfl
              rw [h1, h2, walkClassXor_append, walkClassXor_append,
                walkClassXor_swap_ne H he₀ _ hji]
            rw [hxor_sw]
            exact ihk init ((j, b') :: suf') hinit_len (by simp at hlen' ⊢; omega) hcl_sw
      rw [hsplit] at hlen hclosed ⊢
      exact hmove pre.length pre suf rfl hlen hclosed

/-! ### Outer boundary `L^∞`-step-1 connectivity -/

def walkStaysIn {d : ℕ} (P : ZPt d → Prop) (x : ZPt d) : List (Fin d × Bool) → Prop
  | [] => P x
  | s :: rest => P x ∧ walkStaysIn P (x + stepDir s) rest

theorem walkClassXor_of_staysIn {d : ℕ} (H : Finset (ZPt d)) {e₀ : ZEdge d}
    (he₀ : isBdryEdge H e₀ = true) (b_mem : Bool) (x : ZPt d) (w : List (Fin d × Bool))
    (hstay : walkStaysIn (fun y => decide (y ∈ H) = b_mem) x w) :
    walkClassXor H e₀ x w = false := by
  induction w generalizing x with
  | nil => rfl
  | cons s rest ih =>
    simp only [walkStaysIn] at hstay
    have hx : decide (x ∈ H) = b_mem := hstay.1
    have hnext : decide (x + stepDir s ∈ H) = b_mem := by
      cases rest with
      | nil => exact hstay.2
      | cons _ _ => exact hstay.2.1
    have hnb : isBdryEdge H (edgeOfStep x s) = false := by
      rw [isBdryEdge_edgeOfStep, hx, hnext, Bool.xor_self]
    simp only [walkClassXor, inBdryClass_eq_false_of_not_bdry he₀ hnb, Bool.false_xor]
    exact ih (x + stepDir s) hstay.2

def outerBdry {d : ℕ} (H : Finset (ZPt d)) : Finset (ZPt d) :=
  (H.biUnion (fun x => boxZ d x 1)).filter (fun y => y ∉ H ∧ ∃ x ∈ H, l1Adj x y)

theorem mem_outerBdry_iff {d : ℕ} (H : Finset (ZPt d)) (y : ZPt d) :
    y ∈ outerBdry H ↔ y ∉ H ∧ ∃ x ∈ H, l1Adj x y := by
  simp only [outerBdry, Finset.mem_filter, Finset.mem_biUnion, mem_boxZ_iff]
  constructor
  · intro h; exact h.2
  · rintro ⟨hy, x, hx, hadj⟩
    exact ⟨⟨x, hx, l1Adj_linfDist hadj⟩, hy, x, hx, hadj⟩

/-- If `H` and `Hᶜ` are both `l1`-connected, then all boundary edges of `H` lie in a single
`bdryEquiv H` class. -/
theorem bdryEquiv_all {d : ℕ} (H : Finset (ZPt d))
    (hH_conn : ∀ u ∈ H, ∀ v ∈ H, ∃ w : List (Fin d × Bool),
      walkStaysIn (fun y => y ∈ H) u w ∧ walkEnd u w = v)
    (hHc_conn : ∀ u : ZPt d, u ∉ H → ∀ v : ZPt d, v ∉ H → ∃ w : List (Fin d × Bool),
      walkStaysIn (fun y => y ∉ H) u w ∧ walkEnd u w = v)
    {e₁ e₂ : ZEdge d} (hb₁ : isBdryEdge H e₁ = true) (hb₂ : isBdryEdge H e₂ = true) :
    bdryEquiv H e₁ e₂ := by
  -- Orient each boundary edge from H to Hᶜ
  have horient : ∀ e : ZEdge d, isBdryEdge H e = true →
      ∃ (u v : ZPt d) (s : Fin d × Bool), u ∈ H ∧ v ∉ H ∧ v = u + stepDir s ∧ edgeOfStep u s = e := by
    intro ⟨y, i⟩ hb
    simp only [isBdryEdge] at hb
    by_cases hy : y ∈ H
    · have hyi : y + eVec i ∉ H := by
        intro h; simp [hy, h] at hb
      exact ⟨y, y + eVec i, (i, true), hy, hyi, rfl, rfl⟩
    · have hyi : y + eVec i ∈ H := by
        by_contra h; simp [hy, h] at hb
      refine ⟨y + eVec i, y, (i, false), hyi, hy, ?_, ?_⟩
      · funext k; simp [stepDir, eVec, sub_eq_add_neg]
      · simp only [edgeOfStep, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
        funext k; simp [eVec]
  obtain ⟨u₁, v₁, s₁, hu₁, hv₁, hv₁eq, he₁eq⟩ := horient e₁ hb₁
  obtain ⟨u₂, v₂, s₂, hu₂, hv₂, hv₂eq, he₂eq⟩ := horient e₂ hb₂
  obtain ⟨w_out, hw_out_stay, hw_out_end⟩ := hHc_conn v₁ hv₁ v₂ hv₂
  obtain ⟨w_in, hw_in_stay, hw_in_end⟩ := hH_conn u₂ hu₂ u₁ hu₁
  let s₂_rev : Fin d × Bool := (s₂.1, !s₂.2)
  have hs₂_end : v₂ + stepDir s₂_rev = u₂ := by
    rw [hv₂eq]; rcases s₂ with ⟨j, b⟩
    funext k; cases b <;> by_cases hk : k = j <;> simp [s₂_rev, stepDir, eVec, hk]
  have hs₂_edge : edgeOfStep v₂ s₂_rev = e₂ := by
    rw [hv₂eq]; exact (edgeOfStep_rev u₂ s₂).trans he₂eq
  -- Closed walk: u₁ --(s₁)--> v₁ --(w_out)--> v₂ --(s₂_rev)--> u₂ --(w_in)--> u₁
  let w : List (Fin d × Bool) := [s₁] ++ w_out ++ [s₂_rev] ++ w_in
  have hw_end : walkEnd u₁ w = u₁ := by
    simp only [w, walkEnd_append, walkEnd, ← hv₁eq, hw_out_end, hs₂_end, hw_in_end]
  have hcl := closedWalk_classXor_false H hb₁ w.length u₁ w rfl hw_end
  have hout_xor : walkClassXor H e₁ v₁ w_out = false := by
    apply walkClassXor_of_staysIn H hb₁ false v₁ w_out
    have hconv : ∀ (y : ZPt d) (L : List (Fin d × Bool)),
        walkStaysIn (fun z => z ∉ H) y L → walkStaysIn (fun z => decide (z ∈ H) = false) y L := by
      intro y L hL; induction L generalizing y with
      | nil => exact decide_eq_false hL
      | cons s r ih => exact ⟨decide_eq_false hL.1, ih _ hL.2⟩
    exact hconv v₁ w_out hw_out_stay
  have hin_xor : walkClassXor H e₁ u₂ w_in = false := by
    apply walkClassXor_of_staysIn H hb₁ true u₂ w_in
    have hconv : ∀ (y : ZPt d) (L : List (Fin d × Bool)),
        walkStaysIn (fun z => z ∈ H) y L → walkStaysIn (fun z => decide (z ∈ H) = true) y L := by
      intro y L hL; induction L generalizing y with
      | nil => exact decide_eq_true hL
      | cons s r ih => exact ⟨decide_eq_true hL.1, ih _ hL.2⟩
    exact hconv u₂ w_in hw_in_stay
  have hxor_eval : walkClassXor H e₁ u₁ w = xor (inBdryClass H e₁ e₁) (inBdryClass H e₁ e₂) := by
    simp only [w, walkClassXor_append, walkEnd_append, walkEnd, walkClassXor, ← hv₁eq, he₁eq,
      hw_out_end, hs₂_end, hs₂_edge, hout_xor, hin_xor, Bool.xor_false, Bool.false_xor]
  rw [hxor_eval] at hcl
  have hself : inBdryClass H e₁ e₁ = true := by
    classical simp [inBdryClass, bdryEquiv, Relation.EqvGen.refl]
  rw [hself] at hcl
  have h2_true : inBdryClass H e₁ e₂ = true := by
    cases h : inBdryClass H e₁ e₂ <;> simp_all
  classical
  exact of_decide_eq_true h2_true

def linfChainIn {d : ℕ} (S : Finset (ZPt d)) : List (ZPt d) → Prop
  | [] => False
  | [x] => x ∈ S
  | x :: y :: rest => x ∈ S ∧ linfDist x y ≤ 1 ∧ linfChainIn S (y :: rest)

theorem linfChainIn_append {d : ℕ} {S : Finset (ZPt d)} {L₁ L₂ : List (ZPt d)} {x : ZPt d}
    (h1 : linfChainIn S (L₁ ++ [x])) (h2 : linfChainIn S (x :: L₂)) :
    linfChainIn S (L₁ ++ x :: L₂) := by
  induction L₁ with
  | nil => exact h2
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.nil_append, List.cons_append] at h1 ⊢
      exact ⟨h1.1, h1.2.1, h2⟩
    | cons b rest' =>
      simp only [List.cons_append] at h1 ⊢
      exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

/-- Main outer boundary theorem (Section 4.1): if `H` and `Hᶜ` are both `l1`-connected,
then `outerBdry H` is `linfDist ≤ 1` connected. -/
theorem outerBoundary_linf_connected {d : ℕ} (H : Finset (ZPt d))
    (hH_conn : ∀ u ∈ H, ∀ v ∈ H, ∃ w : List (Fin d × Bool),
      walkStaysIn (fun y => y ∈ H) u w ∧ walkEnd u w = v)
    (hHc_conn : ∀ u : ZPt d, u ∉ H → ∀ v : ZPt d, v ∉ H → ∃ w : List (Fin d × Bool),
      walkStaysIn (fun y => y ∉ H) u w ∧ walkEnd u w = v)
    {v₁ v₂ : ZPt d} (hv₁ : v₁ ∈ outerBdry H) (hv₂ : v₂ ∈ outerBdry H) :
    ∃ L : List (ZPt d), linfChainIn (outerBdry H) L ∧ L.head? = some v₁ ∧ L.getLast? = some v₂ := by
  -- Extract a boundary edge incident to any v ∈ outerBdry H
  have hedge_of_bdry : ∀ v ∈ outerBdry H, ∃ e : ZEdge d, isBdryEdge H e = true ∧
      (e.1 = v ∨ e.1 + eVec e.2 = v) := by
    intro v hv
    obtain ⟨hv_not, u, hu, s, rfl⟩ := (mem_outerBdry_iff H v).mp hv
    refine ⟨edgeOfStep u s, ?_, ?_⟩
    · rw [isBdryEdge_edgeOfStep, decide_eq_true hu, decide_eq_false hv_not]; rfl
    · rcases s with ⟨i, b⟩
      cases b
      · left; simp [edgeOfStep, stepDir, sub_eq_add_neg]
      · right; simp [edgeOfStep, stepDir]
  -- Pick canonical outer endpoint of any boundary edge
  let outPt : ZEdge d → ZPt d := fun e => if e.1 ∈ H then e.1 + eVec e.2 else e.1
  have houtPt_mem : ∀ e : ZEdge d, isBdryEdge H e = true → outPt e ∈ outerBdry H := by
    intro ⟨y, i⟩ hb
    simp only [isBdryEdge] at hb
    rw [mem_outerBdry_iff]
    by_cases hy : y ∈ H
    · have hyi : y + eVec i ∉ H := by intro h; simp [hy, h] at hb
      simp only [outPt, hy, ↓reduceIte]
      exact ⟨hyi, y, hy, (i, true), rfl⟩
    · have hyi : y + eVec i ∈ H := by by_contra h; simp [hy, h] at hb
      simp only [outPt, if_neg hy]
      refine ⟨hy, y + eVec i, hyi, (i, false), ?_⟩
      funext k; simp [stepDir, eVec, sub_eq_add_neg]
  have houtPt_eq : ∀ (v : ZPt d) (e : ZEdge d), v ∈ outerBdry H → isBdryEdge H e = true →
      (e.1 = v ∨ e.1 + eVec e.2 = v) → outPt e = v := by
    intro v ⟨y, i⟩ hv hb hdisj
    have hv_not : v ∉ H := ((mem_outerBdry_iff H v).mp hv).1
    rcases hdisj with rfl | rfl
    · simp [outPt, hv_not]
    · simp only [isBdryEdge, decide_eq_false hv_not, Bool.xor_false, decide_eq_true_eq] at hb
      simp [outPt, hb]
  -- Two bdryAdj edges have outer endpoints at linfDist ≤ 1 (both corners of the same unit 2-square)
  have hstep_adj : ∀ e₁ e₂ : ZEdge d, bdryAdj H e₁ e₂ → linfDist (outPt e₁) (outPt e₂) ≤ 1 := by
    intro e₁ e₂ ⟨_, _, y, i, j, hij, h1, h2⟩
    have hcorner : ∀ e : ZEdge d, e ∈ sqEdges y i j →
        (∀ k : Fin d, 0 ≤ outPt e k - y k ∧ outPt e k - y k ≤ 1) := by
      intro e he
      have hpts : e.1 = y ∨ e.1 = y + eVec i ∨ e.1 = y + eVec j := by
        simp only [sqEdges, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp
      have hpts2 : e.1 + eVec e.2 = y + eVec i ∨ e.1 + eVec e.2 = y + eVec j ∨
          e.1 + eVec e.2 = y + eVec i + eVec j := by
        simp only [sqEdges, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · left; rfl
        · right; right; rfl
        · right; right; funext k; simp [eVec]; ring
        · right; left; rfl
      intro k
      unfold outPt
      split_ifs
      · rcases hpts2 with h | h | h <;> rw [h]
        · by_cases hki : k = i <;> simp [eVec, hki]
        · by_cases hkj : k = j <;> simp [eVec, hkj]
        · by_cases hki : k = i
          · subst hki; simp [eVec, hij]
          · by_cases hkj : k = j <;> simp [eVec, hki, hkj, hij.symm]
      · rcases hpts with h | h | h <;> rw [h]
        · simp
        · by_cases hki : k = i <;> simp [eVec, hki]
        · by_cases hkj : k = j <;> simp [eVec, hkj]
    have hc1 := hcorner e₁ h1
    have hc2 := hcorner e₂ h2
    unfold linfDist
    rw [Finset.sup_le_iff]
    intro k _
    have a1 := hc1 k; have a2 := hc2 k
    omega
  obtain ⟨e₁, hb₁, hv₁e⟩ := hedge_of_bdry v₁ hv₁
  obtain ⟨e₂, hb₂, hv₂e⟩ := hedge_of_bdry v₂ hv₂
  have heq : bdryEquiv H e₁ e₂ := bdryEquiv_all H hH_conn hHc_conn hb₁ hb₂
  -- Induct on bdryEquiv H e₁ e₂ to build a linfChainIn (outerBdry H) from outPt e₁ to outPt e₂
  have hchain : ∀ a b : ZEdge d, bdryEquiv H a b → isBdryEdge H a = true →
      ∃ L : List (ZPt d), linfChainIn (outerBdry H) L ∧
        L.head? = some (outPt a) ∧ L.getLast? = some (outPt b) := by
    intro a b hab ha
    induction hab with
    | rel u w huw =>
      exact ⟨[outPt u, outPt w], ⟨houtPt_mem u huw.1, hstep_adj u w huw, houtPt_mem w huw.2.1⟩,
        rfl, rfl⟩
    | refl u =>
      exact ⟨[outPt u], houtPt_mem u ha, rfl, rfl⟩
    | symm u w huw ih =>
      have hu : isBdryEdge H u = true := (bdryEquiv_isBdry huw).mpr ha
      obtain ⟨L, hL, hhead, hlast⟩ := ih hu
      have hrev : ∀ M : List (ZPt d), linfChainIn (outerBdry H) M →
          linfChainIn (outerBdry H) M.reverse := by
        intro M hM
        induction M with
        | nil => simp [linfChainIn] at hM
        | cons x xs ihM =>
          cases xs with
          | nil => simpa using hM
          | cons y ys =>
            rw [List.reverse_cons]
            have h1 : linfChainIn (outerBdry H) (y :: ys).reverse := ihM hM.2.2
            have hlast_rev : (y :: ys).reverse = (y :: ys).reverse.dropLast ++ [y] := by
              have hne : (y :: ys).reverse ≠ [] := by simp
              have hgl : (y :: ys).reverse.getLast hne = y := by simp
              have hdl := List.dropLast_append_getLast hne
              rw [hgl] at hdl
              exact hdl.symm
            have hy_mem : y ∈ outerBdry H := by
              cases ys with
              | nil => exact hM.2.2
              | cons _ _ => exact hM.2.2.1
            rw [hlast_rev] at h1 ⊢
            rw [List.append_assoc]
            exact linfChainIn_append h1 ⟨hy_mem, by rw [linfDist_comm]; exact hM.2.1, hM.1⟩
      refine ⟨L.reverse, hrev L hL, ?_, ?_⟩
      · rw [List.head?_reverse, hlast]
      · rw [List.getLast?_reverse, hhead]
    | trans u w z huw hwz ih1 ih2 =>
      have hw : isBdryEdge H w = true := (bdryEquiv_isBdry huw).mp ha
      obtain ⟨L₁, hL₁, hh₁, hl₁⟩ := ih1 ha
      obtain ⟨L₂, hL₂, hh₂, hl₂⟩ := ih2 hw
      have hne1 : L₁ ≠ [] := by intro h; subst h; simp at hh₁
      have hne2 : L₂ ≠ [] := by intro h; subst h; simp at hh₂
      have hL₁eq : L₁ = L₁.dropLast ++ [outPt w] := by
        have hgl : L₁.getLast hne1 = outPt w := by
          rw [List.getLast?_eq_some_getLast hne1] at hl₁
          exact Option.some.inj hl₁
        rw [← hgl]; exact (List.dropLast_append_getLast hne1).symm
      cases L₂ with
      | nil => exact absurd rfl hne2
      | cons z₀ rest₂ =>
        simp only [List.head?_cons, Option.some.injEq] at hh₂
        subst hh₂
        rw [hL₁eq] at hL₁ hh₁
        refine ⟨L₁.dropLast ++ outPt w :: rest₂, linfChainIn_append hL₁ hL₂, ?_, ?_⟩
        · cases hdl : L₁.dropLast with
          | nil =>
            rw [hdl] at hh₁; simpa using hh₁
          | cons a as =>
            rw [hdl] at hh₁; simpa using hh₁
        · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          exact hl₂
  obtain ⟨L, hL, hhead, hlast⟩ := hchain e₁ e₂ heq hb₁
  rw [houtPt_eq v₁ e₁ hv₁ hb₁ hv₁e] at hhead
  rw [houtPt_eq v₂ e₂ hv₂ hb₂ hv₂e] at hlast
  exact ⟨L, hL, hhead, hlast⟩

/-! ### Coordinate paths inside unit cubes, box exterior connectivity, and hole filling -/

/-- Any two points `u, v` at `linfDist u v ≤ 1` are joined by an `l1`-walk of length `≤ d`
whose every vertex `w` satisfies `linfDist w u ≤ 1` and `linfDist w v ≤ 1`. -/
theorem unitCube_l1Walk {d : ℕ} (u v : ZPt d) (huv : linfDist u v ≤ 1) :
    ∃ w : List (Fin d × Bool),
      w.length ≤ d ∧ walkEnd u w = v ∧
      walkStaysIn (fun z => linfDist z u ≤ 1 ∧ linfDist z v ≤ 1) u w := by
  -- Change coordinates 0, 1, ..., d-1 one by one from u to v
  have haux : ∀ k : ℕ, k ≤ d →
      ∃ w : List (Fin d × Bool),
        w.length ≤ k ∧
        (∀ i : Fin d, walkEnd u w i = if i.val < k then v i else u i) ∧
        walkStaysIn (fun z => linfDist z u ≤ 1 ∧ linfDist z v ≤ 1) u w := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], Nat.zero_le 0, fun i => by simp [walkEnd], ?_⟩
      exact ⟨by simp [linfDist_self], huv⟩
    | succ m ih =>
      intro hm
      obtain ⟨w, hwlen, hwend, hwstay⟩ := ih (by omega)
      let i₀ : Fin d := ⟨m, by omega⟩
      have hi₀_dist : (u i₀ - v i₀).natAbs ≤ 1 := by
        have := Finset.le_sup (f := fun j : Fin d => (u j - v j).natAbs) (Finset.mem_univ i₀)
        exact this.trans huv
      have hcur_eq : walkEnd u w i₀ = u i₀ := by
        rw [hwend i₀]; simp [i₀]
      have hnext_stay : ∀ z : ZPt d, (∀ j : Fin d, z j = if j.val < m + 1 then v j else u j) →
          linfDist z u ≤ 1 ∧ linfDist z v ≤ 1 := by
        intro z hz
        constructor
        · unfold linfDist; rw [Finset.sup_le_iff]; intro j _
          rw [hz j]; split_ifs
          · have := Finset.le_sup (f := fun r : Fin d => (u r - v r).natAbs) (Finset.mem_univ j)
            rw [← Int.natAbs_neg, neg_sub]
            exact this.trans huv
          · simp
        · unfold linfDist; rw [Finset.sup_le_iff]; intro j _
          rw [hz j]; split_ifs
          · simp
          · have := Finset.le_sup (f := fun r : Fin d => (u r - v r).natAbs) (Finset.mem_univ j)
            exact this.trans huv
      by_cases heq : v i₀ = u i₀
      · refine ⟨w, by omega, fun j => ?_, hwstay⟩
        rw [hwend j]
        by_cases hj : j.val < m
        · simp [hj, show j.val < m + 1 by omega]
        · by_cases hjm : j.val = m
          · have hji : j = i₀ := Fin.ext hjm
            subst hji; simp [i₀, heq]
          · simp [hj, show ¬ j.val < m + 1 by omega]
      · have hstep_choice : ∃ b : Bool, u i₀ + (if b then (1 : ℤ) else -1) = v i₀ := by
          by_cases hlt : u i₀ < v i₀
          · exact ⟨true, by simp only [↓reduceIte]; omega⟩
          · exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
        rcases hstep_choice with ⟨b, hb⟩
        let w' := w ++ [(i₀, b)]
        have hw'end : ∀ j : Fin d, walkEnd u w' j = if j.val < m + 1 then v j else u j := by
          intro j
          simp only [w', walkEnd_append, walkEnd]
          by_cases hji : j = i₀
          · subst hji
            have h1 : (walkEnd u w + stepDir (i₀, b)) i₀ = u i₀ + (if b then 1 else -1) := by
              cases b <;> simp [stepDir, eVec, hcur_eq, sub_eq_add_neg]
            rw [h1, hb]; simp [i₀]
          · have h1 : (walkEnd u w + stepDir (i₀, b)) j = walkEnd u w j := by
              cases b <;> simp [stepDir, eVec, hji]
            rw [h1, hwend j]
            have hjm : j.val ≠ m := fun h => hji (Fin.ext h)
            by_cases hj : j.val < m
            · simp [hj, show j.val < m + 1 by omega]
            · simp [hj, show ¬ j.val < m + 1 by omega]
        have hstay_append : ∀ (P : ZPt d → Prop) (x : ZPt d) (L : List (Fin d × Bool)) (s : Fin d × Bool),
            walkStaysIn P x L → P (walkEnd x L + stepDir s) → walkStaysIn P x (L ++ [s]) := by
          intro P x L s hL hP
          induction L generalizing x with
          | nil => exact ⟨hL, hP⟩
          | cons a rest ihL => exact ⟨hL.1, ihL _ hL.2 hP⟩
        refine ⟨w', by simp [w']; omega, hw'end, hstay_append _ u w (i₀, b) hwstay ?_⟩
        have hweq : walkEnd u w + stepDir (i₀, b) = walkEnd u w' := by
          simp [w', walkEnd_append, walkEnd]
        rw [hweq]
        exact hnext_stay (walkEnd u w') hw'end
  obtain ⟨w, hwlen, hwend, hwstay⟩ := haux d le_rfl
  refine ⟨w, hwlen, ?_, hwstay⟩
  funext i
  rw [hwend i, if_pos i.isLt]

/-- Simple (vertex-nodup) loop erasure of an `l1`-walk preserving endpoints and vertex set. -/
theorem walk_loop_erase {d : ℕ} (P : ZPt d → Prop) (u v : ZPt d) (w : List (Fin d × Bool))
    (hstay : walkStaysIn P u w) (hend : walkEnd u w = v) :
    ∃ γ : List (ZPt d), γ.Nodup ∧ γ.head? = some u ∧ γ.getLast? = some v ∧
      (∀ z ∈ γ, P z) ∧
      ∀ (j : ℕ) (hj : j + 1 < γ.length), l1Adj (γ[j]'(by omega)) (γ[j + 1]'hj) := by
  -- Convert walk to vertex list and erase loops by strong induction on length
  let verts : ZPt d → List (Fin d × Bool) → List (ZPt d) :=
    fun x L => L.rec [x] (fun s _ ih => x :: ih)
  -- Easier: build vertex list recursively directly
  have hverts : ∀ (x : ZPt d) (L : List (Fin d × Bool)),
      walkStaysIn P x L →
      ∃ M : List (ZPt d), M.head? = some x ∧ M.getLast? = some (walkEnd x L) ∧
        (∀ z ∈ M, P z) ∧
        ∀ (j : ℕ) (hj : j + 1 < M.length), l1Adj (M[j]'(by omega)) (M[j + 1]'hj) := by
    intro x L hL
    induction L generalizing x with
    | nil =>
      refine ⟨[x], rfl, rfl, fun z hz => by simp at hz; subst hz; exact hL, ?_⟩
      intro j hj; simp at hj
    | cons s rest ih =>
      obtain ⟨M, hMh, hMl, hMP, hMadj⟩ := ih (x + stepDir s) hL.2
      have hMne : M ≠ [] := by intro h; subst h; simp at hMh
      refine ⟨x :: M, rfl, ?_, ?_, ?_⟩
      · rw [List.getLast?_cons_of_ne_nil hMne]; exact hMl
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzM
        · exact hL.1
        · exact hMP z hzM
      · intro j hj
        cases j with
        | zero =>
          cases M with
          | nil => exact absurd rfl hMne
          | cons y ys =>
            simp only [List.head?_cons, Option.some.injEq] at hMh
            subst hMh
            exact ⟨s, rfl⟩
        | succ j' =>
          exact hMadj j' (by simpa using hj)
  obtain ⟨M, hMh, hMl, hMP, hMadj⟩ := hverts u w hstay
  rw [hend] at hMl
  -- Strong induction on M.length to make M nodup
  have hnodup : ∀ (n : ℕ) (M : List (ZPt d)), M.length = n →
      M.head? = some u → M.getLast? = some v → (∀ z ∈ M, P z) →
      (∀ (j : ℕ) (hj : j + 1 < M.length), l1Adj (M[j]'(by omega)) (M[j + 1]'hj)) →
      ∃ γ : List (ZPt d), γ.Nodup ∧ γ.head? = some u ∧ γ.getLast? = some v ∧
        (∀ z ∈ γ, P z) ∧
        ∀ (j : ℕ) (hj : j + 1 < γ.length), l1Adj (γ[j]'(by omega)) (γ[j + 1]'hj) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro M hlen hMh hMl hMP hMadj
      by_cases hnd : M.Nodup
      · exact ⟨M, hnd, hMh, hMl, hMP, hMadj⟩
      · -- Find duplicate indices i₁ < i₂ with M[i₁] = M[i₂]
        have hdup : ∃ i₁ i₂ : ℕ, ∃ (h1 : i₁ < M.length) (h2 : i₂ < M.length),
            i₁ < i₂ ∧ M[i₁]'h1 = M[i₂]'h2 := by
          by_contra hall
          push Not at hall
          apply hnd
          rw [List.nodup_iff_injective_getElem]
          intro ⟨a, ha⟩ ⟨b, hb⟩ heq
          dsimp only at heq
          by_contra hne
          have hvalne : a ≠ b := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hvalne with hlt | hlt
          · exact hall a b ha hb hlt heq
          · exact hall b a hb ha hlt heq.symm
        obtain ⟨i₁, i₂, h1, h2, hlt, heq⟩ := hdup
        let M' := M.take i₁ ++ M.drop i₂
        have hM'len : M'.length < n := by
          simp only [M', List.length_append, List.length_take, List.length_drop]
          omega
        have hM'head : M'.head? = some u := by
          cases i₁ with
          | zero =>
            simp only [M', List.take_zero, List.nil_append, List.head?_drop,
              List.getElem?_eq_getElem h2]
            rw [← heq]
            cases M with
            | nil => simp at h1
            | cons a as => simpa using hMh
          | succ k =>
            have hne_take : M.take (k + 1) ≠ [] := by
              intro h; have hlen0 := congrArg List.length h
              rw [List.length_take, List.length_nil] at hlen0; omega
            rw [List.head?_append_of_ne_nil _ hne_take]
            cases M with
            | nil => simp at h1
            | cons a as => simpa using hMh
        have hM'last : M'.getLast? = some v := by
          have hne_drop : M.drop i₂ ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          rw [List.getLast?_append_of_ne_nil _ hne_drop, List.getLast?_drop]
          have hnot : ¬ M.length ≤ i₂ := by omega
          simpa [hnot] using hMl
        have hM'P : ∀ z ∈ M', P z := by
          intro z hz
          rcases List.mem_append.mp hz with hzt | hzd
          · exact hMP z (List.mem_of_mem_take hzt)
          · exact hMP z (List.mem_of_mem_drop hzd)
        have hM'adj : ∀ (j : ℕ) (hj : j + 1 < M'.length),
            l1Adj (M'[j]'(by omega)) (M'[j + 1]'hj) := by
          intro j hj
          have htlen : (M.take i₁).length = i₁ := by rw [List.length_take]; omega
          by_cases hlt1 : j + 1 < i₁
          · have h1' : M'[j]'(by omega) = M[j]'(by omega) := by
              simp only [M', List.getElem_append_left (by omega : j < (M.take i₁).length),
                List.getElem_take]
            have h2' : M'[j + 1]'hj = M[j + 1]'(by omega) := by
              simp only [M', List.getElem_append_left (by omega : j + 1 < (M.take i₁).length),
                List.getElem_take]
            rw [h1', h2']
            exact hMadj j (by omega)
          · by_cases heq1 : j + 1 = i₁
            · have h1' : M'[j]'(by omega) = M[j]'(by omega) := by
                simp only [M', List.getElem_append_left (by omega : j < (M.take i₁).length),
                  List.getElem_take]
              have h2' : M'[j + 1]'hj = M[i₂]'h2 := by
                simp only [M', List.getElem_append_right (by omega : (M.take i₁).length ≤ j + 1),
                  List.getElem_drop]
                congr 1; omega
              rw [h1', h2', ← heq]
              have hstep := hMadj j (by omega)
              have heqj : j + 1 = i₁ := heq1
              simpa [heqj] using hstep
            · have hge : i₁ ≤ j := by omega
              have h1' : M'[j]'(by omega) = M[i₂ + (j - i₁)]'(by
                  simp only [M', List.length_append, List.length_take, List.length_drop] at hj; omega) := by
                simp only [M', List.getElem_append_right (by omega : (M.take i₁).length ≤ j),
                  List.getElem_drop]
                congr 1; omega
              have h2' : M'[j + 1]'hj = M[i₂ + (j - i₁) + 1]'(by
                  simp only [M', List.length_append, List.length_take, List.length_drop] at hj; omega) := by
                simp only [M', List.getElem_append_right (by omega : (M.take i₁).length ≤ j + 1),
                  List.getElem_drop]
                congr 1; omega
              rw [h1', h2']
              exact hMadj (i₂ + (j - i₁)) (by
                simp only [M', List.length_append, List.length_take, List.length_drop] at hj; omega)
        exact ih M'.length hM'len M' rfl hM'head hM'last hM'P hM'adj
  exact hnodup M.length M rfl hMh hMl hMP hMadj

/-! ### Filling holes of finite sets in `ℤ^d` (`d ≥ 2`) -/

/-- Axis-aligned bounding box of a nonempty finite set `S ⊂ ℤ^d`, expanded by `pad` on each side. -/
def bboxMin {d : ℕ} (S : Finset (ZPt d)) (hS : S.Nonempty) (i : Fin d) : ℤ :=
  S.inf' hS (fun x => x i)

def bboxMax {d : ℕ} (S : Finset (ZPt d)) (hS : S.Nonempty) (i : Fin d) : ℤ :=
  S.sup' hS (fun x => x i)

def inBBox {d : ℕ} (lo hi : ZPt d) (x : ZPt d) : Prop :=
  ∀ i : Fin d, lo i ≤ x i ∧ x i ≤ hi i

instance {d : ℕ} (lo hi x : ZPt d) : Decidable (inBBox lo hi x) := by
  unfold inBBox; infer_instance

def rectBox {d : ℕ} (lo hi : ZPt d) : Finset (ZPt d) :=
  Fintype.piFinset (fun i : Fin d => Finset.Icc (lo i) (hi i))

theorem mem_rectBox_iff {d : ℕ} (lo hi x : ZPt d) :
    x ∈ rectBox lo hi ↔ inBBox lo hi x := by
  simp [rectBox, inBBox]

/-- Any two points outside a finite rectangle `inBBox lo hi` in `ℤ^d` (`d ≥ 2`) are `l1`-connected
outside `inBBox lo hi`. -/
theorem rectBox_compl_l1_connected {d : ℕ} (hd : 2 ≤ d) (lo hi : ZPt d)
    (u v : ZPt d) (hu : ¬ inBBox lo hi u) (hv : ¬ inBBox lo hi v) :
    ∃ w : List (Fin d × Bool),
      walkStaysIn (fun z => ¬ inBBox lo hi z) u w ∧ walkEnd u w = v := by
  -- Helper: straight axis-aligned segment changing only coordinate i from a to b
  have hseg : ∀ (x : ZPt d) (i : Fin d) (target : ℤ),
      (∀ t : ℤ, min (x i) target ≤ t → t ≤ max (x i) target →
        ¬ inBBox lo hi (Function.update x i t)) →
      ∃ w : List (Fin d × Bool),
        walkStaysIn (fun z => ¬ inBBox lo hi z) x w ∧
        walkEnd x w = Function.update x i target := by
    intro x i target hsafe
    set k := (target - x i).natAbs with hk_def
    have haux : ∀ m : ℕ, m ≤ k →
        ∀ (y : ZPt d) (dir : Bool),
          (if dir then target - y i = (m : ℤ) else y i - target = (m : ℤ)) →
          (∀ r : ℕ, r ≤ m →
            ¬ inBBox lo hi (Function.update y i (y i + if dir then (r : ℤ) else -(r : ℤ)))) →
          ∃ w : List (Fin d × Bool),
            walkStaysIn (fun z => ¬ inBBox lo hi z) y w ∧
            walkEnd y w = Function.update y i target := by
      intro m
      induction m with
      | zero =>
        intro _ y dir hdiff hsf
        have hyeq : y = Function.update y i target := by
          funext j
          by_cases hji : j = i
          · subst hji; cases dir <;> simp at hdiff ⊢ <;> omega
          · simp [hji]
        refine ⟨[], ?_, by rw [walkEnd, ← hyeq]⟩
        have h0 := hsf 0 le_rfl
        have h0eq : Function.update y i (y i + if dir then ((0 : ℕ) : ℤ) else -((0 : ℕ) : ℤ)) = y := by
          funext j; by_cases hji : j = i <;> cases dir <;> simp [hji]
        rw [h0eq] at h0
        exact h0
      | succ m' ihm =>
        intro hm y dir hdiff hsf
        let y' := y + stepDir (i, dir)
        have hy'eq : y' = Function.update y i (y i + if dir then 1 else -1) := by
          funext j; by_cases hji : j = i <;> cases dir <;> simp [y', stepDir, eVec, hji, sub_eq_add_neg]
        have hdiff' : if dir then target - y' i = (m' : ℤ) else y' i - target = (m' : ℤ) := by
          rw [hy'eq]; cases dir <;> simp at hdiff ⊢ <;> omega
        have hsf' : ∀ r : ℕ, r ≤ m' →
            ¬ inBBox lo hi (Function.update y' i (y' i + if dir then (r : ℤ) else -(r : ℤ))) := by
          intro r hr
          have heq : Function.update y' i (y' i + if dir then (r : ℤ) else -(r : ℤ)) =
              Function.update y i (y i + if dir then ((r + 1 : ℕ) : ℤ) else -((r + 1 : ℕ) : ℤ)) := by
            funext j
            rw [hy'eq]
            by_cases hji : j = i
            · subst hji; cases dir <;> simp <;> ring
            · simp [hji]
          rw [heq]
          exact hsf (r + 1) (by omega)
        obtain ⟨w, hwstay, hwend⟩ := ihm (by omega) y' dir hdiff' hsf'
        refine ⟨(i, dir) :: w, ⟨?_, hwstay⟩, ?_⟩
        · have h0 := hsf 0 (Nat.zero_le _)
          have h0eq : Function.update y i (y i + if dir then ((0 : ℕ) : ℤ) else -((0 : ℕ) : ℤ)) = y := by
            funext j; by_cases hji : j = i <;> cases dir <;> simp [hji]
          rwa [h0eq] at h0
        · dsimp only [walkEnd]
          change walkEnd y' w = Function.update y i target
          rw [hwend, hy'eq]
          funext j; by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
    by_cases hle : x i ≤ target
    · exact haux k le_rfl x true (by simp; omega) (fun r hr => by
        apply hsafe; simp only [↓reduceIte]; omega; simp only [↓reduceIte]; omega)
    · exact haux k le_rfl x false (by simp; omega) (fun r hr => by
        apply hsafe; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  -- Pick a huge safe point M outside the box on EVERY coordinate: M i = max(hi i, max(u i, v i)) + 1
  let M : ZPt d := fun i => max (hi i) (max (u i) (v i)) + 1
  have hM_out : ∀ i : Fin d, hi i < M i := fun i => by
    simp only [M]; omega
  -- Connect any point x with ¬ inBBox lo hi x to M without entering inBBox lo hi
  have htoM : ∀ x : ZPt d, ¬ inBBox lo hi x →
      ∃ w : List (Fin d × Bool),
        walkStaysIn (fun z => ¬ inBBox lo hi z) x w ∧ walkEnd x w = M := by
    intro x hx
    unfold inBBox at hx; push Not at hx
    rcases hx with ⟨i₀, hi₀⟩
    -- Since d ≥ 2, there is an index i₁ ≠ i₀
    have hex_other : ∃ i₁ : Fin d, i₁ ≠ i₀ := by
      by_cases h0 : i₀.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨i₁, hi₁ne⟩ := hex_other
    -- Step 1: Move coordinate i₁ to M i₁ (keeping coordinate i₀ fixed outside [lo i₀, hi i₀]!)
    obtain ⟨w₁, hw₁s, hw₁e⟩ := hseg x i₁ (M i₁) (fun t _ _ hin => by
      have hc := hin i₀
      simp only [Function.update_of_ne (Ne.symm hi₁ne)] at hc
      have hbad := hi₀ hc.1
      omega)
    let x₁ := Function.update x i₁ (M i₁)
    -- Now x₁ has coordinate i₁ = M i₁ > hi i₁! Move all other coordinates k ≠ i₁ to M k sequentially!
    have hall : ∀ m : ℕ, m ≤ d →
        ∃ w : List (Fin d × Bool),
          walkStaysIn (fun z => ¬ inBBox lo hi z) x₁ w ∧
          (∀ j : Fin d, walkEnd x₁ w j = if j = i₁ ∨ j.val < m then M j else x₁ j) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨[], fun hin => ?_, fun j => ?_⟩
        · have hc := hin i₁; simp only [x₁, Function.update_self] at hc; linarith [hM_out i₁]
        · by_cases hj : j = i₁
          · subst hj; simp [walkEnd, x₁]
          · simp [walkEnd, hj]
      | succ m' ihm =>
        intro hm
        obtain ⟨w, hws, hwe⟩ := ihm (by omega)
        let j₀ : Fin d := ⟨m', by omega⟩
        by_cases hj₀ : j₀ = i₁
        · refine ⟨w, hws, fun j => ?_⟩
          rw [hwe j]
          by_cases h1 : j = i₁
          · simp [h1]
          · have hne : j.val ≠ m' := fun h => h1 (by rw [← hj₀]; exact Fin.ext h)
            by_cases h2 : j.val < m'
            · simp [h1, h2, show j.val < m' + 1 by omega]
            · simp [h1, h2, show ¬ j.val < m' + 1 by omega]
        · have hi₁_fixed : walkEnd x₁ w i₁ = M i₁ := by rw [hwe i₁]; simp
          obtain ⟨ws, hwss, hwse⟩ := hseg (walkEnd x₁ w) j₀ (M j₀) (fun t _ _ hin => by
            have hc := hin i₁
            rw [Function.update_of_ne (Ne.symm hj₀), hi₁_fixed] at hc
            linarith [hM_out i₁])
          have hcat : ∀ (P : ZPt d → Prop) (a : ZPt d) (L₁ L₂ : List (Fin d × Bool)),
              walkStaysIn P a L₁ → walkStaysIn P (walkEnd a L₁) L₂ → walkStaysIn P a (L₁ ++ L₂) := by
            intro P a L₁ L₂ h1 h2
            induction L₁ generalizing a with
            | nil => exact h2
            | cons s r ih => exact ⟨h1.1, ih _ h1.2 h2⟩
          refine ⟨w ++ ws, hcat _ x₁ w ws hws hwss, fun j => ?_⟩
          rw [walkEnd_append, hwse]
          by_cases hjj₀ : j = j₀
          · subst hjj₀; simp [j₀]
          · rw [Function.update_of_ne hjj₀, hwe j]
            have hne : j.val ≠ m' := fun h => hjj₀ (Fin.ext h)
            by_cases h1 : j = i₁
            · simp [h1]
            · by_cases h2 : j.val < m'
              · simp [h1, h2, show j.val < m' + 1 by omega]
              · simp [h1, h2, show ¬ j.val < m' + 1 by omega]
    obtain ⟨w₂, hw₂s, hw₂e⟩ := hall d le_rfl
    have hcat : ∀ (P : ZPt d → Prop) (a : ZPt d) (L₁ L₂ : List (Fin d × Bool)),
        walkStaysIn P a L₁ → walkStaysIn P (walkEnd a L₁) L₂ → walkStaysIn P a (L₁ ++ L₂) := by
      intro P a L₁ L₂ h1 h2
      induction L₁ generalizing a with
      | nil => exact h2
      | cons s r ih => exact ⟨h1.1, ih _ h1.2 h2⟩
    refine ⟨w₁ ++ w₂, hcat _ x w₁ w₂ hw₁s (by rwa [hw₁e]), ?_⟩
    rw [walkEnd_append, hw₁e]
    funext j; rw [hw₂e j]; simp [j.isLt]
  -- Reverse a walk in ZPt d
  let revWalk : List (Fin d × Bool) → List (Fin d × Bool) :=
    fun w => (w.reverse).map (fun s => (s.1, !s.2))
  have hrev : ∀ (P : ZPt d → Prop) (x : ZPt d) (w : List (Fin d × Bool)),
      walkStaysIn P x w →
      walkStaysIn P (walkEnd x w) (revWalk w) ∧ walkEnd (walkEnd x w) (revWalk w) = x := by
    intro P x w hw
    induction w generalizing x with
    | nil => exact ⟨hw, rfl⟩
    | cons s rest ih =>
      obtain ⟨h1, h2⟩ := ih (x + stepDir s) hw.2
      have hback : x + stepDir s + stepDir (s.1, !s.2) = x := by
        rcases s with ⟨i, b⟩; funext k; cases b <;> by_cases hk : k = i <;> simp [stepDir, eVec, hk]
      have hcat : ∀ (a : ZPt d) (L : List (Fin d × Bool)) (t : Fin d × Bool),
          walkStaysIn P a L → P (walkEnd a L + stepDir t) → walkStaysIn P a (L ++ [t]) := by
        intro a L t hL hP
        induction L generalizing a with
        | nil => exact ⟨hL, hP⟩
        | cons a' r' ih' => exact ⟨hL.1, ih' _ hL.2 hP⟩
      simp only [revWalk, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, walkEnd]
      refine ⟨hcat _ _ _ h1 ?_, ?_⟩
      · rw [h2, hback]; exact hw.1
      · rw [walkEnd_append, h2, walkEnd, walkEnd, hback]
  obtain ⟨wu, hwus, hwue⟩ := htoM u hu
  obtain ⟨wv, hwvs, hwve⟩ := htoM v hv
  obtain ⟨hwvrs, hwvre⟩ := hrev _ v wv hwvs
  rw [hwve] at hwvrs hwvre
  have hcat : ∀ (P : ZPt d → Prop) (a : ZPt d) (L₁ L₂ : List (Fin d × Bool)),
      walkStaysIn P a L₁ → walkStaysIn P (walkEnd a L₁) L₂ → walkStaysIn P a (L₁ ++ L₂) := by
    intro P a L₁ L₂ h1 h2
    induction L₁ generalizing a with
    | nil => exact h2
    | cons s r ih => exact ⟨h1.1, ih _ h1.2 h2⟩
  exact ⟨wu ++ revWalk wv, hcat _ u wu (revWalk wv) hwus (by rwa [hwue]), by
    rw [walkEnd_append, hwue, hwvre]⟩

/-- Exterior of a finite set `D ⊂ ℤ^d` (`d ≥ 2`): vertices outside `D` that can reach a point
strictly above every coordinate of every element of `D` by an `l1`-walk avoiding `D`. -/
def inExterior {d : ℕ} (D : Finset (ZPt d)) (y : ZPt d) : Prop :=
  ∃ (w : List (Fin d × Bool)),
    walkStaysIn (fun z => z ∉ D) y w ∧ ∀ x ∈ D, ∀ i : Fin d, x i < walkEnd y w i

theorem inExterior_not_mem {d : ℕ} {D : Finset (ZPt d)} {y : ZPt d} (h : inExterior D y) :
    y ∉ D := by
  rcases h with ⟨w, hws, _⟩
  cases w with
  | nil => exact hws
  | cons _ _ => exact hws.1

theorem walkStaysIn_append {d : ℕ} {P : ZPt d → Prop} {x : ZPt d} {w₁ w₂ : List (Fin d × Bool)}
    (h1 : walkStaysIn P x w₁) (h2 : walkStaysIn P (walkEnd x w₁) w₂) :
    walkStaysIn P x (w₁ ++ w₂) := by
  induction w₁ generalizing x with
  | nil => exact h2
  | cons s r ih => exact ⟨h1.1, ih h1.2 h2⟩

theorem walkStaysIn_mono {d : ℕ} {P Q : ZPt d → Prop} (hPQ : ∀ z, P z → Q z)
    {x : ZPt d} {w : List (Fin d × Bool)} (h : walkStaysIn P x w) :
    walkStaysIn Q x w := by
  induction w generalizing x with
  | nil => exact hPQ x h
  | cons s r ih => exact ⟨hPQ x h.1, ih h.2⟩

def revWalk {d : ℕ} (w : List (Fin d × Bool)) : List (Fin d × Bool) :=
  (w.reverse).map (fun s => (s.1, !s.2))

theorem revWalk_spec {d : ℕ} {P : ZPt d → Prop} (x : ZPt d) (w : List (Fin d × Bool))
    (hw : walkStaysIn P x w) :
    walkStaysIn P (walkEnd x w) (revWalk w) ∧ walkEnd (walkEnd x w) (revWalk w) = x := by
  induction w generalizing x with
  | nil => exact ⟨hw, rfl⟩
  | cons s rest ih =>
    obtain ⟨h1, h2⟩ := ih (x + stepDir s) hw.2
    have hback : x + stepDir s + stepDir (s.1, !s.2) = x := by
      rcases s with ⟨i, b⟩; funext k; cases b <;> by_cases hk : k = i <;> simp [stepDir, eVec, hk]
    have hrev_cons : revWalk (s :: rest) = revWalk rest ++ [(s.1, !s.2)] := by
      simp [revWalk]
    rw [hrev_cons, walkEnd]
    refine ⟨walkStaysIn_append h1 ?_, ?_⟩
    · rw [h2]
      exact ⟨by cases rest with | nil => exact hw.2 | cons _ _ => exact hw.2.1,
        by rw [hback]; exact hw.1⟩
    · rw [walkEnd_append, h2, walkEnd, walkEnd, hback]

/-- Fill all bounded complementary components of a finite nonempty `D`. -/
noncomputable def fillHoles {d : ℕ} (D : Finset (ZPt d)) : Finset (ZPt d) := by
  classical
  exact if hD : D.Nonempty then
    (rectBox (bboxMin D hD) (bboxMax D hD)).filter (fun y => ¬ inExterior D y)
  else ∅

theorem subset_fillHoles {d : ℕ} (D : Finset (ZPt d)) : D ⊆ fillHoles D := by
  classical
  intro x hx
  have hD : D.Nonempty := ⟨x, hx⟩
  simp only [fillHoles, hD, ↓reduceDIte, Finset.mem_filter, mem_rectBox_iff]
  refine ⟨fun i => ⟨Finset.inf'_le (f := fun y : ZPt d => y i) hx,
    Finset.le_sup' (f := fun y : ZPt d => y i) hx⟩, fun hex => inExterior_not_mem hex hx⟩

theorem fillHoles_subset_bbox {d : ℕ} (D : Finset (ZPt d)) (hD : D.Nonempty) :
    fillHoles D ⊆ rectBox (bboxMin D hD) (bboxMax D hD) := by
  classical
  simp only [fillHoles, hD, ↓reduceDIte]
  exact Finset.filter_subset _ _

theorem not_mem_fillHoles_iff {d : ℕ} (hd : 2 ≤ d) (D : Finset (ZPt d)) (y : ZPt d) :
    y ∉ fillHoles D ↔ inExterior D y := by
  classical
  by_cases hD : D.Nonempty
  · simp only [fillHoles, hD, ↓reduceDIte, Finset.mem_filter, mem_rectBox_iff, not_and, not_not]
    constructor
    · intro h
      by_cases hin : inBBox (bboxMin D hD) (bboxMax D hD) y
      · exact h hin
      · let z₀ : ZPt d := fun i => bboxMax D hD i + 1
        have hz₀_out : ¬ inBBox (bboxMin D hD) (bboxMax D hD) z₀ := by
          intro hz; have := (hz ⟨0, by omega⟩).2; simp only [z₀] at this; omega
        obtain ⟨w, hws, hwe⟩ :=
          rectBox_compl_l1_connected hd (bboxMin D hD) (bboxMax D hD) y z₀ hin hz₀_out
        refine ⟨w, walkStaysIn_mono (fun z hz hzD => hz (fun i =>
          ⟨Finset.inf'_le (f := fun u : ZPt d => u i) hzD,
           Finset.le_sup' (f := fun u : ZPt d => u i) hzD⟩)) hws, ?_⟩
        intro x hx i
        rw [hwe]
        have := Finset.le_sup' (f := fun u : ZPt d => u i) hx
        simp only [z₀, bboxMax]; omega
    · intro hex _
      exact hex
  · simp only [fillHoles, hD, ↓reduceDIte, Finset.notMem_empty, not_false_eq_true, true_iff]
    have hemp : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    subst hemp
    exact ⟨[], by simp [walkStaysIn], by simp⟩

theorem fillHoles_compl_connected {d : ℕ} (hd : 2 ≤ d) (D : Finset (ZPt d)) :
    ∀ u : ZPt d, u ∉ fillHoles D → ∀ v : ZPt d, v ∉ fillHoles D →
      ∃ w : List (Fin d × Bool),
        walkStaysIn (fun y => y ∉ fillHoles D) u w ∧ walkEnd u w = v := by
  intro u hu v hv
  have hstay_ext : ∀ (a : ZPt d) (L : List (Fin d × Bool)),
      walkStaysIn (fun z => z ∉ D) a L → inExterior D (walkEnd a L) →
      walkStaysIn (fun z => z ∉ fillHoles D) a L := by
    intro a L hL hend
    induction L generalizing a with
    | nil => exact (not_mem_fillHoles_iff hd D a).mpr hend
    | cons s r ih =>
      refine ⟨(not_mem_fillHoles_iff hd D a).mpr ?_, ih (a + stepDir s) hL.2 hend⟩
      rcases hend with ⟨w_ext, hw_s, hw_top⟩
      exact ⟨(s :: r) ++ w_ext, walkStaysIn_append hL hw_s, by rw [walkEnd_append]; exact hw_top⟩
  by_cases hD : D.Nonempty
  · obtain ⟨wu, hwus, hzutop⟩ := (not_mem_fillHoles_iff hd D u).mp hu
    obtain ⟨wv, hwvs, hzvtop⟩ := (not_mem_fillHoles_iff hd D v).mp hv
    have hzu_out : ¬ inBBox (bboxMin D hD) (bboxMax D hD) (walkEnd u wu) := by
      intro hin
      obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' hD (fun z : ZPt d => z ⟨0, by omega⟩)
      have h1 := hzutop x₀ hx₀ ⟨0, by omega⟩
      have h2 := (hin ⟨0, by omega⟩).2
      change walkEnd u wu ⟨0, by omega⟩ ≤ D.sup' hD (fun z : ZPt d => z ⟨0, by omega⟩) at h2
      omega
    have hzv_out : ¬ inBBox (bboxMin D hD) (bboxMax D hD) (walkEnd v wv) := by
      intro hin
      obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' hD (fun z : ZPt d => z ⟨0, by omega⟩)
      have h1 := hzvtop x₀ hx₀ ⟨0, by omega⟩
      have h2 := (hin ⟨0, by omega⟩).2
      change walkEnd v wv ⟨0, by omega⟩ ≤ D.sup' hD (fun z : ZPt d => z ⟨0, by omega⟩) at h2
      omega
    obtain ⟨wmid, hwmids, hwmide⟩ :=
      rectBox_compl_l1_connected hd (bboxMin D hD) (bboxMax D hD)
        (walkEnd u wu) (walkEnd v wv) hzu_out hzv_out
    have hmid_notD : walkStaysIn (fun z => z ∉ D) (walkEnd u wu) wmid :=
      walkStaysIn_mono (fun z hz hzD => hz (fun i =>
        ⟨Finset.inf'_le (f := fun a : ZPt d => a i) hzD,
         Finset.le_sup' (f := fun a : ZPt d => a i) hzD⟩)) hwmids
    obtain ⟨hwvrs, hwvre⟩ := revWalk_spec v wv hwvs
    have hext_v : inExterior D v := (not_mem_fillHoles_iff hd D v).mp hv
    let w := wu ++ wmid ++ revWalk wv
    have hw_end : walkEnd u w = v := by
      simp only [w, walkEnd_append, hwmide, hwvre]
    have hw_notD : walkStaysIn (fun z => z ∉ D) u w :=
      walkStaysIn_append (walkStaysIn_append hwus hmid_notD) (by rwa [walkEnd_append, hwmide])
    exact ⟨w, hstay_ext u w hw_notD (by rwa [hw_end]), hw_end⟩
  · have hemp : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    subst hemp
    let lo : ZPt d := fun i => max (u i) (v i) + 1
    have hu_out : ¬ inBBox lo lo u := fun h => by have := (h ⟨0, by omega⟩).1; simp [lo] at this
    have hv_out : ¬ inBBox lo lo v := fun h => by have := (h ⟨0, by omega⟩).1; simp [lo] at this
    obtain ⟨w, _, hwe⟩ := rectBox_compl_l1_connected hd lo lo u v hu_out hv_out
    have hfh : fillHoles (∅ : Finset (ZPt d)) = ∅ := by classical simp [fillHoles]
    refine ⟨w, ?_, hwe⟩
    have htriv : ∀ (a : ZPt d) (L : List (Fin d × Bool)), walkStaysIn (fun z => z ∉ fillHoles ∅) a L := by
      intro a L; induction L generalizing a with
      | nil => simp [hfh, walkStaysIn]
      | cons s r ih => exact ⟨by simp [hfh], ih _⟩
    exact htriv u w

theorem outerBdry_fillHoles_adj_D {d : ℕ} (hd : 2 ≤ d) (D : Finset (ZPt d))
    {y : ZPt d} (hy : y ∈ outerBdry (fillHoles D)) :
    ∃ x ∈ D, l1Adj x y := by
  obtain ⟨hy_not, x, hxH, s, rfl⟩ := (mem_outerBdry_iff (fillHoles D) y).mp hy
  refine ⟨x, ?_, s, rfl⟩
  by_contra hxD
  obtain ⟨w, hws, htop⟩ := (not_mem_fillHoles_iff hd D (x + stepDir s)).mp hy_not
  have hext : inExterior D x := ⟨s :: w, ⟨hxD, hws⟩, htop⟩
  exact ((not_mem_fillHoles_iff hd D x).mpr hext) hxH

theorem fillHoles_connected {d : ℕ} (hd : 2 ≤ d) (D : Finset (ZPt d))
    (hD_conn : ∀ u ∈ D, ∀ v ∈ D, ∃ w : List (Fin d × Bool),
      walkStaysIn (fun y => y ∈ D) u w ∧ walkEnd u w = v) :
    ∀ u ∈ fillHoles D, ∀ v ∈ fillHoles D, ∃ w : List (Fin d × Bool),
      walkStaysIn (fun y => y ∈ fillHoles D) u w ∧ walkEnd u w = v := by
  -- Every y ∈ fillHoles D connects inside fillHoles D to some x ∈ D along a +e_0 ray
  have htoD : ∀ y ∈ fillHoles D, ∃ (x : ZPt d) (w : List (Fin d × Bool)),
      x ∈ D ∧ walkStaysIn (fun z => z ∈ fillHoles D) y w ∧ walkEnd y w = x := by
    intro y hy
    have hD : D.Nonempty := by
      by_contra hem
      have : fillHoles D = ∅ := by classical simp [fillHoles, hem]
      rw [this] at hy; simp at hy
    -- Walk in +e_0 direction until reaching coordinate 0 > bboxMax D 0; must hit D first!
    let i₀ : Fin d := ⟨0, by omega⟩
    let M : ℤ := bboxMax D hD i₀ + 1
    have hy_le : y i₀ ≤ bboxMax D hD i₀ :=
      ((mem_rectBox_iff _ _ _).mp (fillHoles_subset_bbox D hD hy) i₀).2
    let K : ℕ := (M - y i₀).toNat
    have hex_hit : ∃ k : ℕ, k ≤ K ∧ y + (k : ℤ) • eVec i₀ ∈ D := by
      by_contra hno
      push Not at hno
      -- Then the ray of length K avoids D and ends strictly outside bboxMax D in coord 0!
      have hray : ∀ m : ℕ, m ≤ K →
          walkStaysIn (fun z => z ∉ D) y (List.replicate m (i₀, true)) ∧
          walkEnd y (List.replicate m (i₀, true)) = y + (m : ℤ) • eVec i₀ := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨?_, by simp [walkEnd]⟩
          change y ∉ D
          simpa using hno 0 (Nat.zero_le K)
        | succ m' ihm =>
          intro hm
          obtain ⟨hs, he⟩ := ihm (by omega)
          have hrep : List.replicate (m' + 1) (i₀, true) =
              List.replicate m' (i₀, true) ++ [(i₀, true)] := List.replicate_succ'
          rw [hrep]
          have hnext : y + (m' : ℤ) • eVec i₀ + stepDir (i₀, true) =
              y + ((m' + 1 : ℕ) : ℤ) • eVec i₀ := by
            funext j; by_cases hj : j = i₀ <;> simp [stepDir, eVec, hj] <;> ring
          refine ⟨walkStaysIn_append hs ?_, ?_⟩
          · rw [he]
            exact ⟨hno m' (by omega), by rw [hnext]; exact hno (m' + 1) hm⟩
          · rw [walkEnd_append, he, walkEnd, walkEnd, hnext]
      obtain ⟨hray_s, hray_e⟩ := hray K le_rfl
      have hend_out : ¬ inBBox (bboxMin D hD) (bboxMax D hD) (y + (K : ℤ) • eVec i₀) := by
        intro hin
        have hc := (hin i₀).2
        have heq : (y + (K : ℤ) • eVec i₀) i₀ = M := by
          simp only [Pi.add_apply, Pi.smul_apply, eVec, ↓reduceIte, smul_eq_mul, mul_one, K]
          omega
        rw [heq] at hc; simp only [M] at hc; omega
      have hex_end : inExterior D (y + (K : ℤ) • eVec i₀) := by
        rw [← not_mem_fillHoles_iff hd D]
        intro hmem
        exact hend_out ((mem_rectBox_iff _ _ _).mp (fillHoles_subset_bbox D hD hmem))
      rcases hex_end with ⟨w₂, hw₂s, hw₂t⟩
      have hexy : inExterior D y :=
        ⟨List.replicate K (i₀, true) ++ w₂,
         walkStaysIn_append hray_s (by rwa [hray_e]),
         by rw [walkEnd_append, hray_e]; exact hw₂t⟩
      exact ((not_mem_fillHoles_iff hd D y).mpr hexy) hy
    classical
    let k₀ := Nat.find hex_hit
    have hk₀_spec : k₀ ≤ K ∧ y + (k₀ : ℤ) • eVec i₀ ∈ D := Nat.find_spec hex_hit
    have hnotD_lt : ∀ r < k₀, y + (r : ℤ) • eVec i₀ ∉ D := fun r hr hmem =>
      Nat.find_min hex_hit hr ⟨by omega, hmem⟩
    -- Every point along the segment 0..k₀ stays in fillHoles D
    have hseg : ∀ m : ℕ, m ≤ k₀ →
        walkStaysIn (fun z => z ∈ fillHoles D) y (List.replicate m (i₀, true)) ∧
        walkEnd y (List.replicate m (i₀, true)) = y + (m : ℤ) • eVec i₀ := by
      intro m
      induction m with
      | zero => intro _; exact ⟨hy, by simp [walkEnd]⟩
      | succ m' ihm =>
        intro hm
        obtain ⟨hs, he⟩ := ihm (by omega)
        have hrep : List.replicate (m' + 1) (i₀, true) =
            List.replicate m' (i₀, true) ++ [(i₀, true)] := List.replicate_succ'
        rw [hrep]
        have hnext : y + (m' : ℤ) • eVec i₀ + stepDir (i₀, true) =
            y + ((m' + 1 : ℕ) : ℤ) • eVec i₀ := by
          funext j; by_cases hj : j = i₀ <;> simp [stepDir, eVec, hj] <;> ring
        have hmem_next : y + ((m' + 1 : ℕ) : ℤ) • eVec i₀ ∈ fillHoles D := by
          by_cases hlast : m' + 1 = k₀
          · rw [hlast]; exact subset_fillHoles D hk₀_spec.2
          · by_contra hnot
            obtain ⟨w_ext, hw_s, hw_t⟩ := (not_mem_fillHoles_iff hd D _).mp hnot
            -- Build D-avoiding walk from y to y + (m'+1)•eVec i₀
            have hpre : ∀ t : ℕ, t ≤ m' + 1 →
                walkStaysIn (fun z => z ∉ D) y (List.replicate t (i₀, true)) ∧
                walkEnd y (List.replicate t (i₀, true)) = y + (t : ℤ) • eVec i₀ := by
              intro t
              induction t with
              | zero => intro _; exact ⟨by change y ∉ D; simpa using hnotD_lt 0 (by omega), by simp [walkEnd]⟩
              | succ t' iht =>
                intro ht
                obtain ⟨hs', he'⟩ := iht (by omega)
                rw [List.replicate_succ']
                have hnx : y + (t' : ℤ) • eVec i₀ + stepDir (i₀, true) =
                    y + ((t' + 1 : ℕ) : ℤ) • eVec i₀ := by
                  funext j; by_cases hj : j = i₀ <;> simp [stepDir, eVec, hj] <;> ring
                refine ⟨walkStaysIn_append hs' ?_, by rw [walkEnd_append, he', walkEnd, walkEnd, hnx]⟩
                rw [he']
                exact ⟨hnotD_lt t' (by omega), by rw [hnx]; exact hnotD_lt (t' + 1) (by omega)⟩
            obtain ⟨hpre_s, hpre_e⟩ := hpre (m' + 1) le_rfl
            have hexy : inExterior D y :=
              ⟨List.replicate (m' + 1) (i₀, true) ++ w_ext,
               walkStaysIn_append hpre_s (by rwa [hpre_e]),
               by rw [walkEnd_append, hpre_e]; exact hw_t⟩
            exact ((not_mem_fillHoles_iff hd D y).mpr hexy) hy
        refine ⟨walkStaysIn_append hs ?_, by rw [walkEnd_append, he, walkEnd, walkEnd, hnext]⟩
        rw [he]
        have hcur_mem : y + (m' : ℤ) • eVec i₀ ∈ fillHoles D := by
          have := hs
          -- Walk ends in fillHoles D
          have hend_mem : ∀ (a : ZPt d) (L : List (Fin d × Bool)),
              walkStaysIn (fun z => z ∈ fillHoles D) a L → walkEnd a L ∈ fillHoles D := by
            intro a L hL; induction L generalizing a with
            | nil => exact hL | cons s r ih => exact ih _ hL.2
          rw [← he]; exact hend_mem y _ hs
        exact ⟨hcur_mem, by rw [hnext]; exact hmem_next⟩
    obtain ⟨hseg_s, hseg_e⟩ := hseg k₀ le_rfl
    exact ⟨y + (k₀ : ℤ) • eVec i₀, List.replicate k₀ (i₀, true), hk₀_spec.2, hseg_s, hseg_e⟩
  intro u hu v hv
  obtain ⟨xu, wu, hxuD, hwus, hwue⟩ := htoD u hu
  obtain ⟨xv, wv, hxvD, hwvs, hwve⟩ := htoD v hv
  obtain ⟨wmid, hwmids, hwmide⟩ := hD_conn xu hxuD xv hxvD
  have hmidH : walkStaysIn (fun z => z ∈ fillHoles D) xu wmid :=
    walkStaysIn_mono (fun z hz => subset_fillHoles D hz) hwmids
  obtain ⟨hwvrs, hwvre⟩ := revWalk_spec v wv hwvs
  refine ⟨wu ++ wmid ++ revWalk wv, ?_, ?_⟩
  · exact walkStaysIn_append (walkStaysIn_append hwus (by rwa [hwue]))
      (by rw [walkEnd_append, hwue, hwmide, ← hwve]; exact hwvrs)
  · rw [walkEnd_append, walkEnd_append, hwue, hwmide, ← hwve, hwvre]

/-- Any two disjoint `l1`-connected finite nonempty sets have filled sets that are either
disjoint or nested (Section 4.1). -/
theorem fillHoles_disjoint_or_nested {d : ℕ} (hd : 2 ≤ d)
    (D₁ D₂ : Finset (ZPt d)) (hdisj : Disjoint D₁ D₂)
    (h1_conn : ∀ u ∈ D₁, ∀ v ∈ D₁, ∃ w : List (Fin d × Bool),
      walkStaysIn (fun y => y ∈ D₁) u w ∧ walkEnd u w = v)
    (h2_conn : ∀ u ∈ D₂, ∀ v ∈ D₂, ∃ w : List (Fin d × Bool),
      walkStaysIn (fun y => y ∈ D₂) u w ∧ walkEnd u w = v) :
    Disjoint (fillHoles D₁) (fillHoles D₂) ∨
      fillHoles D₁ ⊆ fillHoles D₂ ∨ fillHoles D₂ ⊆ fillHoles D₁ := by
  -- Helper: if an l1-connected set S is disjoint from D and hits fillHoles D, then S ⊆ fillHoles D
  have hstay_inside : ∀ (D S : Finset (ZPt d)), Disjoint S D →
      (∀ u ∈ S, ∀ v ∈ S, ∃ w, walkStaysIn (fun y => y ∈ S) u w ∧ walkEnd u w = v) →
      (∃ u ∈ S, u ∈ fillHoles D) → S ⊆ fillHoles D := by
    intro D S hSD hSconn ⟨u, huS, huH⟩ v hvS
    by_contra hvnot
    obtain ⟨w, hws, hwe⟩ := hSconn u huS v hvS
    -- Walk w starts in fillHoles D and ends outside fillHoles D, so some step crosses into (fillHoles D)ᶜ
    have hcross : ∀ (a : ZPt d) (L : List (Fin d × Bool)),
        walkStaysIn (fun y => y ∈ S) a L → a ∈ fillHoles D → walkEnd a L ∉ fillHoles D →
        ∃ x ∈ S, x ∈ fillHoles D ∧ ∃ s : Fin d × Bool, x + stepDir s ∉ fillHoles D := by
      intro a L hL ha hnot
      induction L generalizing a with
      | nil => exact absurd ha hnot
      | cons s r ih =>
        by_cases hnext : a + stepDir s ∈ fillHoles D
        · exact ih (a + stepDir s) hL.2 hnext hnot
        · exact ⟨a, hL.1, ha, s, hnext⟩
    obtain ⟨x, hxS, hxH, s, hxs_not⟩ := hcross u w hws huH (by rwa [hwe])
    have hy_bdry : x + stepDir s ∈ outerBdry (fillHoles D) :=
      (mem_outerBdry_iff _ _).mpr ⟨hxs_not, x, hxH, s, rfl⟩
    -- Wait: x + stepDir s is in outerBdry, and x ∈ fillHoles D \ D gives contradiction directly!
    have hx_notD : x ∉ D := Finset.disjoint_left.mp hSD hxS
    obtain ⟨wext, hwext_s, hwext_t⟩ := (not_mem_fillHoles_iff hd D (x + stepDir s)).mp hxs_not
    have hexx : inExterior D x := ⟨s :: wext, ⟨hx_notD, hwext_s⟩, hwext_t⟩
    exact ((not_mem_fillHoles_iff hd D x).mpr hexx) hxH
  -- Helper: if D₂ ⊆ fillHoles D₁ then fillHoles D₂ ⊆ fillHoles D₁
  have hnest : ∀ (A B : Finset (ZPt d)), B ⊆ fillHoles A → fillHoles B ⊆ fillHoles A := by
    intro A B hBA y hyB
    by_contra hyA
    -- Connect y ∈ (fillHoles A)ᶜ to a point strictly above both A and B inside (fillHoles A)ᶜ
    let z₀ : ZPt d := fun i =>
      (if hA : A.Nonempty then bboxMax A hA i else 0) +
      (if hB : B.Nonempty then bboxMax B hB i else 0) +
      (if hA : A.Nonempty then |bboxMax A hA i| else 0) +
      (if hB : B.Nonempty then |bboxMax B hB i| else 0) + 1
    have hz₀_above_A : ∀ x ∈ A, ∀ i : Fin d, x i < z₀ i := by
      intro x hx i
      have hA : A.Nonempty := ⟨x, hx⟩
      have h1 : x i ≤ bboxMax A hA i := Finset.le_sup' (f := fun u : ZPt d => u i) hx
      simp only [z₀, hA, ↓reduceDIte]
      split_ifs with hB
      · linarith [abs_nonneg (bboxMax A hA i), neg_abs_le (bboxMax B hB i)]
      · linarith [abs_nonneg (bboxMax A hA i)]
    have hz₀_above_B : ∀ x ∈ B, ∀ i : Fin d, x i < z₀ i := by
      intro x hx i
      have hB : B.Nonempty := ⟨x, hx⟩
      have h1 : x i ≤ bboxMax B hB i := Finset.le_sup' (f := fun u : ZPt d => u i) hx
      simp only [z₀, hB, ↓reduceDIte]
      split_ifs with hA
      · linarith [neg_abs_le (bboxMax A hA i), abs_nonneg (bboxMax B hB i)]
      · linarith [abs_nonneg (bboxMax B hB i)]
    have hz₀_notA : z₀ ∉ fillHoles A :=
      (not_mem_fillHoles_iff hd A z₀).mpr ⟨[], fun hzA => by
        have := hz₀_above_A z₀ hzA ⟨0, by omega⟩; omega, hz₀_above_A⟩
    obtain ⟨w, hws, hwe⟩ := fillHoles_compl_connected hd A y hyA z₀ hz₀_notA
    have hws_notB : walkStaysIn (fun z => z ∉ B) y w :=
      walkStaysIn_mono (fun z hz hzB => hz (hBA hzB)) hws
    have hexy : inExterior B y := ⟨w, hws_notB, by rw [hwe]; exact hz₀_above_B⟩
    exact ((not_mem_fillHoles_iff hd B y).mpr hexy) hyB
  by_cases h21 : ∃ u ∈ D₂, u ∈ fillHoles D₁
  · right; right
    exact hnest D₁ D₂ (hstay_inside D₁ D₂ hdisj.symm h2_conn h21)
  · by_cases h12 : ∃ u ∈ D₁, u ∈ fillHoles D₂
    · right; left
      exact hnest D₂ D₁ (hstay_inside D₂ D₁ hdisj h1_conn h12)
    · left
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      -- fillHoles D₁ is l1-connected, disjoint from D₂, and hits fillHoles D₂ at z!
      have hFH1_disj_D2 : Disjoint (fillHoles D₁) D₂ := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact h21 ⟨u, hu2, hu1⟩
      have hsub : fillHoles D₁ ⊆ fillHoles D₂ :=
        hstay_inside D₂ (fillHoles D₁) hFH1_disj_D2 (fillHoles_connected hd D₁ h1_conn) ⟨z, hz1, hz2⟩
      have hD1_ne : D₁.Nonempty := by
        by_contra hem
        have : fillHoles D₁ = ∅ := by classical simp [fillHoles, hem]
        rw [this] at hz1; simp at hz1
      obtain ⟨x₁, hx₁⟩ := hD1_ne
      exact h12 ⟨x₁, hx₁, hsub (subset_fillHoles D₁ hx₁)⟩

/-! ### Step-8 blocked components, 4-neighborhoods, maximal filled sets, and detours -/

/-- `L^∞`-step-8 reachability inside a finite blocked set `B`. -/
def step8Adj {d : ℕ} (B : Finset (ZPt d)) (u v : ZPt d) : Prop :=
  u ∈ B ∧ v ∈ B ∧ linfDist u v ≤ 8

def step8Rel {d : ℕ} (B : Finset (ZPt d)) : ZPt d → ZPt d → Prop :=
  Relation.EqvGen (step8Adj B)

noncomputable def step8Comp {d : ℕ} (B : Finset (ZPt d)) (x : ZPt d) : Finset (ZPt d) := by
  classical exact B.filter (fun y => step8Rel B x y)

theorem mem_step8Comp_self {d : ℕ} {B : Finset (ZPt d)} {x : ZPt d} (hx : x ∈ B) :
    x ∈ step8Comp B x := by
  classical
  simp only [step8Comp, Finset.mem_filter]
  exact ⟨hx, Relation.EqvGen.refl x⟩

theorem step8Comp_eq_or_disjoint {d : ℕ} (B : Finset (ZPt d)) (x y : ZPt d) :
    step8Comp B x = step8Comp B y ∨ Disjoint (step8Comp B x) (step8Comp B y) := by
  classical
  by_cases h : step8Rel B x y
  · left; ext z
    simp only [step8Comp, Finset.mem_filter]
    exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hxz⟩,
      fun ⟨hz, hyz⟩ => ⟨hz, Relation.EqvGen.trans _ _ _ h hyz⟩⟩
  · right
    rw [Finset.disjoint_left]
    intro z hzx hzy
    simp only [step8Comp, Finset.mem_filter] at hzx hzy
    exact h (Relation.EqvGen.trans _ _ _ hzx.2 (Relation.EqvGen.symm _ _ hzy.2))

theorem step8Comp_sep {d : ℕ} (B : Finset (ZPt d)) {x y u v : ZPt d}
    (hdisj : Disjoint (step8Comp B x) (step8Comp B y))
    (hu : u ∈ step8Comp B x) (hv : v ∈ step8Comp B y) :
    9 ≤ linfDist u v := by
  classical
  by_contra hlt
  have hle : linfDist u v ≤ 8 := by omega
  have huB : u ∈ B := (Finset.mem_filter.mp hu).1
  have hvB : v ∈ B := (Finset.mem_filter.mp hv).1
  have hux : step8Rel B x u := (Finset.mem_filter.mp hu).2
  have hvy : step8Rel B y v := (Finset.mem_filter.mp hv).2
  have huv : step8Rel B u v := Relation.EqvGen.rel u v ⟨huB, hvB, hle⟩
  have hxv : step8Rel B x v := Relation.EqvGen.trans _ _ _ hux huv
  have hvx : v ∈ step8Comp B x := Finset.mem_filter.mpr ⟨hvB, hxv⟩
  exact Finset.disjoint_left.mp hdisj hvx hv

def fourNhbd {d : ℕ} (C : Finset (ZPt d)) : Finset (ZPt d) :=
  C.biUnion (fun x => boxZ d x 4)

theorem mem_fourNhbd_iff {d : ℕ} (C : Finset (ZPt d)) (y : ZPt d) :
    y ∈ fourNhbd C ↔ ∃ x ∈ C, linfDist x y ≤ 4 := by
  simp [fourNhbd, mem_boxZ_iff]

theorem fourNhbd_disjoint {d : ℕ} (B : Finset (ZPt d)) {x y : ZPt d}
    (hdisj : Disjoint (step8Comp B x) (step8Comp B y)) :
    Disjoint (fourNhbd (step8Comp B x)) (fourNhbd (step8Comp B y)) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  obtain ⟨u, hu, hzu⟩ := (mem_fourNhbd_iff _ _).mp hz1
  obtain ⟨v, hv, hzv⟩ := (mem_fourNhbd_iff _ _).mp hz2
  have hsep := step8Comp_sep B hdisj hu hv
  have htri := linfDist_triangle u z v
  rw [linfDist_comm z v] at htri
  omega

/-- Any two points in a cube `boxZ d x r` are `l1`-connected inside `boxZ d x r`. -/
theorem boxZ_l1_connected {d : ℕ} (x : ZPt d) (r : ℕ)
    {u v : ZPt d} (hu : u ∈ boxZ d x r) (hv : v ∈ boxZ d x r) :
    ∃ w : List (Fin d × Bool),
      walkStaysIn (fun z => z ∈ boxZ d x r) u w ∧ walkEnd u w = v := by
  -- Change coordinates 0..d-1 linearly from u i to v i, staying inside [x i - r, x i + r]
  have hstep1 : ∀ (a : ZPt d) (i : Fin d) (target : ℤ),
      a ∈ boxZ d x r → (x i - (r : ℤ) ≤ target ∧ target ≤ x i + (r : ℤ)) →
      ∃ w : List (Fin d × Bool),
        walkStaysIn (fun z => z ∈ boxZ d x r) a w ∧ walkEnd a w = Function.update a i target := by
    intro a i target ha ht
    set k := (target - a i).natAbs
    have haux : ∀ m : ℕ, m ≤ k →
        ∀ (y : ZPt d) (dir : Bool), y ∈ boxZ d x r →
          (if dir then target - y i = (m : ℤ) else y i - target = (m : ℤ)) →
          ∃ w : List (Fin d × Bool),
            walkStaysIn (fun z => z ∈ boxZ d x r) y w ∧ walkEnd y w = Function.update y i target := by
      intro m
      induction m with
      | zero =>
        intro _ y dir hy hdiff
        have hyeq : y = Function.update y i target := by
          funext j; by_cases hj : j = i
          · subst hj; cases dir <;> simp at hdiff ⊢ <;> omega
          · simp [hj]
        exact ⟨[], hy, by rw [walkEnd, ← hyeq]⟩
      | succ m' ihm =>
        intro hm y dir hy hdiff
        let y' := y + stepDir (i, dir)
        have hy'eq : y' = Function.update y i (y i + if dir then 1 else -1) := by
          funext j; by_cases hj : j = i <;> cases dir <;> simp [y', stepDir, eVec, hj, sub_eq_add_neg]
        have hy'_mem : y' ∈ boxZ d x r := by
          rw [mem_boxZ_iff] at hy ⊢
          unfold linfDist at hy ⊢
          rw [Finset.sup_le_iff] at hy ⊢
          intro j _
          rw [hy'eq]
          by_cases hj : j = i
          · subst j
            have h1 := hy i (Finset.mem_univ i)
            cases dir <;> simp at hdiff ⊢ <;> omega
          · rw [Function.update_of_ne hj]; exact hy j (Finset.mem_univ j)
        have hdiff' : if dir then target - y' i = (m' : ℤ) else y' i - target = (m' : ℤ) := by
          rw [hy'eq]; cases dir <;> simp at hdiff ⊢ <;> omega
        obtain ⟨w, hws, hwe⟩ := ihm (by omega) y' dir hy'_mem hdiff'
        refine ⟨(i, dir) :: w, ⟨hy, hws⟩, ?_⟩
        dsimp only [walkEnd]
        change walkEnd y' w = Function.update y i target
        rw [hwe, hy'eq]
        funext j; by_cases hj : j = i
        · subst j; simp
        · simp [hj]
    by_cases hle : a i ≤ target
    · exact haux k le_rfl a true ha (by simp; omega)
    · exact haux k le_rfl a false ha (by simp; omega)
  have hall : ∀ m : ℕ, m ≤ d →
      ∃ w : List (Fin d × Bool),
        walkStaysIn (fun z => z ∈ boxZ d x r) u w ∧
        ∀ j : Fin d, walkEnd u w j = if j.val < m then v j else u j := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], hu, fun j => by simp [walkEnd]⟩
    | succ m' ihm =>
      intro hm
      obtain ⟨w, hws, hwe⟩ := ihm (by omega)
      let i₀ : Fin d := ⟨m', by omega⟩
      have hcur_mem : walkEnd u w ∈ boxZ d x r := by
        have hend : ∀ (a : ZPt d) (L : List (Fin d × Bool)),
            walkStaysIn (fun z => z ∈ boxZ d x r) a L → walkEnd a L ∈ boxZ d x r := by
          intro a L hL; induction L generalizing a with | nil => exact hL | cons s r' ih => exact ih _ hL.2
        exact hend u w hws
      have hti : x i₀ - (r : ℤ) ≤ v i₀ ∧ v i₀ ≤ x i₀ + (r : ℤ) := by
        have hv' := (mem_boxZ_iff x v r).mp hv
        unfold linfDist at hv'
        have := Finset.le_sup (f := fun j : Fin d => (x j - v j).natAbs) (Finset.mem_univ i₀)
        omega
      obtain ⟨ws, hwss, hwse⟩ := hstep1 (walkEnd u w) i₀ (v i₀) hcur_mem hti
      refine ⟨w ++ ws, walkStaysIn_append hws hwss, fun j => ?_⟩
      rw [walkEnd_append, hwse]
      by_cases hj : j = i₀
      · subst hj; simp [i₀]
      · rw [Function.update_of_ne hj, hwe j]
        have hne : j.val ≠ m' := fun h => hj (Fin.ext h)
        by_cases hlt : j.val < m'
        · simp [hlt, show j.val < m' + 1 by omega]
        · simp [hlt, show ¬ j.val < m' + 1 by omega]
  obtain ⟨w, hws, hwe⟩ := hall d le_rfl
  exact ⟨w, hws, funext fun j => by rw [hwe j, if_pos j.isLt]⟩

theorem fourNhbd_step8Comp_connected {d : ℕ} (B : Finset (ZPt d)) (x₀ : ZPt d) :
    ∀ u ∈ fourNhbd (step8Comp B x₀), ∀ v ∈ fourNhbd (step8Comp B x₀),
      ∃ w : List (Fin d × Bool),
        walkStaysIn (fun y => y ∈ fourNhbd (step8Comp B x₀)) u w ∧ walkEnd u w = v := by
  -- Step 1: Any two step8Adj points a, b ∈ step8Comp B x₀ have intersecting 4-balls, hence are l1-connected in fourNhbd
  have hlink_adj : ∀ a b : ZPt d, a ∈ step8Comp B x₀ → b ∈ step8Comp B x₀ → linfDist a b ≤ 8 →
      ∃ w : List (Fin d × Bool),
        walkStaysIn (fun y => y ∈ fourNhbd (step8Comp B x₀)) a w ∧ walkEnd a w = b := by
    intro a b ha hb hab
    -- Midpoint m i = (a i + b i) / 2 lies in BOTH boxZ d a 4 and boxZ d b 4!
    let m : ZPt d := fun i => (a i + b i) / 2
    have hma : m ∈ boxZ d a 4 := by
      rw [mem_boxZ_iff]; unfold linfDist at hab ⊢; rw [Finset.sup_le_iff]; intro i _
      have := Finset.le_sup (f := fun j : Fin d => (a j - b j).natAbs) (Finset.mem_univ i)
      simp only [m]; omega
    have hmb : m ∈ boxZ d b 4 := by
      rw [mem_boxZ_iff]; unfold linfDist at hab ⊢; rw [Finset.sup_le_iff]; intro i _
      have := Finset.le_sup (f := fun j : Fin d => (a j - b j).natAbs) (Finset.mem_univ i)
      simp only [m]; omega
    have ha_self : a ∈ boxZ d a 4 := (mem_boxZ_iff a a 4).mpr (by simp [linfDist_self])
    have hb_self : b ∈ boxZ d b 4 := (mem_boxZ_iff b b 4).mpr (by simp [linfDist_self])
    obtain ⟨w₁, hw₁s, hw₁e⟩ := boxZ_l1_connected a 4 ha_self hma
    obtain ⟨w₂, hw₂s, hw₂e⟩ := boxZ_l1_connected b 4 hmb hb_self
    have h1s : walkStaysIn (fun y => y ∈ fourNhbd (step8Comp B x₀)) a w₁ :=
      walkStaysIn_mono (fun z hz => (mem_fourNhbd_iff _ _).mpr ⟨a, ha, (mem_boxZ_iff _ _ _).mp hz⟩) hw₁s
    have h2s : walkStaysIn (fun y => y ∈ fourNhbd (step8Comp B x₀)) m w₂ :=
      walkStaysIn_mono (fun z hz => (mem_fourNhbd_iff _ _).mpr ⟨b, hb, (mem_boxZ_iff _ _ _).mp hz⟩) hw₂s
    exact ⟨w₁ ++ w₂, walkStaysIn_append h1s (by rwa [hw₁e]), by rw [walkEnd_append, hw₁e, hw₂e]⟩
  have hrel_mem : ∀ a b : ZPt d, step8Rel B a b → (a ∈ B ↔ b ∈ B) := by
    intro a b hab
    induction hab with
    | rel u v huv => exact ⟨fun _ => huv.2.1, fun _ => huv.1⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hlink_rel : ∀ a b : ZPt d, step8Rel B a b → a ∈ step8Comp B x₀ →
      ∃ w : List (Fin d × Bool),
        walkStaysIn (fun y => y ∈ fourNhbd (step8Comp B x₀)) a w ∧ walkEnd a w = b := by
    intro a b hab ha
    induction hab with
    | rel u v huv =>
      have hv : v ∈ step8Comp B x₀ := by
        classical
        simp only [step8Comp, Finset.mem_filter] at ha ⊢
        exact ⟨huv.2.1, Relation.EqvGen.trans _ _ _ ha.2 (Relation.EqvGen.rel u v huv)⟩
      exact hlink_adj u v ha hv huv.2.2
    | refl u =>
      exact ⟨[], (mem_fourNhbd_iff _ _).mpr ⟨u, ha, by simp [linfDist_self]⟩, rfl⟩
    | symm u v huv ih =>
      have hu : u ∈ step8Comp B x₀ := by
        classical
        simp only [step8Comp, Finset.mem_filter] at ha ⊢
        exact ⟨(hrel_mem u v huv).mpr ha.1, Relation.EqvGen.trans _ _ _ ha.2 (Relation.EqvGen.symm _ _ huv)⟩
      obtain ⟨w, hws, hwe⟩ := ih hu
      obtain ⟨hwrs, hwre⟩ := revWalk_spec u w hws
      exact ⟨revWalk w, by rwa [hwe] at hwrs, by rwa [hwe] at hwre⟩
    | trans u v z huv hvz ih1 ih2 =>
      have hv : v ∈ step8Comp B x₀ := by
        classical
        simp only [step8Comp, Finset.mem_filter] at ha ⊢
        exact ⟨(hrel_mem u v huv).mp ha.1, Relation.EqvGen.trans _ _ _ ha.2 huv⟩
      obtain ⟨w₁, hw₁s, hw₁e⟩ := ih1 ha
      obtain ⟨w₂, hw₂s, hw₂e⟩ := ih2 hv
      exact ⟨w₁ ++ w₂, walkStaysIn_append hw₁s (by rwa [hw₁e]), by rw [walkEnd_append, hw₁e, hw₂e]⟩
  intro u hu v hv
  obtain ⟨a, ha, hua⟩ := (mem_fourNhbd_iff _ _).mp hu
  obtain ⟨b, hb, hvb⟩ := (mem_fourNhbd_iff _ _).mp hv
  have hab : step8Rel B a b := by
    classical
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp ha).2)
      (Finset.mem_filter.mp hb).2
  have ha_in : a ∈ boxZ d a 4 := (mem_boxZ_iff a a 4).mpr (by simp [linfDist_self])
  have hb_in : b ∈ boxZ d b 4 := (mem_boxZ_iff b b 4).mpr (by simp [linfDist_self])
  obtain ⟨w_ua, hwuas, hwuae⟩ := boxZ_l1_connected a 4 ((mem_boxZ_iff a u 4).mpr hua) ha_in
  obtain ⟨w_ab, hwabs, hwabe⟩ := hlink_rel a b hab ha
  obtain ⟨w_bv, hwbvs, hwbve⟩ := boxZ_l1_connected b 4 hb_in ((mem_boxZ_iff b v 4).mpr hvb)
  refine ⟨w_ua ++ w_ab ++ w_bv, ?_, by simp only [walkEnd_append, hwuae, hwabe, hwbve]⟩
  have h1s : walkStaysIn (fun y => y ∈ fourNhbd (step8Comp B x₀)) u w_ua :=
    walkStaysIn_mono (fun z hz => (mem_fourNhbd_iff _ _).mpr ⟨a, ha, (mem_boxZ_iff _ _ _).mp hz⟩) hwuas
  have h3s : walkStaysIn (fun y => y ∈ fourNhbd (step8Comp B x₀)) b w_bv :=
    walkStaysIn_mono (fun z hz => (mem_fourNhbd_iff _ _).mpr ⟨b, hb, (mem_boxZ_iff _ _ _).mp hz⟩) hwbvs
  exact walkStaysIn_append (walkStaysIn_append h1s (by rwa [hwuae])) (by rw [walkEnd_append, hwuae, hwabe]; exact h3s)

/-- Every vertex on `outerBdry (fillHoles (fourNhbd (step8Comp B x)))` has `linfDist ≥ 5`
from `step8Comp B x` and `linfDist ≥ 4` from every other vertex in `B`, so its 1-neighborhood
completely avoids `B`! -/
theorem outerBdry_filledComp_avoids_B {d : ℕ} (hd : 2 ≤ d) (B : Finset (ZPt d)) (x₀ : ZPt d)
    {v w : ZPt d} (hv : v ∈ outerBdry (fillHoles (fourNhbd (step8Comp B x₀))))
    (hvw : linfDist v w ≤ 1) : w ∉ B := by
  have hv_not : v ∉ fillHoles (fourNhbd (step8Comp B x₀)) := ((mem_outerBdry_iff _ _).mp hv).1
  obtain ⟨u, huD, hadj⟩ := outerBdry_fillHoles_adj_D hd (fourNhbd (step8Comp B x₀)) hv
  intro hwB
  -- Case 1: w ∈ step8Comp B x₀ -> linfDist w v ≤ 1 implies v ∈ fourNhbd (step8Comp B x₀) ⊆ fillHoles, contradiction!
  by_cases hwC : w ∈ step8Comp B x₀
  · have hv_inD : v ∈ fourNhbd (step8Comp B x₀) :=
      (mem_fourNhbd_iff _ _).mpr ⟨w, hwC, by rw [linfDist_comm]; omega⟩
    exact hv_not (subset_fillHoles _ hv_inD)
  · -- Case 2: w ∈ B \ step8Comp B x₀, while u ∈ fourNhbd (step8Comp B x₀) has some c ∈ step8Comp B x₀ with dist ≤ 4
    obtain ⟨c, hc, hcu⟩ := (mem_fourNhbd_iff _ _).mp huD
    have hdisj : Disjoint (step8Comp B x₀) (step8Comp B w) := by
      rcases step8Comp_eq_or_disjoint B x₀ w with heq | hdisj
      · exact absurd (heq ▸ mem_step8Comp_self hwB) hwC
      · exact hdisj
    have hsep := step8Comp_sep B hdisj hc (mem_step8Comp_self hwB)
    have h1 := linfDist_triangle c u v
    have h2 := linfDist_triangle c v w
    have huv := l1Adj_linfDist hadj
    omega

/-- Any two points on `outerBdry (fillHoles (fourNhbd (step8Comp B x₀)))` are joined by an
`l1`-walk completely avoiding `B`, every vertex of which lies within `linfDist ≤ 1` of the
outer boundary! -/
theorem outerBdry_filledComp_l1Walk {d : ℕ} (hd : 2 ≤ d) (B : Finset (ZPt d)) (x₀ : ZPt d)
    {v₁ v₂ : ZPt d}
    (hv₁ : v₁ ∈ outerBdry (fillHoles (fourNhbd (step8Comp B x₀))))
    (hv₂ : v₂ ∈ outerBdry (fillHoles (fourNhbd (step8Comp B x₀)))) :
    ∃ w : List (Fin d × Bool),
      walkStaysIn (fun z => z ∉ B ∧ ∃ b ∈ outerBdry (fillHoles (fourNhbd (step8Comp B x₀))),
        linfDist b z ≤ 1) v₁ w ∧
      walkEnd v₁ w = v₂ := by
  let H := fillHoles (fourNhbd (step8Comp B x₀))
  have hH_conn := fillHoles_connected hd (fourNhbd (step8Comp B x₀))
    (fourNhbd_step8Comp_connected B x₀)
  have hHc_conn := fillHoles_compl_connected hd (fourNhbd (step8Comp B x₀))
  obtain ⟨L, hL, hhead, hlast⟩ := outerBoundary_linf_connected H hH_conn hHc_conn hv₁ hv₂
  -- Expand each linfDist ≤ 1 step in L into a unit-cube l1-walk staying within linfDist ≤ 1 of outerBdry H
  have hexpand : ∀ (M : List (ZPt d)) (a b : ZPt d),
      linfChainIn (outerBdry H) M → M.head? = some a → M.getLast? = some b →
      ∃ w : List (Fin d × Bool),
        walkStaysIn (fun z => z ∉ B ∧ ∃ q ∈ outerBdry H, linfDist q z ≤ 1) a w ∧ walkEnd a w = b := by
    intro M
    induction M with
    | nil => intro a b hM; simp [linfChainIn] at hM
    | cons x xs ih =>
      intro a b hM hh hl
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
        refine ⟨[], ⟨outerBdry_filledComp_avoids_B hd B x₀ hM (by simp [linfDist_self]),
          x, hM, by simp [linfDist_self]⟩, rfl⟩
      | cons y ys =>
        have hne : (y :: ys) ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast?_cons_of_ne_nil hne] at hl
        obtain ⟨w_xy, _, hxy_end, hxy_stay⟩ := unitCube_l1Walk x y hM.2.1
        obtain ⟨w_rest, hrest_stay, hrest_end⟩ := ih y b hM.2.2 rfl hl
        have hxy_safe : walkStaysIn (fun z => z ∉ B ∧ ∃ q ∈ outerBdry H, linfDist q z ≤ 1) x w_xy :=
          walkStaysIn_mono (fun z hz => ⟨outerBdry_filledComp_avoids_B hd B x₀ hM.1
            (by rw [linfDist_comm]; exact hz.1), x, hM.1, by rw [linfDist_comm]; exact hz.1⟩) hxy_stay
        exact ⟨w_xy ++ w_rest, walkStaysIn_append hxy_safe (by rwa [hxy_end]),
          by rw [walkEnd_append, hxy_end, hrest_end]⟩
  exact hexpand L v₁ v₂ hL hhead hlast

/-- Nonemptiness of `outerBdry H` for any nonempty finite set `H ⊂ ℤ^d` (`d ≥ 1`). -/
theorem outerBdry_nonempty {d : ℕ} (hd : 1 ≤ d) {H : Finset (ZPt d)} (hH : H.Nonempty) :
    (outerBdry H).Nonempty := by
  let i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨x, hxH, hmax⟩ := Finset.exists_max_image H (fun u => u i₀) hH
  have hnot : x + eVec i₀ ∉ H := by
    intro hmem
    have hle := hmax (x + eVec i₀) hmem
    have : (x + eVec i₀) i₀ = x i₀ + 1 := by simp [eVec]
    omega
  exact ⟨x + eVec i₀, (mem_outerBdry_iff H _).mpr ⟨hnot, x, hxH, (i₀, true), rfl⟩⟩

/-- Collection of all filled component sets `H_C` for `B`. -/
noncomputable def allFilled {d : ℕ} (B : Finset (ZPt d)) : Finset (Finset (ZPt d)) := by
  classical exact B.image (fun x => fillHoles (fourNhbd (step8Comp B x)))

/-- Maximal filled sets `MaxH B` (pairwise disjoint, covering `B`). -/
noncomputable def maxFilled {d : ℕ} (B : Finset (ZPt d)) : Finset (Finset (ZPt d)) := by
  classical
  exact (allFilled B).filter (fun H => ∀ H' ∈ allFilled B, H ⊆ H' → H' = H)

theorem maxFilled_pairwise_disjoint {d : ℕ} (hd : 2 ≤ d) (B : Finset (ZPt d))
    {H₁ H₂ : Finset (ZPt d)} (h1 : H₁ ∈ maxFilled B) (h2 : H₂ ∈ maxFilled B) (hne : H₁ ≠ H₂) :
    Disjoint H₁ H₂ := by
  classical
  have h1a := (Finset.mem_filter.mp h1).1
  have h2a := (Finset.mem_filter.mp h2).1
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1a
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h2a
  rcases step8Comp_eq_or_disjoint B x₁ x₂ with heq | hdisj
  · exact absurd (congrArg (fun S => fillHoles (fourNhbd S)) heq) hne
  · rcases fillHoles_disjoint_or_nested hd _ _ (fourNhbd_disjoint B hdisj)
        (fourNhbd_step8Comp_connected B x₁) (fourNhbd_step8Comp_connected B x₂) with h | h | h
    · exact h
    · exact absurd ((Finset.mem_filter.mp h1).2 _ h2a h).symm hne
    · exact absurd ((Finset.mem_filter.mp h2).2 _ h1a h) hne

theorem exists_maxFilled_superset {d : ℕ} (B : Finset (ZPt d)) {H : Finset (ZPt d)}
    (hH : H ∈ allFilled B) : ∃ H' ∈ maxFilled B, H ⊆ H' := by
  classical
  let S := (allFilled B).filter (fun K => H ⊆ K)
  have hSne : S.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨hH, Finset.Subset.refl H⟩⟩
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image S Finset.card hSne
  have hMa : M ∈ allFilled B := (Finset.mem_filter.mp hM).1
  have hHM : H ⊆ M := (Finset.mem_filter.mp hM).2
  refine ⟨M, Finset.mem_filter.mpr ⟨hMa, fun K hKa hMK => ?_⟩, hHM⟩
  have hKS : K ∈ S := Finset.mem_filter.mpr ⟨hKa, hHM.trans hMK⟩
  have hcle : K.card ≤ M.card := hMmax K hKS
  exact (Finset.eq_of_subset_of_card_le hMK hcle).symm

theorem mem_maxFilled_of_mem_B {d : ℕ} (B : Finset (ZPt d)) {x : ZPt d} (hx : x ∈ B) :
    ∃ H ∈ maxFilled B, x ∈ H := by
  classical
  have hH : fillHoles (fourNhbd (step8Comp B x)) ∈ allFilled B :=
    Finset.mem_image_of_mem _ hx
  obtain ⟨M, hM, hsub⟩ := exists_maxFilled_superset B hH
  have hxD : x ∈ fourNhbd (step8Comp B x) :=
    (mem_fourNhbd_iff _ _).mpr ⟨x, mem_step8Comp_self hx, by simp [linfDist_self]⟩
  exact ⟨M, hM, hsub (subset_fillHoles _ hxD)⟩

/-- Canonical representative `rep H ∈ outerBdry H` for each nonempty finite set `H`. -/
noncomputable def filledRep {d : ℕ} (hd : 1 ≤ d) (H : Finset (ZPt d)) : ZPt d := by
  classical
  exact if hH : H.Nonempty then (outerBdry_nonempty hd hH).choose else 0

theorem filledRep_mem_outerBdry {d : ℕ} (hd : 1 ≤ d) {H : Finset (ZPt d)} (hH : H.Nonempty) :
    filledRep hd H ∈ outerBdry H := by
  classical
  simp only [filledRep, hH, ↓reduceDIte]
  exact (outerBdry_nonempty hd hH).choose_spec

/-- Rerouting map `ψ`: sends each vertex inside a maximal filled set `H ∈ maxFilled B` to
`filledRep H ∈ outerBdry H`, and leaves all other vertices fixed. -/
noncomputable def rerouteMap {d : ℕ} (hd : 1 ≤ d) (B : Finset (ZPt d)) (u : ZPt d) : ZPt d := by
  classical
  exact if h : ∃ H ∈ maxFilled B, u ∈ H then filledRep hd h.choose else u

theorem rerouteMap_eq_of_mem {d : ℕ} (hd : 2 ≤ d) (B : Finset (ZPt d))
    {H : Finset (ZPt d)} (hH : H ∈ maxFilled B) {u : ZPt d} (hu : u ∈ H) :
    rerouteMap (by omega) B u = filledRep (by omega) H := by
  classical
  have hex : ∃ K ∈ maxFilled B, u ∈ K := ⟨H, hH, hu⟩
  simp only [rerouteMap, hex, ↓reduceDIte]
  have hspec := hex.choose_spec
  have heq : hex.choose = H := by
    by_contra hne
    exact Finset.disjoint_left.mp (maxFilled_pairwise_disjoint hd B hspec.1 hH hne) hspec.2 hu
  rw [heq]

theorem rerouteMap_eq_self {d : ℕ} (hd : 1 ≤ d) (B : Finset (ZPt d)) {u : ZPt d}
    (hu : ∀ H ∈ maxFilled B, u ∉ H) :
    rerouteMap hd B u = u := by
  classical
  have hnot : ¬ ∃ H ∈ maxFilled B, u ∈ H := by rintro ⟨H, hH, huH⟩; exact hu H hH huH
  simp only [rerouteMap, hnot, ↓reduceDIte]

/-- Main Section 4.1 edge-detour theorem: for EVERY `l1`-edge `(u, v)`, there exists a simple
(`Nodup`) `l1`-walk `γ` from `ψ u` to `ψ v` completely avoiding `B`, such that every vertex on `γ`
either equals `u` or `v` or lies within `linfDist ≤ 1` of the outer boundary of a maximal filled set
containing `u` or `v` (and when `u, v` share a maximal filled set, `γ` is trivial `[ψ u]`). -/
theorem exists_simple_detourPath {d : ℕ} (hd : 2 ≤ d) (B : Finset (ZPt d))
    {u v : ZPt d} (huv : l1Adj u v) :
    let ψ := rerouteMap (by omega) B
    let Safe := fun z : ZPt d =>
      z ∉ B ∧ (z = u ∨ z = v ∨
        ∃ H ∈ maxFilled B, (u ∈ H ∨ v ∈ H) ∧ ∃ q ∈ outerBdry H, linfDist q z ≤ 1)
    ∃ γ : List (ZPt d),
      γ.Nodup ∧ γ.head? = some (ψ u) ∧ γ.getLast? = some (ψ v) ∧
      (∀ z ∈ γ, Safe z) ∧
      ∀ (j : ℕ) (hj : j + 1 < γ.length), l1Adj (γ[j]'(by omega)) (γ[j + 1]'hj) := by
  classical
  dsimp only
  set ψ := rerouteMap (by omega) B
  set Safe := fun z : ZPt d =>
    z ∉ B ∧ (z = u ∨ z = v ∨
      ∃ H ∈ maxFilled B, (u ∈ H ∨ v ∈ H) ∧ ∃ q ∈ outerBdry H, linfDist q z ≤ 1)
  -- Helper: any H ∈ maxFilled B comes from some x₀ ∈ B, so outerBdry H has safe walks
  have hmax_walk : ∀ H ∈ maxFilled B, (u ∈ H ∨ v ∈ H) →
      ∀ a ∈ outerBdry H, ∀ b ∈ outerBdry H,
        ∃ w : List (Fin d × Bool), walkStaysIn Safe a w ∧ walkEnd a w = b := by
    intro H hH huvH a ha b hb
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hH).1
    obtain ⟨w, hws, hwe⟩ := outerBdry_filledComp_l1Walk hd B x₀ ha hb
    refine ⟨w, walkStaysIn_mono (fun z hz => ⟨hz.1, Or.inr (Or.inr ⟨_, hH, huvH, hz.2⟩)⟩) hws, hwe⟩
  by_cases hu : ∃ H ∈ maxFilled B, u ∈ H
  · rcases hu with ⟨Hu, hHu, huHu⟩
    have hψu : ψ u = filledRep (by omega) Hu := rerouteMap_eq_of_mem hd B hHu huHu
    have hru_mem : filledRep (by omega) Hu ∈ outerBdry Hu :=
      filledRep_mem_outerBdry (by omega) ⟨u, huHu⟩
    by_cases hv : ∃ H ∈ maxFilled B, v ∈ H
    · rcases hv with ⟨Hv, hHv, hvHv⟩
      have hψv : ψ v = filledRep (by omega) Hv := rerouteMap_eq_of_mem hd B hHv hvHv
      have hrv_mem : filledRep (by omega) Hv ∈ outerBdry Hv :=
        filledRep_mem_outerBdry (by omega) ⟨v, hvHv⟩
      by_cases hsame : Hu = Hv
      · -- Same maximal filled set: trivial path [ψ u]
        subst hsame
        have hψeq : ψ u = ψ v := by rw [hψu, hψv]
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hHu).1
        have hsafe : Safe (ψ u) := by
          rw [hψu]
          exact ⟨outerBdry_filledComp_avoids_B hd B x₀ hru_mem (by simp [linfDist_self]),
            Or.inr (Or.inr ⟨_, hHu, Or.inl huHu, _, hru_mem, by simp [linfDist_self]⟩)⟩
        refine ⟨[ψ u], List.nodup_singleton _, rfl, by simp [hψeq], fun z hz => by
          simp at hz; subst hz; exact hsafe, fun j hj => by simp at hj⟩
      · -- Two distinct maximal filled sets Hu ≠ Hv: v ∈ outerBdry Hu and u ∈ outerBdry Hv!
        have hdisj := maxFilled_pairwise_disjoint hd B hHu hHv hsame
        have hv_bdry_u : v ∈ outerBdry Hu :=
          (mem_outerBdry_iff Hu v).mpr ⟨Finset.disjoint_right.mp hdisj hvHv, u, huHu, huv⟩
        have hu_bdry_v : u ∈ outerBdry Hv :=
          (mem_outerBdry_iff Hv u).mpr ⟨Finset.disjoint_left.mp hdisj huHu, v, hvHv, l1Adj_symm huv⟩
        obtain ⟨w₁, hw₁s, hw₁e⟩ := hmax_walk Hu hHu (Or.inl huHu) _ hru_mem v hv_bdry_u
        obtain ⟨w₂, hw₂s, hw₂e⟩ := hmax_walk Hv hHv (Or.inr hvHv) u hu_bdry_v _ hrv_mem
        obtain ⟨s, hs⟩ := l1Adj_symm huv
        have hstep_safe : walkStaysIn Safe v [s] := by
          refine ⟨?_, ?_⟩
          · have hv_end : Safe (walkEnd (filledRep (by omega) Hu) w₁) := by
              have hend : ∀ (a : ZPt d) (L : List (Fin d × Bool)), walkStaysIn Safe a L → Safe (walkEnd a L) := by
                intro a L hL; induction L generalizing a with | nil => exact hL | cons _ _ ih => exact ih _ hL.2
              exact hend _ w₁ hw₁s
            rwa [hw₁e] at hv_end
          · rw [← hs]
            cases w₂ with | nil => exact hw₂s | cons _ _ => exact hw₂s.1
        have hw_stay : walkStaysIn Safe (ψ u) (w₁ ++ [s] ++ w₂) := by
          rw [hψu]
          exact walkStaysIn_append (walkStaysIn_append hw₁s (by rwa [hw₁e]))
            (by rw [walkEnd_append, hw₁e, walkEnd, walkEnd, ← hs]; exact hw₂s)
        have hw_end : walkEnd (ψ u) (w₁ ++ [s] ++ w₂) = ψ v := by
          rw [hψu, hψv, walkEnd_append, walkEnd_append, hw₁e, walkEnd, walkEnd, ← hs, hw₂e]
        exact walk_loop_erase Safe (ψ u) (ψ v) (w₁ ++ [s] ++ w₂) hw_stay hw_end
    · -- u ∈ Hu, v ∉ any maxFilled B -> v ∈ outerBdry Hu!
      have hv_all : ∀ H ∈ maxFilled B, v ∉ H := fun H hH hvH => hv ⟨H, hH, hvH⟩
      have hψv : ψ v = v := rerouteMap_eq_self (by omega) B hv_all
      have hv_bdry_u : v ∈ outerBdry Hu :=
        (mem_outerBdry_iff Hu v).mpr ⟨hv_all Hu hHu, u, huHu, huv⟩
      obtain ⟨w₁, hw₁s, hw₁e⟩ := hmax_walk Hu hHu (Or.inl huHu) _ hru_mem v hv_bdry_u
      exact walk_loop_erase Safe (ψ u) (ψ v) w₁ (by rwa [hψu]) (by rw [hψu, hψv, hw₁e])
  · have hu_all : ∀ H ∈ maxFilled B, u ∉ H := fun H hH huH => hu ⟨H, hH, huH⟩
    have hψu : ψ u = u := rerouteMap_eq_self (by omega) B hu_all
    by_cases hv : ∃ H ∈ maxFilled B, v ∈ H
    · rcases hv with ⟨Hv, hHv, hvHv⟩
      have hψv : ψ v = filledRep (by omega) Hv := rerouteMap_eq_of_mem hd B hHv hvHv
      have hrv_mem : filledRep (by omega) Hv ∈ outerBdry Hv :=
        filledRep_mem_outerBdry (by omega) ⟨v, hvHv⟩
      have hu_bdry_v : u ∈ outerBdry Hv :=
        (mem_outerBdry_iff Hv u).mpr ⟨hu_all Hv hHv, v, hvHv, l1Adj_symm huv⟩
      obtain ⟨w₂, hw₂s, hw₂e⟩ := hmax_walk Hv hHv (Or.inr hvHv) u hu_bdry_v _ hrv_mem
      exact walk_loop_erase Safe (ψ u) (ψ v) w₂ (by rwa [hψu]) (by rw [hψu, hψv, hw₂e])
    · -- Neither u nor v is in any maxFilled B -> original edge [u, v]!
      have hv_all : ∀ H ∈ maxFilled B, v ∉ H := fun H hH hvH => hv ⟨H, hH, hvH⟩
      have hψv : ψ v = v := rerouteMap_eq_self (by omega) B hv_all
      have hu_notB : u ∉ B := fun huB => by
        obtain ⟨H, hH, huH⟩ := mem_maxFilled_of_mem_B B huB
        exact hu_all H hH huH
      have hv_notB : v ∉ B := fun hvB => by
        obtain ⟨H, hH, hvH⟩ := mem_maxFilled_of_mem_B B hvB
        exact hv_all H hH hvH
      obtain ⟨s, hs⟩ := huv
      have hstay : walkStaysIn Safe (ψ u) [s] := by
        rw [hψu]
        exact ⟨⟨hu_notB, Or.inl rfl⟩, by rw [← hs]; exact ⟨hv_notB, Or.inr (Or.inl rfl)⟩⟩
      exact walk_loop_erase Safe (ψ u) (ψ v) [s] hstay (by rw [hψu, hψv, walkEnd, walkEnd, ← hs])

end Conjectures.EdgePublic.TothArcDiscrepancyRate.HoleDetour
