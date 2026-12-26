import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.LabelEdge

/-! The three low pools, including the optional cycle that raises each control
label by one and lowers each terminal label by two. -/
namespace WAM.Label

variable {Y : Type}

def positive (adj : Bool) (n : ℕ) := 3 * n - 2 + adj.toNat
def negative (adj : Bool) (n : ℕ) := 3 * n - 1 + adj.toNat
def anchor (adj : Bool) (n : ℕ) := 3 * n - 2 * adj.toNat

def atA (adj : Bool) (s : Y → ZMod 3) (i j : Y → ℕ) (y : Y) : ℕ :=
  if s y = 1 then positive adj (i y) else negative adj (j y)
def atB (adj : Bool) (s : Y → ZMod 3) (i j : Y → ℕ) (y : Y) : ℕ :=
  if s y = 1 then negative adj (j y) else positive adj (i y)

def three (adj : Bool) (i j k : Y → ℕ) : Y ⊕ Y ⊕ Y → ℕ :=
  Sum.elim (fun y => anchor adj (k y))
    (Sum.elim (fun y => positive adj (i y)) (fun y => negative adj (j y)))

def swap (s : Y → ZMod 3) : Y ⊕ Y ⊕ Y → Y ⊕ Y ⊕ Y
  | .inl y => .inl y
  | .inr (.inl y) => if s y = 1 then .inr (.inl y) else .inr (.inr y)
  | .inr (.inr y) => if s y = 1 then .inr (.inr y) else .inr (.inl y)

lemma swap_inj (s : Y → ZMod 3) : Function.Injective (swap s) := by
  have h : Function.Involutive (swap s) := by
    rintro (y|y|y)
    · rfl
    · by_cases h : s y = 1 <;> simp [swap, h]
    · by_cases h : s y = 1 <;> simp [swap, h]
  exact h.injective

variable [Fintype Y]

abbrev Index (i : Y → ℕ) := Set.BijOn i Set.univ (Set.Icc 1 (Fintype.card Y))

lemma bounds {i : Y → ℕ} (hi : Index i) (y : Y) :
    1 ≤ i y ∧ i y ≤ Fintype.card Y := hi.1 (Set.mem_univ y)

lemma three_inj (adj : Bool) {i j k : Y → ℕ}
    (hi : Index i) (hj : Index j) (hk : Index k) :
    Function.Injective (three adj i j k) := by
  have hit : Function.Injective (fun y => anchor adj (k y)) := by
    intro y z he
    apply Set.injOn_univ.mp hk.2.1
    have hy := bounds hk y
    have hz := bounds hk z
    cases adj <;> simp [anchor] at he <;> omega
  have hip : Function.Injective (fun y => positive adj (i y)) := by
    intro y z he
    apply Set.injOn_univ.mp hi.2.1
    have hy := bounds hi y
    have hz := bounds hi z
    cases adj <;> simp [positive] at he <;> omega
  have hin : Function.Injective (fun y => negative adj (j y)) := by
    intro y z he
    apply Set.injOn_univ.mp hj.2.1
    have hy := bounds hj y
    have hz := bounds hj z
    cases adj <;> simp [negative] at he <;> omega
  apply hit.sumElim
  · apply hip.sumElim hin
    intro y z he
    have hy := bounds hi y
    have hz := bounds hj z
    cases adj <;> simp [positive, negative] at he <;> omega
  · rintro y (z|z) he
    · have hy := bounds hk y
      have hz := bounds hi z
      cases adj <;> simp [anchor, positive] at he <;> omega
    · have hy := bounds hk y
      have hz := bounds hj z
      cases adj <;> simp [anchor, negative] at he <;> omega

lemma three_bounds (adj : Bool) {i j k : Y → ℕ}
    (hi : Index i) (hj : Index j) (hk : Index k) (u : Y ⊕ Y ⊕ Y) :
    1 ≤ three adj i j k u ∧ three adj i j k u ≤ 3 * Fintype.card Y := by
  rcases u with y|y|y
  · have hy := bounds hk y
    cases adj <;> simp [three, anchor] <;> omega
  · have hy := bounds hi y
    cases adj <;> simp [three, positive] <;> omega
  · have hy := bounds hj y
    cases adj <;> simp [three, negative] <;> omega

end WAM.Label

namespace WAM.CutWitness.Reserved
open Finset Label

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

def slot (adj : Bool) (l : R.H → ℕ) (s : C.Y → ZMod 3) (i j k : C.Y → ℕ) :
    R.Roles → ℕ :=
  Sum.elim l (three adj i j k ∘ Label.swap s)

lemma slot_a (adj : Bool) (l : R.H → ℕ) (s : C.Y → ZMod 3) (i j k : C.Y → ℕ) (y : C.Y) :
    R.slot adj l s i j k (.inr (.inr (.inl y))) = atA adj s i j y := by
  by_cases h : s y = 1 <;> simp [slot, Label.swap, three, atA, h]

lemma slot_b (adj : Bool) (l : R.H → ℕ) (s : C.Y → ZMod 3) (i j k : C.Y → ℕ) (y : C.Y) :
    R.slot adj l s i j k (.inr (.inr (.inr y))) = atB adj s i j y := by
  by_cases h : s y = 1 <;> simp [slot, Label.swap, three, atB, h]

lemma slot_bounds (adj : Bool) {l : R.H → ℕ} (s : C.Y → ZMod 3) {i j k : C.Y → ℕ}
    (hl : Set.BijOn l Set.univ (Set.Icc (3*C.Y.card+1) (3*C.Y.card+R.H.card)))
    (hi : Index i) (hj : Index j) (hk : Index k) (u : R.Roles) :
    1 ≤ R.slot adj l s i j k u ∧ R.slot adj l s i j k u ≤ G.edgeFinset.card := by
  have hcard := R.edge_card
  rcases u with e|u
  · have h₁ : 3*C.Y.card + 1 ≤ l e ∧ l e ≤ 3*C.Y.card + R.H.card := hl.1 (Set.mem_univ e)
    change 1 ≤ l e ∧ l e ≤ _
    omega
  · have h := three_bounds adj hi hj hk (Label.swap s u)
    rw [Fintype.card_coe] at h
    change 1 ≤ three adj i j k (Label.swap s u) ∧ three adj i j k (Label.swap s u) ≤ _
    omega

lemma slot_inj (adj : Bool) {l : R.H → ℕ} (s : C.Y → ZMod 3) {i j k : C.Y → ℕ}
    (hl : Set.BijOn l Set.univ (Set.Icc (3*C.Y.card+1) (3*C.Y.card+R.H.card)))
    (hi : Index i) (hj : Index j) (hk : Index k) :
    Function.Injective (R.slot adj l s i j k) := by
  apply Function.Injective.sumElim (Set.injOn_univ.mp hl.2.1)
    ((three_inj adj hi hj hk).comp (swap_inj s))
  intro e u
  have h₁ : 3*C.Y.card + 1 ≤ l e := (hl.1 (Set.mem_univ e)).1
  have h := three_bounds adj hi hj hk (Label.swap s u)
  rw [Fintype.card_coe] at h
  change l e ≠ three adj i j k (Label.swap s u)
  omega

end WAM.CutWitness.Reserved
