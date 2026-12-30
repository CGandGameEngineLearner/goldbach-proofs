import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Populate

/-
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace CylinderSpace

open Set

def isolated (g : Gate) (r : R) (a : ℕ → ℕ) : Row :=
  ⟨r,a,0,fun _ => {Sum.inl g}⟩

theorem base_exists (g : Gate) :
    ∃ v : Row, (∀ n, v.B n = {Sum.inl g}) ∧
      ∀ A : Data, A (Sum.inl g) = v → Laws A (Sum.inl g) := by
  obtain ⟨r,hr⟩ := choose_outside (count_small g.property)
  have h : ∀ p ∈ ({g} : Set Gate), r ∉ exceptional p.val := by
    rintro _ rfl
    exact hr
  obtain ⟨a,e,_,f⟩ := diagonal (countable_singleton g) r h
    (monotone_const : Monotone (fun _ : ℕ => (0 : ℕ))) 0
  refine ⟨isolated g r a,fun _ => rfl,fun A eq => ?_⟩
  constructor
  · rw [eq]; exact e
  · rw [eq]; exact fun _ => rfl
  · rw [eq]; exact antitone_const
  · rw [eq]; exact countable_singleton _
  · intro n z hz
    have : z = Sum.inl g := by rw [eq] at hz; exact hz
    subst z
    exact Near.self _ _
  · intro n z hz
    have : z = Sum.inl g := by rw [eq] at hz; exact hz
    subst z
    exact fun _ _ _ => rfl
  · rw [eq]
    exact fun _ _ hx ne => (ne hx).elim
  · intro n t nt
    have m : Sum.inl g ∈ (A (Sum.inl g)).B n := by rw [eq]; rfl
    obtain ⟨l,hl⟩ := apart (nt _ m)
    refine ⟨l,fun z hz => ?_⟩
    have : z = Sum.inl g := by rw [eq] at hz; exact hz
    exact this.symm ▸ hl
  · intro p hp
    rw [eq] at hp ⊢
    obtain rfl := Sum.inl.inj (show (Sum.inl p : X) = Sum.inl g from hp)
    exact f _ rfl

def root (g : Gate) : Row := (base_exists g).choose

theorem root_single (g : Gate) (n : ℕ) : (root g).B n = {Sum.inl g} :=
  (base_exists g).choose_spec.1 n

def assemble (u : Stage → Row) : Data := Sum.elim root u

variable {u : Stage → Row}

theorem left_single (u : Stage → Row) (g : Gate) (n : ℕ) :
    (assemble u (Sum.inl g)).B n = {Sum.inl g} := root_single g n

theorem left_laws (u : Stage → Row) (g : Gate) : Laws (assemble u) (Sum.inl g) :=
  (base_exists g).choose_spec.2 _ rfl

theorem discrete_control (u : Stage → Row) (g : Gate) (v : Row) :
    Controls (Sum.inl g) (assemble u (Sum.inl g)) v := by
  intro n
  refine ⟨0,?_⟩
  rw [left_single]
  rintro x rfl
  rfl

theorem previous {j : Stage} (h : ∀ i < j, Step (assemble u) i) :
    Old (assemble u) j := by
  refine ⟨?_,?_,?_,left_single u⟩
  · rintro (g|i) hx
    · exact left_laws _ _
    · exact (h i (right_before.mp hx)).laws
  · rintro (g|i) hx
    · rw [left_single]; exact singleton_subset_iff.mpr hx
    · have hi := right_before.mp hx
      exact (h i hi).past.trans (insert_subset hx (before_mono hi))
  · rintro (g|i) hx y hy
    · exact discrete_control _ _ _
    have hi := right_before.mp hx
    cases y with
    | inl p => exact (h i hi).new _ (left_before _ _)
    | inr l =>
      rcases lt_trichotomy i l with il|eq|li
      · exact (h l (right_before.mp hy)).old _ (right_before.mpr il)
      · subst l; exact (h i hi).laws.self
      · exact (h i hi).new _ (right_before.mpr li)

end CylinderSpace
