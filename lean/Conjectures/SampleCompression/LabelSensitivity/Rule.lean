import Mathlib

/-! Labeled two-point reconstruction. The cost ignores repeated coordinates,
including repetitions up to complementation, by requiring all four traces on
each pair involved in the test. We count ordered pairs to avoid quotienting. -/

namespace PairRule

variable {X : Type}

abbrev Rule (X : Type) := X → X → Bool → Bool → X → Bool

def Rich (H : Set (X → Bool)) (i j : X) : Prop :=
  ∀ a b : Bool, ∃ f ∈ H, f i = a ∧ f j = b

def Works (H : Set (X → Bool)) (g : Rule X) : Prop :=
  (∀ i j a b, g i j a b = g j i b a) ∧
    ∀ h ∈ H, ∀ S : Finset X, 2 ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ k ∈ S, g i j (h i) (h j) k = h k

def Changes (g : Rule X) (i j k : X) : Prop :=
  ∃ a b c d, g i j a b k ≠ g i j c d k

def Active (H : Set (X → Bool)) (g : Rule X) (i j : X) : Prop :=
  Rich H i j ∧ ∃ k, Rich H i k ∧ Rich H j k ∧ Changes g i j k

noncomputable def Count (H : Set (X → Bool)) (g : Rule X) : ℕ :=
  {p : X × X | Active H g p.1 p.2}.ncard

theorem Rich.ne {H : Set (X → Bool)} {i j : X} (h : Rich H i j) : i ≠ j := by
  obtain ⟨_, _, ha, hb⟩ := h true false
  rintro rfl
  exact (by decide : true ≠ false) (ha.symm.trans hb)

theorem Rich.symm {H : Set (X → Bool)} {i j : X} (h : Rich H i j) : Rich H j i := by
  intro a b
  obtain ⟨f, hf, he, he'⟩ := h b a
  exact ⟨f, hf, he', he⟩

theorem Active.symm {H : Set (X → Bool)} {g : Rule X} (h : Works H g)
    {i j : X} (a : Active H g i j) : Active H g j i := by
  obtain ⟨hr, k, hi, hj, u, v, w, z, hne⟩ := a
  refine ⟨hr.symm, k, hj, hi, v, u, z, w, ?_⟩
  rwa [h.1 j i v u, h.1 j i z w]

end PairRule
