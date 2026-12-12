import Mathlib

/-- Restores the registered lemma `L-square-packing-piercing-count`. -/

theorem Conjectures.SquarePacking.PiercingCount :
    ∀ (n k : ℕ) (A : Fin n → Set (ℝ × ℝ)) (z : Fin k → ℝ × ℝ), (∀ i j, i ≠ j → Disjoint (A i) (A j)) → (∀ i, ∃ j, z j ∈ A i) → n ≤ k := by
  intro n k A z hdisj hz
  classical
  choose f hf using hz
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hd := hdisj i j hne
    have hmem : z (f i) ∈ A j := by
      rw [hij]
      exact hf j
    exact ((Set.disjoint_left.mp hd) (hf i)) hmem
  simpa using Fintype.card_le_of_injective f hinj
