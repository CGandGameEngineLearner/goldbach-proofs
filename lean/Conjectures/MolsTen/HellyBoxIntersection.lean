import Mathlib

theorem Conjectures.MolsTen.HellyBoxIntersection : ∀ (n d : ℕ), 0 < n → ∀ (l r : Fin n → Fin d → ℝ), (∀ i j k, l i k ≤ r j k) → ∃ x : Fin d → ℝ, ∀ i k, l i k ≤ x k ∧ x k ≤ r i k := by
  intro n d hn l r h
  refine ⟨fun k => Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => l i k), ?_⟩
  intro i k
  constructor
  · exact Finset.le_sup' (fun i => l i k) (Finset.mem_univ i)
  · apply Finset.sup'_le
    intro j _
    exact h j i k
