import Mathlib

theorem Conjectures.PaperProblems.GiugaPrescribedEightBaseWideValues : (∀ n : ℕ, n ∈ ({10937161, 24788231} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  intro n hn
  exact ⟨{2,3,7,47,475,2339,10937161,24788231}, 1, by decide, by norm_num, by norm_num [Finset.sum_insert, Finset.prod_insert], by simp at hn ⊢; omega⟩
