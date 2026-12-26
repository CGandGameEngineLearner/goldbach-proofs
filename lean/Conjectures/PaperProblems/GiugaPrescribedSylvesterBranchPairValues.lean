import Mathlib

theorem Conjectures.PaperProblems.GiugaPrescribedSylvesterBranchPairValues : (∀ n : ℕ, n ∈ ({7807, 32435} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  intro n hn
  exact ⟨{2,3,7,43,2533,7807,32435}, 1, by decide, by norm_num, by norm_num [Finset.sum_insert, Finset.prod_insert], by simp at hn ⊢; omega⟩
