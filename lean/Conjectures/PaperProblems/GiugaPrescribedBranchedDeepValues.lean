import Mathlib

theorem Conjectures.PaperProblems.GiugaPrescribedBranchedDeepValues : (∀ n : ℕ, n ∈ ({1811, 654133} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  intro n hn
  refine ⟨{2,3,7,43,1811,654133},1,by decide,by decide,?_,?_⟩
  · norm_num [Finset.sum_insert,Finset.prod_insert]
  · exact (show ({1811,654133} : Finset ℕ) ⊆ {2,3,7,43,1811,654133} by decide) hn
