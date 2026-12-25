import Mathlib

theorem Conjectures.PaperProblems.GiugaPrescribedBranchedWideValues : (∀ n : ℕ, n ∈ ({1871, 51985} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  intro n hn
  refine ⟨{2,3,7,43,1871,51985},1,by decide,by decide,?_,?_⟩
  · norm_num [Finset.sum_insert,Finset.prod_insert]
  · exact (show ({1871,51985} : Finset ℕ) ⊆ {2,3,7,43,1871,51985} by decide) hn
