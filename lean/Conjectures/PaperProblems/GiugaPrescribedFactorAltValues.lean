import Mathlib

theorem Conjectures.PaperProblems.GiugaPrescribedFactorAltValues : (∀ n : ℕ, n ∈ ({395, 779729} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  intro n hn
  refine ⟨{2, 3, 7, 47, 395, 779729}, 1, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  · norm_num [Finset.sum_insert, Finset.prod_insert]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> simp
