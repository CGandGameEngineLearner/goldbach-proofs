import Mathlib

open scoped commutatorElement

theorem Conjectures.PaperProblems.GiugaPrescribedEightBaseAltValues : ∀ n : ℕ, n ∈ ({253805, 333362609} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  refine ⟨{2, 3, 13, 17, 53, 83, 253805, 333362609}, 1, one_pos, ?_, ?_, ?_⟩
  · intro x hx
    fin_cases hx <;> norm_num
  · norm_num [Finset.sum_insert, Finset.prod_insert]
  · rcases hn with rfl | rfl <;> simp
