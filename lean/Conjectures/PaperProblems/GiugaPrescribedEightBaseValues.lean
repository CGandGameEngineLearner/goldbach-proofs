import Mathlib

theorem Conjectures.PaperProblems.GiugaPrescribedEightBaseValues : (∀ n : ℕ, n ∈ ({521749, 15130715} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  intro n hn
  exact ⟨{2,3,13,17,37,257,521749,15130715}, 1, by decide, by norm_num, by norm_num [Finset.sum_insert, Finset.prod_insert], by simp at hn ⊢; omega⟩
