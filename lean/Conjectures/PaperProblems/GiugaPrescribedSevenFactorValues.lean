import Mathlib

theorem Conjectures.PaperProblems.GiugaPrescribedSevenFactorValues : (∀ n : ℕ, n ∈ ({71, 103, 163, 1381, 67213, 713863, 775807} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  have h1 : (∀ x ∈ ({2, 3, 7, 59, 163, 1381, 775807} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 7, 59, 163, 1381, 775807} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 7, 59, 163, 1381, 775807} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.sum_insert, Finset.sum_singleton,
        Finset.prod_insert, Finset.prod_singleton]
  have h2 : (∀ x ∈ ({2, 3, 7, 71, 103, 67213, 713863} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 7, 71, 103, 67213, 713863} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 7, 71, 103, 67213, 713863} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [Finset.sum_insert, Finset.sum_singleton,
        Finset.prod_insert, Finset.prod_singleton]
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨{2, 3, 7, 59, 163, 1381, 775807}, 1, one_pos, h1.1,
          by simpa using h1.2, by decide⟩
      | exact ⟨{2, 3, 7, 71, 103, 67213, 713863}, 1, one_pos, h2.1,
          by simpa using h2.2, by decide⟩
