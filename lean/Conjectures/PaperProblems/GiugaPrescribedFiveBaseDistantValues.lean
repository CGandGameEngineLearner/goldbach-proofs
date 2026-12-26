import Mathlib

theorem giugaFiveBaseDistantAux :
    (∑ x ∈ ({2, 3, 7, 71, 103, 61441, 319853515} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 7, 71, 103, 61441, 319853515} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem Conjectures.PaperProblems.GiugaPrescribedFiveBaseDistantValues : (∀ n : ℕ, n ∈ ({61441, 319853515} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  have h1 : (∀ x ∈ ({2, 3, 7, 71, 103, 61441, 319853515} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 7, 71, 103, 61441, 319853515} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 7, 71, 103, 61441, 319853515} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact giugaFiveBaseDistantAux
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;>
    exact ⟨{2, 3, 7, 71, 103, 61441, 319853515}, 1, one_pos, h1.1,
      by simpa only [Nat.cast_one] using h1.2, by decide⟩
