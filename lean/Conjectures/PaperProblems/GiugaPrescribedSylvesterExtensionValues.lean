import Mathlib

theorem giugaSylvesterAux1 :
    (∑ x ∈ ({2, 3, 7, 43, 1807, 3263441} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 7, 43, 1807, 3263441} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem giugaSylvesterAux2 :
    (∑ x ∈ ({2, 3, 11, 23, 31, 47059, 2214502421} : Finset ℕ), (x : ℚ)⁻¹) -
      (∏ x ∈ ({2, 3, 11, 23, 31, 47059, 2214502421} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
  norm_num [Finset.sum_insert, Finset.sum_singleton,
    Finset.prod_insert, Finset.prod_singleton]

theorem Conjectures.PaperProblems.GiugaPrescribedSylvesterExtensionValues : (∀ n : ℕ, n ∈ ({1807, 3263441, 2214502421} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  have h1 : (∀ x ∈ ({2, 3, 7, 43, 1807, 3263441} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 7, 43, 1807, 3263441} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 7, 43, 1807, 3263441} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact giugaSylvesterAux1
  have h2 : (∀ x ∈ ({2, 3, 11, 23, 31, 47059, 2214502421} : Finset ℕ), 1 < x) ∧
      (∑ x ∈ ({2, 3, 11, 23, 31, 47059, 2214502421} : Finset ℕ), (x : ℚ)⁻¹) -
        (∏ x ∈ ({2, 3, 11, 23, 31, 47059, 2214502421} : Finset ℕ), (x : ℚ))⁻¹ = 1 := by
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact giugaSylvesterAux2
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl <;>
    first
      | exact ⟨{2, 3, 7, 43, 1807, 3263441}, 1, one_pos, h1.1,
          by simpa only [Nat.cast_one] using h1.2, by decide⟩
      | exact ⟨{2, 3, 11, 23, 31, 47059, 2214502421}, 1, one_pos, h2.1,
          by simpa only [Nat.cast_one] using h2.2, by decide⟩
