import Mathlib

-- The first five reciprocals leave 1/P with P = 779730.
-- The two new denominators satisfy (a - P)(b - P) = P² - 1.
theorem Conjectures.PaperProblems.GiugaPrescribedSevenBaseWideValues : (∀ n : ℕ, n ∈ ({788491, 70175789} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  let S : Finset ℕ := {2, 3, 7, 47, 395, 788491, 70175789}
  have hS : ∀ x ∈ S, 1 < x := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hsum : (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = 1 := by
    norm_num [S, Finset.sum_insert, Finset.sum_singleton,
      Finset.prod_insert, Finset.prod_singleton]
  intro n hn
  refine ⟨S, 1, one_pos, hS, by simpa only [Nat.cast_one] using hsum, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp [S]
