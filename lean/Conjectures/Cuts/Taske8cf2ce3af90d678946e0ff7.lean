import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

/-! Every zero count contributes the full squared threshold to the deficit sum. -/

open Finset

theorem Conjectures.Cuts.Taske8cf2ce3af90d678946e0ff7 : (∀ (x1 : Finset ℕ) (x2 : ℕ → ℕ) (x3 : ℝ), (0 : ℝ) ≤ x3 → ↑{x5 ∈ x1 | x2 x5 = (0 : ℕ)}.card * x3 ^ (2 : ℕ) ≤ ∑ x5 ∈ x1, Max.max (0 : ℝ) (x3 - ↑(x2 x5)) ^ (2 : ℕ)) := by
  intro s count t ht
  let z := s.filter fun n => count n = 0
  calc
    _ = ∑ _n ∈ z, t^2 := by simp [z]
    _ = ∑ n ∈ z, (max 0 (t-(count n:ℝ)))^2 := by
      apply sum_congr rfl
      intro n hn
      have hz := (mem_filter.mp hn).2
      simp only [hz, Nat.cast_zero, sub_zero, max_eq_right ht]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
