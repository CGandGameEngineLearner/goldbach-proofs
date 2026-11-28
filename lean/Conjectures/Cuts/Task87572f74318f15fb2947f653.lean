import Mathlib

namespace Conjectures.Cuts.Task87572f74318f15fb2947f653_aux

lemma weight_nonneg_of_two_le (x1 : ℕ) (_hx1 : (2 : ℕ) ≤ x1) :
    (0 : ℝ) ≤ (x1 : ℝ) / Real.log (x1 : ℝ) ^ (2 : ℕ) := by
  have hx0 : (0 : ℝ) ≤ (x1 : ℝ) := Nat.cast_nonneg x1
  have hlog : (0 : ℝ) ≤ Real.log (x1 : ℝ) ^ (2 : ℕ) := sq_nonneg (Real.log (x1 : ℝ))
  exact div_nonneg hx0 hlog

end Conjectures.Cuts.Task87572f74318f15fb2947f653_aux

theorem Conjectures.Cuts.Task87572f74318f15fb2947f653 :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → (0 : ℝ) ≤ ↑x1 / Real.log ↑x1 ^ (2 : ℕ) := by
  intro x1 hx1
  exact Conjectures.Cuts.Task87572f74318f15fb2947f653_aux.weight_nonneg_of_two_le x1 hx1
