import Mathlib

/-!
Sign of `x1` on the interval `[5 * 10 ^ 8, 10 ^ 9]`.

The lower endpoint `5 * 10 ^ 8` is nonnegative (the real power `10 ^ (8 : ℕ)` is a
product of eights copies of `10 > 0`, and `5 ≥ 0`), so the lower hypothesis
`5 * 10 ^ 8 ≤ x1` already forces `0 ≤ x1`.  The upper hypothesis `x1 ≤ 10 ^ 9` is
not needed for this cut; it is kept because the statement quantifies over the closed
interval.
-/

namespace Conjectures.Cuts.Taskb856bd44528e9b2e6def8434_aux

theorem lower_endpoint_nonneg : (0 : ℝ) ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) := by
  positivity

end Conjectures.Cuts.Taskb856bd44528e9b2e6def8434_aux

theorem Conjectures.Cuts.Taskb856bd44528e9b2e6def8434 :
    ∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → (0 : ℝ) ≤ x1 := by
  intro x1 hlo _hhi
  exact le_trans Conjectures.Cuts.Taskb856bd44528e9b2e6def8434_aux.lower_endpoint_nonneg hlo
