import Mathlib

namespace Conjectures.Cuts

/-- Logarithm of a real square: for a positive real `S`, `log (S ^ 2) = 2 * log S`. -/
theorem Taskfd1457fe30945227a1ae9e14 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → Real.log (x1 ^ (2 : ℕ)) = (2 : ℝ) * Real.log x1 := by
  intro x1 _
  rw [Real.log_pow]
  norm_num

end Conjectures.Cuts
