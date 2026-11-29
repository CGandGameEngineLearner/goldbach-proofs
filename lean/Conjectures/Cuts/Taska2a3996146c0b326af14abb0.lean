import Mathlib

namespace Conjectures.Cuts

theorem Taska2a3996146c0b326af14abb0 :
    ∀ x1 ≤ (0 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x1 hx hpos _
  exfalso
  have h10 : (0 : ℝ) < (10 : ℝ) ^ (12 : ℕ) := by norm_num
  linarith

end Conjectures.Cuts
