import Mathlib
import Conjectures.Cuts.Task4f7e572489ae3435512993e3

theorem Conjectures.Cuts.Taskd8a803ce447d41ed16f16067 :
    ∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (6000 : ℝ) → Real.log x1 ≤ (4500 : ℝ) → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1 := by
  intro x h2 hlo hhi _
  exact Conjectures.Cuts.Task4f7e572489ae3435512993e3 x h2 hlo hhi
