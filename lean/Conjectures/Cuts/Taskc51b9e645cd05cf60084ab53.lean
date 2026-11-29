import Mathlib
import Conjectures.JoshiAbc.HeightBridge

namespace Conjectures.Cuts

/-- Premise 1/2 of a cut of L-joshi-abc-cut-0119bae110d7953e0a45dd5d:
for `0 < x1` and any natural `x3`, `log x3 ≤ (1 + x1) * log x3`, since `log x3 ≥ 0`
for every natural argument and `x1 * log x3 ≥ 0`. -/
theorem Taskc51b9e645cd05cf60084ab53 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ),
      Real.log ↑x3 ≤ ((1 : ℝ) + x1) * Real.log ↑x3 := by
  intro x1 hx1 x3
  have h : (0 : ℝ) ≤ Real.log (x3 : ℝ) := by
    rcases Nat.eq_zero_or_pos x3 with rfl | hpos
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have h2 : (0 : ℝ) ≤ x1 * Real.log (x3 : ℝ) := mul_nonneg hx1.le h
  linarith

end Conjectures.Cuts
