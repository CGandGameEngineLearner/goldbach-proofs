import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
# Logarithm of a product bound

For positive reals `x1`, `x2` and any real `x3`, the bound `x1 ≤ x2 * Real.exp x3` gives
`Real.log x1 ≤ Real.log x2 + x3`: `Real.log` is monotone on the positives, and
`Real.log (x2 * Real.exp x3) = Real.log x2 + Real.log (Real.exp x3) = Real.log x2 + x3`.

The imported `Conjectures.JoshiAbc.HeightBridge` is listed by the desk as the closest model of
this cut; the argument does not need it.
-/

theorem Conjectures.Cuts.Task946e0b46e3d5436ada5b0bad :
    ∀ (x1 x2 x3 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x2 → x1 ≤ x2 * Real.exp x3 →
      Real.log x1 ≤ Real.log x2 + x3 := by
  intro x1 x2 x3 hx1 hx2 hle
  have hmono : Real.log x1 ≤ Real.log (x2 * Real.exp x3) := Real.log_le_log hx1 hle
  rw [Real.log_mul hx2.ne' (Real.exp_ne_zero x3), Real.log_exp] at hmono
  exact hmono
