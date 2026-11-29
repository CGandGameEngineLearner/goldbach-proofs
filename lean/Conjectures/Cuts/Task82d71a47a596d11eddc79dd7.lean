import Mathlib

/-!
# L-goldbach-cut-82d71a47a596d11eddc79dd7

A cheap real exponential-versus-logarithm comparison: `exp 100 < x` implies
`100 < log x`.  The logarithm is strictly increasing on the positive reals and
`log (exp 100) = 100`, so this is immediate.  Self-contained: no community
module and no analytic input beyond Mathlib's `Real.log_exp` and the strict
monotonicity of `Real.log`.
-/

theorem Conjectures.Cuts.Task82d71a47a596d11eddc79dd7 :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (100 : ℝ) < Real.log x1 := by
  intro x1 hx
  have hpos : (0 : ℝ) < Real.exp (100 : ℝ) := Real.exp_pos _
  have hlog : Real.log (Real.exp (100 : ℝ)) = (100 : ℝ) := Real.log_exp (100 : ℝ)
  have hmono : Real.log (Real.exp (100 : ℝ)) < Real.log x1 := Real.log_lt_log hpos hx
  linarith
