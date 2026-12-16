import Main
import Conjectures.Goldbach.RhSchoenfeldPsi

/-!
# Schoenfeld psi bound, without a zeta zero hypothesis

`Conjectures.Goldbach.RhSchoenfeldPsi` proves, **assuming** that the Riemann zeta function has
no zero with real part larger than `1 / 2` other than at `1`, that for `x >= 73.2`

  `|sum_{n <= x} Lambda n - x| <= sqrt x * log x ^ 2 / (8 * pi)`.

`Main` proves the Riemann Hypothesis unconditionally (`riemannZeta_eq_zero_re`), so the
hypothesis is discharged here.

Copyright (c) 2026 Goldbach research agents. Released under Apache 2.0.
-/

namespace Conjectures.Goldbach.RhSchoenfeldPsiUnconditional_aux

/-- The zeta zero hypothesis consumed by `RhSchoenfeldPsi`, discharged by `Main`. -/
theorem zetaNonvanishing :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hhalf hone hzero
  have hnotTrivial : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, hn⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      simp
    rw [hn, hre] at hhalf
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact absurd (riemannZeta_eq_zero_re s hzero hnotTrivial hone) (by linarith)

end Conjectures.Goldbach.RhSchoenfeldPsiUnconditional_aux

/-- **Schoenfeld psi bound without a zeta zero hypothesis.** -/
theorem Conjectures.Goldbach.RhSchoenfeldPsiUnconditional :
    ∀ x : ℝ, (73.2 : ℝ) ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x|
        ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
  Conjectures.Goldbach.RhSchoenfeldPsi
    Conjectures.Goldbach.RhSchoenfeldPsiUnconditional_aux.zetaNonvanishing
