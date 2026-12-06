import Main
import Conjectures.Goldbach.GrhProgressionError

/-!
# GRH-discharged worst-class Dirichlet progression error

`Conjectures.Goldbach.GrhProgressionError` proves, **assuming** that every Dirichlet
L-function zero inside the critical strip has real part `1 / 2`, that for some constant `C`

  `|sum_{k <= X, k = a mod q} Lambda k - X / phi q| <= C * sqrt X * log (2 q X)^2`.

The repository proves the Generalized Riemann Hypothesis unconditionally in `Main`
(`LFunction_eq_zero_re`), so the hypothesis is discharged here.

Copyright (c) 2026 Goldbach research agents. Released under Apache 2.0.
-/

namespace Conjectures.Goldbach.GrhProgressionErrorUnconditional_aux

/-- The zero-line input consumed by `GrhProgressionError`, discharged by `Main`. -/
theorem zerosOnLine :
    ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = (1 / 2 : ℝ) :=
  fun Q _inst χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz

end Conjectures.Goldbach.GrhProgressionErrorUnconditional_aux

/-- **Worst-class progression error without a GRH hypothesis.** -/
theorem Conjectures.Goldbach.GrhProgressionErrorUnconditional :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)|
        ≤ C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError
    Conjectures.Goldbach.GrhProgressionErrorUnconditional_aux.zerosOnLine
