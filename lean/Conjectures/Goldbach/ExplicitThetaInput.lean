import Mathlib.NumberTheory.Chebyshev
import Conjectures.Goldbach.ExplicitPsiThirdOrder

/-!
# Explicit `θ` input for the third-order correction (BKLNW 2021)

`Conjectures.Goldbach.ExplicitPsiThirdOrder` reduces the size of
`ψ(x) - θ(x) - θ(x^{1/2})` to a uniform linear bound `θ(y) <= (1 + α) y` on the
range that matters, `[2, x^{1/3}]`.

This module names that input and records the published constant, so that the
remaining analytic obligation is a single explicit proposition instead of an
implicit assumption:

* `ThetaLinearFrom α Y` is the proposition `θ y <= (1 + α) y` for `y >= Y`.
* `bklAlpha` is the constant `1.93378e-8` of Broadbent–Kadiri–Lumley–Ng–Wilk,
  *Sharper bounds for the Chebyshev function θ(x)*, Math. Comp. 90 (2021),
  Corollary 2.1: `θ(x) <= (1 + 1.93378e-8) x` for **all** `x >= 0`. Their proof
  is a two-piece argument, with `θ(x) < x` for `x <= 10^19` from Büthe and
  `ε(19 log 10) = 1.93378e-8` above it.

The constant produced downstream is `(1 + α) / (1 - 2^{-1/3})`, about
`4.847 (1 + α)`. The paper's own `a₂` (their Corollary 5.1) is `1.04320` for
`x >= e^40`, because they optimise the summation; matching that figure needs
their Proposition 3, not just the `k = 0` entry used here.
-/

namespace Conjectures.Goldbach.ExplicitThetaInput_aux

/-- The BKLNW (2021) Corollary 2.1 constant `1.93378e-8`. -/
def bklAlpha : ℝ := 1.93378e-8

theorem bklAlpha_nonneg : 0 ≤ bklAlpha := by
  unfold bklAlpha
  norm_num

theorem bklAlpha_lt_one : bklAlpha < 1 := by
  unfold bklAlpha
  norm_num

/-- A uniform explicit linear bound `θ y <= (1 + α) y` from `Y` upwards. -/
def ThetaLinearFrom (α Y : ℝ) : Prop :=
  ∀ y : ℝ, Y ≤ y → Chebyshev.theta y ≤ (1 + α) * y

/-- Main assembly: a uniform linear bound for `θ` starting at most at `2` gives
the third-order correction with the constant of `ExplicitPsiThirdOrder`. -/
theorem thirdOrder_of_thetaLinear {α Y x : ℝ} (hα : 0 ≤ α) (hY : Y ≤ 2) (hx : 2 ≤ x)
    (h : ThetaLinearFrom α Y) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      (1 + α) * (1 / (1 - (2 : ℝ) ^ (-(1 / 3) : ℝ))) * x ^ ((1 : ℝ) / 3) := by
  refine Conjectures.Goldbach.ExplicitPsiThirdOrder hα hx ?_
  intro y hy _
  exact h y (le_trans hY hy)

end Conjectures.Goldbach.ExplicitThetaInput_aux

/-- With the published BKLNW Corollary 2.1 input, the third-order correction is
bounded by `(1 + 1.93378e-8) / (1 - 2^{-1/3}) · x^{1/3}`. The only remaining
assumption is the `θ` bound itself, which is stated here as a named hypothesis
so that a proof file can either cite it or replace it by the paper's table. -/
theorem Conjectures.Goldbach.ExplicitThetaInput {x : ℝ} (hx : 2 ≤ x)
    (h : Conjectures.Goldbach.ExplicitThetaInput_aux.ThetaLinearFrom
      Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha 0) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      (1 + Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha) *
        (1 / (1 - (2 : ℝ) ^ (-(1 / 3) : ℝ))) * x ^ ((1 : ℝ) / 3) :=
  Conjectures.Goldbach.ExplicitThetaInput_aux.thirdOrder_of_thetaLinear
    Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha_nonneg (by norm_num) hx h
