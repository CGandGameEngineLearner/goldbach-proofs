/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Coefficients of a product of power series

## Main statements

- `PowerSeries.coeff_mul_eq_sum_range`: the coefficient of `X ^ n` in `φ * ψ` is
  `∑_{i = 0}^{n} cᵢ(φ) c_{n - i}(ψ)`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

namespace PowerSeries

variable {R : Type*} [CommSemiring R]

/-- The coefficient of `X ^ n` in a product of formal power series `φ * ψ` is
`∑_{i = 0}^{n} cᵢ(φ) c_{n - i}(ψ)`. -/
theorem coeff_mul_eq_sum_range (n : ℕ) (φ ψ : R⟦X⟧) :
    coeff n (φ * ψ) = ∑ i ∈ Finset.range (n + 1), coeff i φ * coeff (n - i) ψ := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end PowerSeries
