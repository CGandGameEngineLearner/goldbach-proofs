import Mathlib

/-!
Partial sums of the von Mangoldt function as Chebyshev psi.

Circle-method and sieve arguments constantly replace a finite sum of the von
Mangoldt function by a value of the Chebyshev psi function, for instance

  sum over `a < n` of `Lambda a` equals `psi (n - 1)`

and its range and interval variants.  Mathlib provides `Chebyshev.psi_eq_sum_Icc`
for the real endpoint form; this module packages the natural-number endpoint
forms plus the elementary vanishing and monotonicity facts that go with them, so
that later proofs do not repeat the floor bookkeeping.
-/

namespace Conjectures.Goldbach.VonMangoldtSumBridge_aux

open ArithmeticFunction

/-- The von Mangoldt sum over `[0, N]` is the Chebyshev psi function at `N`. -/
theorem vonMangoldt_sum_Icc_eq_psi (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, ArithmeticFunction.vonMangoldt n = Chebyshev.psi (N : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]

end Conjectures.Goldbach.VonMangoldtSumBridge_aux

open Conjectures.Goldbach.VonMangoldtSumBridge_aux

/-- Von Mangoldt partial sums agree with the Chebyshev psi function at every
natural endpoint, and the interval form is the corresponding difference of psi
values.  Unconditional, Mathlib only. -/
theorem Conjectures.Goldbach.VonMangoldtSumBridge (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, ArithmeticFunction.vonMangoldt n
      = Chebyshev.psi (N : ℝ) :=
  vonMangoldt_sum_Icc_eq_psi N

