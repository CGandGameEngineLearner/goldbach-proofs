import Mathlib

/-!
Partial sums of the von Mangoldt function as Chebyshev psi.

Circle-method and sieve arguments repeatedly replace a finite von Mangoldt sum
by a value of the Chebyshev psi function.  Mathlib provides
`Chebyshev.psi_eq_sum_Icc` for the real endpoint form; this module packages the
natural-number endpoint forms and the shifted partial sum that appears inside
additive convolution arguments, so later proofs do not repeat the floor
bookkeeping.
-/

namespace Conjectures.Goldbach.VonMangoldtSumBridge_aux

/-- The von Mangoldt function vanishes at zero. -/
theorem vonMangoldt_zero : ArithmeticFunction.vonMangoldt 0 = 0 := by
  simp [ArithmeticFunction.vonMangoldt_apply]

/-- The von Mangoldt sum over `[0, N]` is the Chebyshev psi function at `N`. -/
theorem vonMangoldt_sum_Icc_eq_psi (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, ArithmeticFunction.vonMangoldt n = Chebyshev.psi (N : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]

/-- The shifted partial sum `sum over a < n of Lambda a` is `psi` at `n - 1`.
This is the form used when a von Mangoldt factor is combined with an additive
shift, as in triangle sums. -/
theorem vonMangoldt_triangle_sum (n : ℕ) (hn : 2 ≤ n) :
    ∑ a ∈ Finset.Icc 1 (n - 1), ArithmeticFunction.vonMangoldt a
      = Chebyshev.psi ((n - 1 : ℕ) : ℝ) := by
  have h := vonMangoldt_sum_Icc_eq_psi (n - 1)
  have hsplit : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), vonMangoldt_zero, zero_add] at h
  exact h

end Conjectures.Goldbach.VonMangoldtSumBridge_aux

open Conjectures.Goldbach.VonMangoldtSumBridge_aux

/-- Von Mangoldt partial sums agree with the Chebyshev psi function at every
natural endpoint. -/
theorem Conjectures.Goldbach.VonMangoldtSumBridge (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, ArithmeticFunction.vonMangoldt n
      = Chebyshev.psi (N : ℝ) :=
  vonMangoldt_sum_Icc_eq_psi N

/-- The shifted partial sum of the von Mangoldt function is psi at the shifted
endpoint: for `n >= 2` the sum over `1 <= a < n` equals `psi (n - 1)`. -/
theorem Conjectures.Goldbach.VonMangoldtTriangleSum (n : ℕ) (hn : 2 ≤ n) :
    ∑ a ∈ Finset.Icc 1 (n - 1), ArithmeticFunction.vonMangoldt a
      = Chebyshev.psi ((n - 1 : ℕ) : ℝ) :=
  vonMangoldt_triangle_sum n hn
