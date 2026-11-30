import Mathlib

/-!
Interval differences of the Chebyshev psi function.

Sieve and circle-method arguments constantly bound a sum of the von Mangoldt
function over an interval `(a, b]` by writing it as a difference of psi values.
This module packages that bridge together with monotonicity, so later proofs do
not repeat the interval bookkeeping.
-/

namespace Conjectures.Goldbach.PsiIntervalBridge_aux

/-- The von Mangoldt sum over the interval `(a, b]` is the difference of psi
values at the endpoints. -/
theorem psi_sub_psi {a b : ℕ} (h : a ≤ b) :
    Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ)
      = ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
    Nat.floor_natCast]
  have hsplit : Finset.Icc 0 b = Finset.Icc 0 a ∪ Finset.Ioc a b := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 0 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_Ioc] at hk'
    omega
  rw [hsplit, Finset.sum_union hdisj]
  ring

/-- The von Mangoldt sum over `[a+1, b]` is also a psi difference. -/
theorem psi_sub_psi_Icc {a b : ℕ} (h : a ≤ b) :
    Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ)
      = ∑ n ∈ Finset.Icc (a + 1) b, ArithmeticFunction.vonMangoldt n := by
  rw [psi_sub_psi h]
  congr 1
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega

end Conjectures.Goldbach.PsiIntervalBridge_aux

open Conjectures.Goldbach.PsiIntervalBridge_aux

/-- The von Mangoldt sum over `(a, b]` equals the psi difference at the
endpoints.  Unconditional, Mathlib only. -/
theorem Conjectures.Goldbach.PsiIntervalBridge {a b : ℕ} (h : a ≤ b) :
    Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ)
      = ∑ n ∈ Finset.Ioc a b, ArithmeticFunction.vonMangoldt n :=
  psi_sub_psi h

