import Mathlib

/-!
# Centered triangle reduction

For the centered von Mangoldt weight z n = Λ n - 1, the triangular double sum
over positive a + b ≤ N collapses to a single sum against the Chebyshev error
ψ x - x.  The two lemmas triangle_eq_psi_sum and triangle_bound turn any
uniform bound for |ψ x - x| at the shifted integer points into an explicit
bound for the triangle sum.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace CenteredTriangleReduction_aux

open Finset

theorem card_Icc_one (m : ℕ) : ((Icc 1 m).card : ℝ) = (m : ℝ) := by
  rw [Nat.card_Icc]
  push_cast
  ring

theorem psi_coe_nat_sum (m : ℕ) :
    ∑ b ∈ Icc 1 m, ArithmeticFunction.vonMangoldt b = Chebyshev.psi (m : ℝ) := by
  have hpsi : Chebyshev.psi (m : ℝ) = ∑ b ∈ Icc 0 m, ArithmeticFunction.vonMangoldt b := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hIcc : Icc (0 : ℕ) m = insert 0 (Icc 1 m) := by
    ext b
    simp only [mem_Icc, Finset.mem_insert]
    omega
  rw [hpsi, hIcc, sum_insert (by simp)]
  simp

theorem centered_sum_psi (m : ℕ) :
    ∑ b ∈ Icc 1 m, (ArithmeticFunction.vonMangoldt b - (1 : ℝ)) =
      Chebyshev.psi (m : ℝ) - (m : ℝ) := by
  rw [sum_sub_distrib, psi_coe_nat_sum, sum_const, nsmul_eq_mul, card_Icc_one, mul_one]

/-- Reduction of the centered triangle sum to a single weighted sum against ψ - id. -/
theorem triangle_eq_psi_sum (N : ℕ) :
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N - a),
      (ArithmeticFunction.vonMangoldt a - (1 : ℝ)) *
        (ArithmeticFunction.vonMangoldt b - (1 : ℝ)) =
      ∑ a ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt a - (1 : ℝ)) *
        (Chebyshev.psi ((N - a : ℕ) : ℝ) - (N - a : ℝ)) := by
  refine sum_congr rfl fun a ha => ?_
  rw [← mul_sum, centered_sum_psi, Nat.cast_sub (Finset.mem_Icc.mp ha).2]

theorem centered_abs_sum_le (N : ℕ) :
    ∑ a ∈ Icc 1 N, |ArithmeticFunction.vonMangoldt a - (1 : ℝ)| ≤
      Chebyshev.psi (N : ℝ) + (N : ℝ) := by
  have hn (a : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt a := by simp
  have h1 : ∀ a ∈ Icc 1 N,
      |ArithmeticFunction.vonMangoldt a - (1 : ℝ)| ≤
        ArithmeticFunction.vonMangoldt a + 1 := by
    intro a _
    have h2 : |ArithmeticFunction.vonMangoldt a - (1 : ℝ)| ≤
        |ArithmeticFunction.vonMangoldt a| + 1 := by
      simpa using abs_sub_le (ArithmeticFunction.vonMangoldt a) (0 : ℝ) (1 : ℝ)
    rw [abs_of_nonneg (hn a)] at h2
    exact h2
  calc ∑ a ∈ Icc 1 N, |ArithmeticFunction.vonMangoldt a - (1 : ℝ)|
      ≤ ∑ a ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt a + 1) := sum_le_sum h1
    _ = Chebyshev.psi (N : ℝ) + (N : ℝ) := by
      rw [sum_add_distrib, psi_coe_nat_sum, sum_const, nsmul_eq_mul, card_Icc_one, mul_one]

/-- Parameterized absolute bound for the centered triangle sum. -/
theorem triangle_bound {N : ℕ} {G : ℝ} (hG : 0 ≤ G)
    (hE : ∀ a ∈ Icc 1 N,
      |Chebyshev.psi ((N - a : ℕ) : ℝ) - (N - a : ℝ)| ≤ G) :
    |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N - a),
        (ArithmeticFunction.vonMangoldt a - (1 : ℝ)) *
          (ArithmeticFunction.vonMangoldt b - (1 : ℝ))| ≤
      (Chebyshev.psi (N : ℝ) + (N : ℝ)) * G := by
  rw [triangle_eq_psi_sum N]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a ∈ Icc 1 N,
        |(ArithmeticFunction.vonMangoldt a - (1 : ℝ)) *
          (Chebyshev.psi ((N - a : ℕ) : ℝ) - (N - a : ℝ))|
      ≤ ∑ a ∈ Icc 1 N, |ArithmeticFunction.vonMangoldt a - (1 : ℝ)| *
          |Chebyshev.psi ((N - a : ℕ) : ℝ) - (N - a : ℝ)| :=
          sum_le_sum fun a _ => (abs_mul _ _).le
    _ ≤ ∑ a ∈ Icc 1 N, |ArithmeticFunction.vonMangoldt a - (1 : ℝ)| * G :=
          sum_le_sum fun a ha =>
            mul_le_mul_of_nonneg_left (hE a ha) (abs_nonneg _)
    _ = (∑ a ∈ Icc 1 N, |ArithmeticFunction.vonMangoldt a - (1 : ℝ)|) * G :=
          (sum_mul _ _ _).symm
    _ ≤ (Chebyshev.psi (N : ℝ) + (N : ℝ)) * G :=
          mul_le_mul_of_nonneg_right (centered_abs_sum_le N) hG

end CenteredTriangleReduction_aux

end Conjectures.Goldbach

/-- Parameterized bound for the centered triangle sum of (Λ - 1) * (Λ - 1)
over positive a + b ≤ N: any uniform error bound G for |ψ x - x| at the
shifted points yields |S(N)| ≤ (ψ(N) + N) * G. -/
theorem Conjectures.Goldbach.CenteredTriangleReduction {N : ℕ} {G : ℝ} (hG : 0 ≤ G)
    (hE : ∀ a ∈ Finset.Icc 1 N,
      |Chebyshev.psi ((N - a : ℕ) : ℝ) - (N - a : ℝ)| ≤ G) :
    |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
        (ArithmeticFunction.vonMangoldt a - (1 : ℝ)) *
          (ArithmeticFunction.vonMangoldt b - (1 : ℝ))| ≤
      (Chebyshev.psi (N : ℝ) + (N : ℝ)) * G :=
  Conjectures.Goldbach.CenteredTriangleReduction_aux.triangle_bound hG hE
