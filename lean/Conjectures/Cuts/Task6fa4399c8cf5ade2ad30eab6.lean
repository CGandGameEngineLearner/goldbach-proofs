import Mathlib

/-!
Short-window twin-prime cut: for every `X ≥ 50` the von Mangoldt twin correlation over the
strict window `(X, 51 X / 50)` equals the difference of the two cumulative sums
`∑_{n ≤ N} Λ(n) Λ(n+2)` and `∑_{n ≤ X} Λ(n) Λ(n+2)`, where `N = (51 X - 1) / 50` is the
largest integer strictly below `51 X / 50`.

Route: the window condition `50 n < 51 X` is equivalent to `n ≤ (51 X - 1) / 50` (linear
arithmetic over `ℕ` with the truncated division), and the outer range `2 X + 1` is larger
than `N + 1` for `X ≥ 1`, so the filtered sum is the sum over `Ioc X N`; the difference of
the two cumulative sums is the same interval sum by `Finset.sum_range_sub_sum_range`.
-/

namespace Conjectures.Cuts.Task6fa4399c8cf5ade2ad30eab6_aux

/-- The strict window `(X, 51 X / 50)` inside `range (2 X + 1)` is the interval `(X, N]`
with `N = (51 X - 1) / 50`, itself described as a filter of `range (N + 1)`. -/
lemma window_filter_eq (x1 : ℕ) (hx1 : 1 ≤ x1) :
    (Finset.range (2 * x1 + 1)).filter (fun x3 => x1 < x3 ∧ 50 * x3 < 51 * x1)
      = (Finset.range ((51 * x1 - 1) / 50 + 1)).filter (fun x3 => x1 + 1 ≤ x3) := by
  ext x3
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

end Conjectures.Cuts.Task6fa4399c8cf5ade2ad30eab6_aux

theorem Conjectures.Cuts.Task6fa4399c8cf5ade2ad30eab6 :
    ∀ (x1 : ℕ), (50 : ℕ) ≤ x1 → ∑ x3 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) with x1 < x3 ∧ (50 : ℕ) * x3 < (51 : ℕ) * x1, ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x3 + (2 : ℕ)) = ∑ x3 ∈ Finset.range (((51 : ℕ) * x1 - (1 : ℕ)) / (50 : ℕ) + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x3 + (2 : ℕ)) - ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x3 + (2 : ℕ)) := by
  intro x1 hx1
  have h1 : 1 ≤ x1 := by omega
  have hset := Conjectures.Cuts.Task6fa4399c8cf5ade2ad30eab6_aux.window_filter_eq x1 h1
  have hsub := Finset.sum_range_sub_sum_range
    (f := fun x3 : ℕ => ArithmeticFunction.vonMangoldt x3 *
      ArithmeticFunction.vonMangoldt (x3 + (2 : ℕ)))
    (n := x1 + 1) (m := (51 * x1 - 1) / 50 + 1) (by omega)
  rw [hset]
  exact hsub.symm
