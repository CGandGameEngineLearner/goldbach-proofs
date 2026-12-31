import Conjectures.TriangleLogSaving.Gv03.Defs

open Finset
namespace CellP

theorem altErr (c K : ℕ) :
    |(∑ r ∈ range K, (-1:ℝ)^r * c.choose r) - (if c=0 then 1 else 0)| ≤ c.choose K := by
  cases K with
  | zero => cases c <;> simp
  | succ k =>
    cases c with
    | zero => simp [sum_range_succ']
    | succ n =>
      have h : (∑ r ∈ range (k+1), (-1:ℝ)^r * (n+1).choose r) =
          (-1:ℝ)^k * n.choose k := by
        exact_mod_cast Int.alternating_sum_range_choose_eq_choose (n := n) (m := k)
      rw [h, ite_eq_right (Nat.succ_ne_zero _), sub_zero, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, Nat.choose_succ_succ,
        Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)

end CellP
