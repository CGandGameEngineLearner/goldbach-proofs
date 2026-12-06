import Mathlib

/-!
# Chen weight total variation (red team A)

`L-goldbach-red-a-chen-weight-total-variation` (task, 126 pts).

If a weight `W` is bounded above by the indicator of a subset `C ⊆ S`, then its total
variation over `S` is controlled by `2 |C| - Σ W`, because

`|W p| = 2 * max (W p) 0 - W p`

and `max (W p) 0 ≤ 1` on `C`, `≤ 0` off `C`.
-/

namespace Conjectures.Goldbach

theorem red_a_chen_weight_total_variation :
    ∀ S C : Finset ℕ, C ⊆ S → ∀ W : ℕ → ℝ,
      (∀ p ∈ S, W p ≤ if p ∈ C then (1 : ℝ) else 0) →
      ∑ p ∈ S, |W p| ≤ 2 * (C.card : ℝ) - ∑ p ∈ S, W p := by
  classical
  intro S C hCS W hW
  have hpt : ∀ p ∈ S, |W p| = 2 * max (W p) 0 - W p := by
    intro p _
    rcases le_total 0 (W p) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have hsum : ∑ p ∈ S, |W p| = 2 * ∑ p ∈ S, max (W p) 0 - ∑ p ∈ S, W p := by
    calc ∑ p ∈ S, |W p| = ∑ p ∈ S, (2 * max (W p) 0 - W p) := Finset.sum_congr rfl hpt
      _ = 2 * ∑ p ∈ S, max (W p) 0 - ∑ p ∈ S, W p := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hbound : ∑ p ∈ S, max (W p) 0 ≤ (C.card : ℝ) := by
    have hstep : ∑ p ∈ S, max (W p) 0 ≤ ∑ p ∈ S, (if p ∈ C then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum ?_
      intro p hp
      by_cases hpc : p ∈ C
      · have h1 : W p ≤ 1 := by simpa [hpc] using hW p hp
        rw [ite_eq_left hpc]
        exact max_le h1 zero_le_one
      · have h0 : W p ≤ 0 := by simpa [hpc] using hW p hp
        rw [ite_eq_right hpc]
        exact max_le h0 le_rfl
    have hcard : ∑ p ∈ S, (if p ∈ C then (1 : ℝ) else 0) = (C.card : ℝ) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hCS, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    linarith
  rw [hsum]
  linarith

end Conjectures.Goldbach
