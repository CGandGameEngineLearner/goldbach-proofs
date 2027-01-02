import Mathlib

open scoped BigOperators

/-!
# Cell covariance identity

This module isolates the purely algebraic step behind the cell decomposition of
L-goldbach-dyadic-central-prime-mass and
L-goldbach-dyadic-cell-reflected-cancellation.

The frozen statement of the reflected cancellation task is written as a double
difference of two prime weights over each cell. This module proves that the
double difference is exactly the cell covariance, namely the weighted prime pair
mass of the cell minus the product of its two marginals divided by the cell
length. It also proves that summing the cells of a partition of a window of
length `B * H` recovers the plain sum over that window.

Nothing here uses any analytic input. Both results are elementary Finset
identities, so they can be imported by any proof of the reflected cancellation
estimate without redoing the bookkeeping.
-/

namespace Conjectures.Goldbach.DyadicCentralPrimeMass

/-- The double difference of two weight functions over a cell of length `H`
equals the cell covariance: the weighted pair mass of the cell minus the product
of the two marginals divided by the cell length. -/
theorem cell_covariance_identity (H : ℕ) (hH : (H : ℝ) ≠ 0) (a b : ℕ → ℝ) :
    (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a s - a t) * (b s - b t)) / (2 * (H : ℝ))
      = (∑ s ∈ Finset.range H, a s * b s)
        - (∑ s ∈ Finset.range H, a s) * (∑ s ∈ Finset.range H, b s) / (H : ℝ) := by
  have hdiag :
      (∑ s ∈ Finset.range H, ∑ _t ∈ Finset.range H, a s * b s)
        = (H : ℝ) * ∑ s ∈ Finset.range H, a s * b s := by
    simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have hcross₁ :
      (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, a s * b t)
        = (∑ s ∈ Finset.range H, a s) * (∑ t ∈ Finset.range H, b t) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hcross₂ :
      (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, a t * b s)
        = (∑ s ∈ Finset.range H, b s) * (∑ t ∈ Finset.range H, a t) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hdiag₂ :
      (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, a t * b t)
        = (H : ℝ) * ∑ t ∈ Finset.range H, a t * b t := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum :
      (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a s - a t) * (b s - b t))
        = 2 * (H : ℝ) * (∑ s ∈ Finset.range H, a s * b s)
          - 2 * (∑ s ∈ Finset.range H, a s) * (∑ s ∈ Finset.range H, b s) := by
    calc (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a s - a t) * (b s - b t))
        = ∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
            (a s * b s - a s * b t - a t * b s + a t * b t) := by
          refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
          ring
      _ = (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, a s * b s)
          - (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, a s * b t)
          - (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, a t * b s)
          + (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, a t * b t) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (H : ℝ) * (∑ s ∈ Finset.range H, a s * b s)
          - (∑ s ∈ Finset.range H, a s) * (∑ t ∈ Finset.range H, b t)
          - (∑ s ∈ Finset.range H, b s) * (∑ t ∈ Finset.range H, a t)
          + (H : ℝ) * (∑ t ∈ Finset.range H, a t * b t) := by
          rw [hdiag, hcross₁, hcross₂, hdiag₂]
      _ = 2 * (H : ℝ) * (∑ s ∈ Finset.range H, a s * b s)
          - 2 * (∑ s ∈ Finset.range H, a s) * (∑ s ∈ Finset.range H, b s) := by
          ring
  rw [hsum]
  have h2H : (2 : ℝ) * (H : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hH
  field_simp [hH, h2H]

/-- Summing a function over the cells of a partition of a window of length
`B * H` recovers the plain sum over that window. -/
theorem sum_cells_eq_sum_range_mul (B H : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range B, ∑ s ∈ Finset.range H, f (j * H + s))
      = ∑ x ∈ Finset.range (B * H), f x := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, ← Finset.sum_range_add]

end Conjectures.Goldbach.DyadicCentralPrimeMass
