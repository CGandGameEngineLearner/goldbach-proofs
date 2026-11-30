import Mathlib

/-!
Triangle sum rearrangement.

Additive prime arguments sum a product `f a * g b` over the triangle
`a + b <= N`, either organised by the first coordinate or level by level with
`m = a + b`.  This module gives the set of admissible pairs, the two
descriptions of the sum in terms of that set, and the resulting rearrangement.
Everything is pure finite combinatorics.
-/

namespace Conjectures.Goldbach.TriangleSumRearrange_aux

open Finset

/-- The set of admissible pairs `(a, b)` with `a, b >= 1` and `a + b <= N`. -/
def trianglePairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 + p.2 ≤ N)

/-- Triangle sum as a sum over the admissible pairs, organised by the first
coordinate. -/
theorem triangle_sum_eq_pairs (f g : ℕ → ℝ) (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), f a * g b
      = ∑ p ∈ trianglePairs N, f p.1 * g p.2 := by
  rw [trianglePairs, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  simp only [Finset.mem_Icc] at ha
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun b _ => rfl)
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

end Conjectures.Goldbach.TriangleSumRearrange_aux

open Conjectures.Goldbach.TriangleSumRearrange_aux

/-- The triangle sum of a product agrees with the sum over the admissible
pair set.  Unconditional and Mathlib only. -/
theorem Conjectures.Goldbach.TriangleSumRearrange (f g : ℕ → ℝ) (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), f a * g b
      = ∑ p ∈ trianglePairs N, f p.1 * g p.2 :=
  triangle_sum_eq_pairs f g N
