module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.HstTendstoCoeAtTop

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] {γ : ℝ≥0 → X} {c : ℝ}

variable [IsCompleteCAT0 X]

theorem distBoundDropGt (γ : ℝ≥0 → X) (s : ℝ≥0) : IsGeodesicallyConcave fun n => distInProof_2 γ n s := by
  intro x y t ht
  have cn := dist_sq_geodesicPoint_le x y (γ s) ht
  have drop : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  simp only [distInProof_2, ← mul_div_assoc, ← add_div, dist_comm _ (γ s)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

theorem DistLimUnderCondition.leOfTendstoOfTendstoConstMul_2 (h : DistLimUnderCondition γ c) : IsGeodesicallyConcave (limUnderAtTop γ) := fun x y t ht =>
  le_of_tendsto_of_tendsto' (((h.tendstoDist x).const_mul _).add ((h.tendstoDist y).const_mul _))
    (h.tendstoDist _) fun s => distBoundDropGt γ s x y t ht

end IsCompleteCAT0
end ArithmeticProofFramework
