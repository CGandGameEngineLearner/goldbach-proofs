module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

namespace RadialMetricAction
variable {X Y : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y]
open IsCompleteCAT0

theorem matrixIdentity_620 (z x y : X) : conePairing z (mid x y) = conePairing z (x ⊞₂ y) / 2 := by
  rw [midIdentity, matrixIdentity_2]; push_cast; ring

theorem midEqDist (x y : X) : radius (mid x y) ^ 2 = (radius x ^ 2 + radius y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [midIdentity, valuationIdentity_3, mul_pow, powEqMatrix, integrableOnEqIoi]; push_cast; ring

theorem distIdentity_54 {z x y : X} (e : conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y) : dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have mulMemOfReal : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have cn : dist z (geodesicPoint x y (1 / 2)) ^ 2 =
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    rw [← mid, integrableOnEqIoi z, matrixIdentity_620, midEqDist, e, integrableOnEqIoi z x, integrableOnEqIoi z y]; ring
  have flat := distIdentity_60 (by norm_num) cn mulMemOfReal mulMemOfReal
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [boxMidIdentityEq x, boxMidIdentityEq y, box, box, distIdentity, mul_pow, mid, mid, flat]
  push_cast; ring

end RadialMetricAction

end ArithmeticProofFramework
