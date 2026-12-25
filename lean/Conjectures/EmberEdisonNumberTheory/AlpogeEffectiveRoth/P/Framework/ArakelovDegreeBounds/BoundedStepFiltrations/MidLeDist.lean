module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction IsCompleteCAT0
variable {L : Type*} [CompleteRankLattice L] (hm : totalRank L = 1)
include hm

theorem valueEqZero_13 (x : L2Filtration L) : x.shiftByNegFirstMoment.firstMoment = 0 := by rw [shiftByNegFirstMoment, natAbsEqAdd, hm]; ring

theorem natAbsIdentity_6 (x : L2Filtration L) (c : ℝ) : (x.shift c).shiftByNegFirstMoment = x.shiftByNegFirstMoment := by
  rw [shiftByNegFirstMoment, shiftByNegFirstMoment, natAbsIdentity, natAbsEqAdd, hm]; congr 1; ring

theorem midEq (x : L2Filtration L) : x.shiftByNegFirstMoment.shiftByNegFirstMoment = x.shiftByNegFirstMoment := natAbsIdentity_6 hm x _

theorem constEqZero_10 (c : ℝ) : (const c : L2Filtration L).shiftByNegFirstMoment = 0 := by
  rw [← natAbsEqConst, natAbsIdentity_6 hm, shiftByNegFirstMoment, valueEqZero_6, neg_zero, natAbsEqX]

theorem matrixIdentity_23 (x y : L2Filtration L) : conePairing x.shiftByNegFirstMoment y.shiftByNegFirstMoment = conePairing x y - x.firstMoment * y.firstMoment := by
  rw [show y.shiftByNegFirstMoment = y.shift (-y.firstMoment) from rfl, matrixIdentity_26, valueEqZero_13 hm, shiftByNegFirstMoment, matrixIdentity_33]; ring

theorem powIdentity_3 (x : L2Filtration L) : radius x.shiftByNegFirstMoment ^ 2 = radius x ^ 2 - x.firstMoment ^ 2 := by
  rw [← matrixEqPow, ← matrixEqPow, matrixIdentity_23 hm, sq]

theorem distIdentity_12 (x y : L2Filtration L) : dist x y ^ 2 = dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ^ 2 + (x.firstMoment - y.firstMoment) ^ 2 := by
  rw [integrableOnEqIoi, integrableOnEqIoi, powIdentity_3 hm, powIdentity_3 hm, matrixIdentity_23 hm]; ring

theorem distBound_2 (x y : L2Filtration L) : dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [distIdentity_12 hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem distBound_72 (x : L2Filtration L) (c : ℝ) : radius x.shiftByNegFirstMoment ≤ dist x (const c) := by
  have := distBound_2 hm x (const c)
  rwa [constEqZero_10 hm] at this

theorem rBound_2 (x : L2Filtration L) : radius x.shiftByNegFirstMoment ≤ radius x := distBound_72 hm x 0

theorem distEqPow_3 (x : L2Filtration L) (c : ℝ) : dist x (const c) ^ 2 = radius x.shiftByNegFirstMoment ^ 2 + (x.firstMoment - c) ^ 2 := by
  rw [distIdentity_12 hm, constEqZero_10 hm, cardEqC, hm, mul_one, radius]

theorem midLeDist (x y : L2Filtration L) :
    radius (mid x y).shiftByNegFirstMoment ^ 2 ≤ (radius x.shiftByNegFirstMoment ^ 2 + radius y.shiftByNegFirstMoment ^ 2) / 2 - dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ^ 2 / 4 := by
  have cn := dist_sq_geodesicPoint_le x y (const ((x.firstMoment + y.firstMoment) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, distEqPow_3 hm, distEqPow_3 hm, distEqPow_3 hm,
    distIdentity_12 hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((geodesicPoint x y (1 / 2)).firstMoment - (x.firstMoment + y.firstMoment) / 2)]

end L2Filtration
end ArithmeticProofFramework
