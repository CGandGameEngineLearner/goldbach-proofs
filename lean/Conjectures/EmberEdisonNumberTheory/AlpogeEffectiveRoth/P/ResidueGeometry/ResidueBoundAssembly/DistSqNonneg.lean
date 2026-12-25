import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion

open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework RadialMetricAction

namespace PrimeNeZeroCondition_55

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem distIdentity_120 (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * radius x ^ 2 - radius y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_4, hc, conePairing]
  ring

theorem distLePow_52 (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ radius x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ radius x - radius y / 2 + e ^ 2 / c := by
  have h4 := distIdentity_120 x y
  have hr : radius y ≤ radius x + dist y x := by
    have := dist_triangle y x 0
    unfold radius
    linarith
  have hd0Impl : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have hq0Impl : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * radius x - radius y := by linarith
  have hdd : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hd0Impl hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (radius x - radius y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * radius x - radius y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA hq0Impl]
    nlinarith [sq_nonneg (radius x - radius y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end PrimeNeZeroCondition_55

theorem distInProof_4 : PrimeNeZeroCondition_55 := fun x y e c hd hc hx => by
  have := PrimeNeZeroCondition_55.distLePow_52 x y e c hd hc hx
  linarith

end Arithmetic.E.WidthExponentTheory
