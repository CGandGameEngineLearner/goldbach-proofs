import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.DegLog4
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.DoubleFactorialLePow

section

noncomputable section
namespace ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds
open ArithmeticProofFramework

theorem gaussianRealIdentity_8 : gaussianRealInProof = 3 := by
  have h := ArithmeticProofFramework.gaussianRealEqDoubleFactorial 2
  norm_num [Nat.doubleFactorial] at h
  simpa [ArithmeticProofFramework.gaussianRealInProof] using h

theorem gaussianRealBound : (3 + 4 * √gaussianRealInProof) * Real.pi ≤ 2000 := by
  rw [gaussianRealIdentity_8]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four
                             Real.pi_pos.le (by norm_num)
  linarith

theorem degLog_2 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) : d.NumberFieldAlgebraMapCondition 2000 :=
  degLog_4 d gaussianRealBound (by norm_num)

end ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds
