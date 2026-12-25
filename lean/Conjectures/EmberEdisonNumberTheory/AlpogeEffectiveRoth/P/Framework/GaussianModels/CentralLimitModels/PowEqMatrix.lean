module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction

theorem lawLinearCombinationEq {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) : bivariateGaussianTail p q r a b = bivariateGaussianTail p' q' r' a b := by
  have law : measureInProof_5 p q r = measureInProof_5 p' q' r' := by
    refine measureExtOfCharFunDualEq (measureInProof_9 _ _ _) (measureInProof_9 _ _ _) fun s _ t _ => ?_
    rw [expIdentity_24, expIdentity_24]
    congr 2
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [← realIdentity_2, law, realIdentity_2]

theorem integralEqPow_3 (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂measureInProof_5 p q r = p ^ 2 := by
  have h := integralEqPow p 0 0
  rw [integralEqGaussianReal _ _ _ (by fun_prop)] at h ⊢
  simpa using h

theorem integralEqPow_2 (p q r : ℝ) : ∫ z, z.2 ^ 2 ∂measureInProof_5 p q r = q ^ 2 + r ^ 2 := by
  have h := integralEqPow 0 q r
  rw [integralEqGaussianReal _ _ _ (by fun_prop)] at h ⊢
  simpa only [zero_mul, zero_sub, neg_sq] using h

theorem L2Filtration.powEqMatrix_3 {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariateGaussianTail p q r a b) :
    radius x ^ 2 = p ^ 2 ∧ conePairing x y = p * q ∧ radius y ^ 2 = q ^ 2 + r ^ 2 := by
  have law : L2Filtration.jointRankMeasure x y = measureInProof_5 p q r :=
    L2Filtration.measureIdentity _ _ fun a b => (realIdentity_2 p q r a b).trans (h a b).symm
  have fst : radius x ^ 2 = p ^ 2 := by
    rw [L2Filtration.powEqIntegral, ← L2Filtration.map_fst_jointRankMeasure x y, integral_map (by fun_prop) (by fun_prop), law,
      integralEqPow_3]
  have snd : radius y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [L2Filtration.powEqIntegral, ← L2Filtration.map_snd_jointRankMeasure x y, integral_map (by fun_prop) (by fun_prop), law,
      integralEqPow_2]
  refine ⟨fst, ?_, snd⟩
  rw [conePairing, fst, snd, L2Filtration.dist_sq_eq_integral_sq_sub, law, integralEqPow]
  ring

end ArithmeticProofFramework
