import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.StepConditionEvalIdentityLipschitz
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GrpOverStep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

private theorem stepIocEq_3 {A : ArithmeticGaussianGeometry} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).integralIdentity n = 0) : (A.pl q).b (L2Filtration.ofLatticeElement T) n = A.grpOverPrimes q T n := by
  have e : (fun a => A.grpOverPrimes q ((L2Filtration.ofLatticeElement T).step a) n) =
      (Set.Ioc 0 1).indicator fun _ => A.grpOverPrimes q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2Filtration.stepEqTop T h₀, subEqZero_4 q hn,
        Set.indicator_of_notMem fun (hmem : a ∈ Set.Ioc (0 : ℝ) 1) => (not_lt_of_ge h₀ hmem.1).elim]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2Filtration.stepEqS T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2Filtration.stepEqBot_3 T h₁, subEqZero_5 q n,
        Set.indicator_of_notMem fun (hmem : a ∈ Set.Ioc (0 : ℝ) 1) => (not_le_of_gt h₁ hmem.2).elim]
  have fin : (Set.range (L2Filtration.ofLatticeElement T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [L2Filtration.stepEqTop T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [L2Filtration.stepEqS T h₀ h₁]
    · simp [L2Filtration.stepEqBot_3 T h₁]
  rw [stepIdentity_5 q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp

private theorem valueEqZero_1066 {A : ArithmeticGaussianGeometry} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).natAbsEqMul 0 0 (0 : A.M.F) n
  rwa [L2Filtration.natAbsEqX, RadialMetricAction.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem hnPolynomialLog : PrimesIntegralIdentityCondition_5 := by
  intro A d q n n' hn hn'
  have differentiableOnEqExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData.distCardUnit (T := (A.pl q).T) (A.isPure_and_localRank_eq_rank q T).1 n n'
    simp only [degLog, grpOverPrimes]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg differentiableOnEqExp]
    exact mul_le_mul_of_nonneg_left h differentiableOnEqExp
  · have h := ((A.pl q).integralIdentityIdentity y 0).2.2.2.2 n n' hn hn'
    rw [valueEqZero_1066, valueEqZero_1066, sub_zero, sub_zero, L2Filtration.valueEqZero_42] at h
    simp only [logInProof_34]
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg differentiableOnEqExp, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h differentiableOnEqExp
  · have h := ((A.pl q).integralIdentityIdentity (L2Filtration.ofLatticeElement S) (L2Filtration.ofLatticeElement T)).2.2.2.2 n L2Point.o hn (A.pl q).integralIdentityEqZero
    rw [(A.pl q).valueEqZero_16, (A.pl q).valueEqZero_16, sub_zero, sub_zero, stepIocEq_3 q S hn,
      stepIocEq_3 q T hn] at h
    have hc : dist (L2Filtration.ofLatticeElement S).shiftByNegFirstMoment (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ √(RealValuedLattice.rankDistance S T) := by
      refine (L2Filtration.distBound_2 (A.pl q).totalRank_eq_one _ _).trans_eq ?_
      rw [← L2Filtration.distIdentity_19, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.valueNonneg_4 hy
    have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl q).distBound_13 y n)) differentiableOnEqExp
    simp only [logInProof_34]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).matrixEqDist y w).1 differentiableOnEqExp
    simp only [logInProof_34]
    linarith

theorem logLogNatCastNonneg_3 : PrimesIntegralIdentityCondition_9 := by
  intro A d q n hn
  have differentiableOnEqExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR xEqZero subringInProof_8 hy hz => ?_⟩
  · have hD := d.natAbsEqMul_2 c 0 (L2Filtration.ofLatticeElement T)
    have hb := (A.pl q).natAbsEqMul c 0 (L2Filtration.ofLatticeElement T) n
    rw [L2Filtration.natAbsEqX] at hD hb
    simp only [logInProof_34, degLog, hD, hb, d.degIdentity, stepIocEq_3 q T hn]
    ring
  · have hy' : StepLogCondition y 1 R := supportMonomialIff.2 hy
    have hz' : StepLogCondition z 1 R := supportMonomialIff.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) xEqZero subringInProof_8 hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.scalarColumnImageBound_3 one_pos xEqZero subringInProof_8 hy' hz' q n hn) differentiableOnEqExp
    have part := (d.summableGtLog_2 one_pos xEqZero subringInProof_8 hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (scalarColumnImageNonneg ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [ArakelovDegree.primesLog] at box
    simp only [mul_add, mul_sub] at col
    simp only [logInProof_34]
    linarith

end ExplicitBounds.PrimesStepTheory
