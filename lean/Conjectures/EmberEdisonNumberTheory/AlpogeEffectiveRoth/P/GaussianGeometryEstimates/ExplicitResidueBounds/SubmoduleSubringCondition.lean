import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.TranslationMassTheory

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ExplicitBounds.SubalgebraDifferentiableOnCondition

private theorem rangeIdentity_191 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    eNNRealLeMetric n κ a = κ * ∑ l ∈ Finset.range n, (subMembership a l : ℝ) := by
  simp only [Ultralimits.eNNRealLeMetric, Ultralimits.subMembership, NNReal.coe_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : (Finset.range n).filter (· ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [apply_ite NNReal.toReal, NNReal.coe_zero, mul_ite, mul_zero, ← Finset.sum_filter,
    this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

def ExplicitBoundsCondition_29 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → SubMembershipCondition a a' →
    0 ≤ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ∧ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ≤ n * κ

theorem rangeIdentityMulSub : ExplicitBoundsCondition_29 := by
  intro n κ a a' hκ hi
  simp only [rangeIdentity_191]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg fun l _ ↦ sub_nonneg.2 (mod_cast (hi l).1)), ?_⟩
  calc κ * ∑ l ∈ Finset.range n, ((subMembership a l : ℝ) - subMembership a' l)
      ≤ κ * ∑ _l ∈ Finset.range n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          sub_le_iff_le_add'.2 (mod_cast (hi l).2.1)) hκ
    _ = n * κ := by simp [mul_comm]

def SubmoduleSubringCondition_7 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_63} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ}
        (S : RootAckPrimesLogSizesData d n) (s : ℤ × ℤ),
    A.IsFiniteStepGenerated y → F.NatAbsMinCondition s → A.IsFiniteStepGenerated (F.subringInProof_68 s) ∧ BinaryForms.IsIntegerStepWithin (F.subringInProof_68 s) (k * ρ) ∧
        (F.subringInProof_68 s).firstMoment = k * y.firstMoment ∧
      d.D (F.subringInProof_68 s) ≤ F.rootAckLog S + (k * ρ : ℝ) ^ 2 * ht s

theorem submoduleConditionSupportMonomial : SubmoduleSubringCondition_7 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have hoff := submoduleCondition_14 F s hs
  have hR : F.dataExtIff.sumR = k * ρ := by simp [BinaryForms.Data.sumR, F.arrIdentityIdentity]
  have hz : ∀ v, F.dataExtIff.z v = A.actFiltration (F.translation v) y := F.hTranslationIdentity
  refine ⟨ArithmeticGaussianGeometry.imageSubset F.dataExtIff.toData F.dataExtIff.fin (atTopElim s), hR ▸ IsCoprimePadicValIntTheory.onePointInfty F.dataExtIff hoff,
    ?_, ?_⟩
  · simp [SubmoduleTranslationSubgroupEquiv.subringInProof_68, IsCoprimePadicValIntTheory.sumIdentity_3 F.dataExtIff hoff, hz, GaussianGeometry.subgroupEquivMatrixEq]
  · have h := S.finrankFinrankPos_2.clsInProof F.dataExtIff s hs.1 hoff
    simp only [hz, d.actNatAbsEq _ hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hR, F.diteEqLeftConstEq] at h
    simp only [SubmoduleTranslationSubgroupEquiv.subringInProof_68, SubmoduleTranslationSubgroupEquiv.rootAckLog]
    push_cast at h ⊢
    linarith

private theorem subringEqRange {A : ArithmeticGaussianGeometry} {σ : Type} [DecidableEq σ] {Z : σ → submoduleInProof_63} {α γ :
    σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π')
    (s : ℤ × ℤ) (hs : F.dataExtIff.subalgebraMvPolynomial (atTopElim s)) :
    radius (F.subringInProof_68 s).shiftByNegFirstMoment ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.dataExtIff.sumR), FiniteMassSubmoduleSystem.rank (F.dataExtIff.sections (e + 1)) -
        (2 * F.dataExtIff.sumR + 1) * ∑ v, (F.dataExtIff.z v).firstMoment - F.dataExtIff.sumR * (F.dataExtIff.sumR + 1) * A.M.mass -
        (∑ v, (F.dataExtIff.z v).firstMoment) ^ 2 := by
  have hlg := BinaryForms.Data.rangeEqSum F.dataExtIff.toData hs.1
  have spanUniv_33 := BinaryForms.Data.sumIdentity_3 F.dataExtIff.toData hs.1
  rw [BinaryForms.Data.stepIdentityUnusedVariablesEq F.dataExtIff.toData hs] at hlg spanUniv_33
  have hm : totalRank (A.M.Sub Unit) = 1 := A.mass
  rw [L2Filtration.powIdentity_3 hm, SubmoduleTranslationSubgroupEquiv.subringInProof_68, spanUniv_33]
  linarith

def SubmoduleSubringCondition_6 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_63} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.NatAbsMinCondition s →
        F.NatAbsMinCondition s' → radius (F.subringInProof_68 s).shiftByNegFirstMoment = radius (F.subringInProof_68 s').shiftByNegFirstMoment

theorem hsSubring : SubmoduleSubringCondition_6 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have h₀ : 0 ≤ radius (F.subringInProof_68 s).shiftByNegFirstMoment := dist_nonneg
  have h₀' : 0 ≤ radius (F.subringInProof_68 s').shiftByNegFirstMoment := dist_nonneg
  rw [← pow_left_inj₀ h₀ h₀' two_ne_zero, subringEqRange F s (submoduleCondition_14 F s hs),
    subringEqRange F s' (submoduleCondition_14 F s' hs')]

end ExplicitBounds.TranslationMassTheory
