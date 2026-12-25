module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.EqvGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel AeTendstoAverageClosedBallEqIccTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

def aMemT (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem measurableInProof_22 : Measurable (aMemT p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
omit [Fact p.Prime] in
theorem icoMembership_5 {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) : aMemT p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold aMemT
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), ((div_le_iff₀' hp).2 hx.2).trans_lt h₂⟩
def pull (γ : BoundedWeight (p := p)) (x : ℝ) : ℝ := γ.1 (aMemT p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : PointHyperplaneModel a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (aMemT p)
theorem pullMeasurable (γ γ' : BoundedWeight (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hm : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [m, integral_map measurableInProof_22.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring
theorem indicatorGt_3 [IsAlgClosed K] (hM : M.mass = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).IsStarExtremal := by
  have a₁ : IntegralIdentityLogCondition S.n fun _ => 1 := .const zero_le_one
  refine IsStarExtremal.zMemRange hM (S.J.boxCondition_4 (a₁.indicatorInProof hA) (a₁.indicatorInProof hA.compl) a₁
    (.of_forall fun x => (indicator_self_add_compl_apply A (fun _ => 1) x).symm)) ?_ S.placeInProof
  rw [S.J.matrixInProof (a₁.indicatorInProof hA) (a₁.indicatorInProof hA.compl)]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem pullMeasurable_2 (γ : BoundedWeight (p := p)) : IntegralIdentityLogCondition S.n (pull γ) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine .memLpOfBound ((γ.2.1.comp measurableInProof_22).coe_nnreal_real.mul measurable_inv) C (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hx0 : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx1)
  have hγ : (γ.1 (aMemT p x) : ℝ) ≤ C := hC ⟨_, icoMembership_5 h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (γ.1 _).2 hx0, (mul_le_of_le_one_right (γ.1 _).2 (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem indicatorToNNReal_5 [IsAlgClosed K] (hM : M.mass = 1) (I : Set ℝ) (γ : BoundedWeight (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).IsStarExtremal := by
  have hp : (0 : ℝ) < p := by linarith
  have a₁ : IntegralIdentityLogCondition S.n fun _ => 1 := .const zero_le_one
  let T := {x | γ.1 (aMemT p x) ≠ 0}
  have hT : MeasurableSet T := (γ.2.1.comp measurableInProof_22) (measurableSet_singleton 0).compl
  have hA : MeasurableSet (T ∩ Iio (p : ℝ)) := hT.inter measurableSet_Iio
  have hB : MeasurableSet (T ∩ Ici (p : ℝ)) := hT.inter measurableSet_Ici
  have botGt := (a₁.indicatorInProof hB).smul ((p : ℝ≥0) ^ (-1 : ℤ))
  refine IsStarExtremal.mprInProof hM (S.J.boxCondition_4 (a₁.indicatorInProof hA) botGt (S.pullMeasurable_2 h₁ h₂ γ) ?_) ?_ (S.indicatorGt_3 hM hA)
    (((S.indicatorGt_3 hM hB).powGe_2 hM (-1)).congr hM
      (eqvInProof (S.J.eqvSmul _ (a₁.indicatorInProof hB) botGt (.of_forall fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases hxTImpl : x ∈ T
    · have hw : (γ.1 (aMemT p x) : ℝ) = aMemT p x := by
        have hI : aMemT p x ∈ I := mem_of_indicator_ne_zero (h _ ▸ show γ.1 (aMemT p x) ≠ 0 from hxTImpl)
        rw [h, indicator_of_mem hI, Real.coe_toNNReal _ (zero_le_one.trans (icoMembership_5 h₁ h₂ hx).1)]
      rw [pull, hw, aMemT]
      by_cases hxp : x < p
      · simp [hxTImpl, hxp, hx0]
      · simp only [hxp, ite_false, mem_inter_iff, hxTImpl, mem_Iio, and_false, not_false_eq_true, indicator_of_notMem,
          mem_Ici, not_lt.1 hxp, and_self, indicator_of_mem, zpow_neg, zpow_one, NNReal.coe_inv, NNReal.coe_natCast]
        field_simp
        ring
    · have h0 : γ.1 (aMemT p x) = 0 := not_not.1 hxTImpl
      simp [pull, hxTImpl, h0]
  · rw [S.J.matrixInProof (a₁.indicatorInProof hA) botGt]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x < p <;> simp [hx]

include S in
theorem outPrime [IsAlgClosed K] (hM : M.mass = 1) : Nonempty (SpectralRepresentation X) := by
  have hlo : 0 < lo := zero_lt_one.trans h₁
  have hz := S.measurableInvSuppGt hlo
  have hγ := S.pullMeasurable_2 h₁ h₂
  have hfin : IsFiniteMeasure (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal (hz.integrableGtGaussianReal hz).hasFiniteIntegral
  refine ⟨{ m := S.m
            fin := by unfold m; infer_instance
            supp := ?_
            ofWeight := fun γ => S.J.I (pull γ)
            add := fun γ γ' bsInProof_2 h => S.J.boxCondition_4 (hγ _) (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, add_mul])
            smul := fun c γ γ' h => S.J.eqvSmul c (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, mul_assoc])
            pairing_ofWeight_eq_integral := fun γ γ' => (S.J.matrixInProof (hγ _) (hγ _)).trans (S.pullMeasurable γ γ')
            one := eqvE (S.J.comapAlgebraMap_2 hz (hγ _) (.of_forall fun x => by simp [pull, BoundedWeight.const])) (S.eqvGt hlo)
            isStarExtremal_indicator := S.indicatorToNNReal_5 h₁ h₂ hM }⟩
  rw [m, Measure.map_apply measurableInProof_22 measurableSet_Ico.compl]
  exact withDensity_absolutelyContinuous _ _ (S.supp.mono fun x hx => icoMembership_5 h₁ h₂ hx)
end Spec

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
