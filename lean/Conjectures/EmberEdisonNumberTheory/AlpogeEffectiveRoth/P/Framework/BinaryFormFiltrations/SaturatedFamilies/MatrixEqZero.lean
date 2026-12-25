module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ToOrderHomToOrderEmbedding
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.RootSharpMordellConjecture

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

private theorem tendstoGtMatrix (ξ η : submonoidEnd Λ M) :
    Tendsto (fun s => conePairing (ξ.ringHomBound s) (η.ringHomBound s)) cofinite (𝓝 (conePairing ξ η)) :=
  L2Filtration.tendstoGtMatrix_8 (L' := M.Sub Unit) (l := cofinite) submonoidEnd_2.ev submonoidEnd_2.aevalEqEval_2 submonoidEnd_2.submonoidEndEqTop
    (fun x y => submonoidEnd_2.tendstoGt_2 x y) ξ η

namespace SaturatedFiltration
variable (c c' : SaturatedFiltration M) (f : ℕ)
theorem matrixTendstoNhdsUniqueEq (s : OnePoint K) : (c.submonoidEnd_3 Λ f).ringHomBound s = c.fiber (homogeneousCoords (Λ.down f s)) := rfl
theorem matrixIdentity_123 : conePairing (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) = c.limUnderCofinite c' :=
  tendsto_nhds_unique (tendstoGtMatrix _ _)
    ((c.tendstoGtMatrix_7 c').comp (Function.LeftInverse.injective (Λ.sIdentity_5 f)).tendsto_cofinite)
theorem constSubmonoidEndEq (s : OnePoint K) (z : M.F) :
    submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) = c.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f := by
  have const : ∀ S, (SaturatedFamily.const S).submonoidEndSupportMonomial Λ f s z = submonoidEnd_2.isIntegralToSubring s z (submonoidEnd_2.coeffEqSupport Λ S) := fun S => by
    rw [← submonoidEnd_2.genIdentity_4 s z f _ (SaturatedFamily.constEqZero S).1, MonotoneOnToRealTheory.submonoidEndIdentity_8 rfl]
  have top : submonoidEnd_2.isIntegralToSubring s z (⊤ : submonoidEnd_2 Λ M) = z.firstMoment := by rw [← submonoidEnd_2.subEqTop_4, submonoidEnd_2.matrixIdentity_50, L2Filtration.topIdentity_3]
  have step : ∀ a, submonoidEnd_2.isIntegralToSubring s z ((c.submonoidEnd_3 Λ f).step a) = (c.step a).submonoidEndSupportMonomial Λ f s z := fun a =>
    submonoidEnd_2.genIdentity_4 s z f _ (c.deg a)
  have int := MonotoneOnToRealTheory.integrableGtStep_4 c (·.submonoidEndSupportMonomial Λ f s z) (by rw [const, submonoidEnd_2.matrixIdentity_50, L2Filtration.botEqZero, matrixEqZero_2])
  rw [const, submonoidEnd_2.subEqTop_4] at int
  rw [submonoidEnd.isIntegralToSubring, L2Filtration.degIdentity_2 (by simpa only [step] using int), SaturatedFiltration.isIntegralToSubring, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  have hQ : (Λ.Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (Λ.starPos f).ne'
  simp only [step, top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false, L2Filtration.mulIdentity_2, sub_div, ite_div, zero_div,
    mul_div_cancel_left₀ _ hQ, SaturatedFamily.submonoidEndSupportMonomial]
theorem matrixENNRealLe : (c.submonoidEnd_3 Λ f).MatrixSubmonoidEndCondition ∧ (c.submonoidEnd_3 Λ f).ringHomEqSupport ≤ c.ringHomEqSupport / Λ.Q f := by
  have le : (c.submonoidEnd_3 Λ f).matrixInProof_16 ≤ ENNReal.ofReal (c.ringHomEqSupport / Λ.Q f) := by
    rw [SaturatedFiltration.ringHomEqSupport, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((MonotoneOnToRealTheory.integrableGtStep_6 c).div_const _)
      (.of_forall fun a => div_nonneg (c.step a).valueNonneg_33 (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => submonoidEnd_2.genLeENNReal f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le,
    ENNReal.toReal_le_of_le_ofReal (div_nonneg c.valueNonneg_33 (Λ.Q f).coe_nonneg) le⟩
end SaturatedFiltration
namespace submonoidEnd
variable (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F)
theorem isAdmissibleEqRange {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and
    ((MonotoneOnToRealTheory.distBound_134 ξ hε).and (MonotoneOnToRealTheory.distBound_134 η hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩
theorem distLeAdd_15 (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ c.ringHomEqSupport / Λ.Q f ≤ ξ.ringHomEqSupport + ε :=
  ((eventually_ge_atTop f₀).and (MonotoneOnToRealTheory.distLeAdd_24 h hε)).exists
theorem matrixLeLiminf (x : ℕ → submonoidEnd Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.matrixInProof_16 ≤ liminf (fun n => (x n).matrixInProof_16) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (by isBoundedDefault)
    ((h.eventually (MonotoneOnToRealTheory.lowerSemicontinuousMatrix ξ c hc)).mono fun _ => le_of_lt)
theorem arithmeticActionDistinct_2 : (ξ.ringHomBound s).rankMeasure = ξ.rankMeasure := L2Filtration.stepIdentityEq ..
theorem matrixIdentityMatrixEq : radius (ξ.ringHomBound s) = radius ξ := (L2Filtration.matrixIdentity_18 _ _ _ ξ ξ).2
theorem matrixMatrixIdentityEq (a : ℝ≥0) : (a • ξ).ringHomBound s = a • ξ.ringHomBound s := L2Filtration.lipschitzWithMkOneEq ..
theorem matrixBound_5 : conePairing ξ η ≤ conePairing (ξ.ringHomBound s) (η.ringHomBound s) := (L2Filtration.matrixIdentity_18 _ _ _ ξ η).1
theorem distBound_21 : dist (ξ.ringHomBound s) (η.ringHomBound s) ≤ dist ξ η :=
  ((L2Filtration.lipschitzWithInProof (submonoidEnd_2.ev s) (submonoidEnd_2.aevalEqEval_2 s) (submonoidEnd_2.submonoidEndEqTop s)).dist_le_mul ξ η).trans_eq (by simp)
theorem tendstoGtMatrix : Tendsto (fun s => conePairing (ξ.ringHomBound s) (η.ringHomBound s)) cofinite (𝓝 (conePairing ξ η)) :=
  BinaryForms.tendstoGtMatrix ξ η
theorem antisymmMatrixBoundEq_2 (h : conePairing (ξ.ringHomBound s) (η.ringHomBound s) ≤ conePairing ξ η) : ringHomBound (ξ ⊞₂ η) s = ξ.ringHomBound s ⊞₂ η.ringHomBound s :=
  L2Filtration.distIdentityEq _ _ _ ξ η (h.antisymm (matrixBound_5 ξ η s))
theorem submonoidEndStepEq (h : ∀ s, ξ.ringHomBound s = η.ringHomBound s) : ξ = η :=
  L2Filtration.ext (funext fun a => submonoidEnd_2.ext fun s => congrArg (·.step a) (h s))
theorem zIdentity_3 : (coeffEqSupport Λ z).ringHomBound s = z := rfl
theorem matrixIdentity_67 : conePairing (coeffEqSupport Λ z) (coeffEqSupport Λ z') = conePairing z z' := L2Filtration.matrixIdentity_92 _ _ _ submonoidEnd_2.isGLBUniqueEq z z'
theorem matrixLintegralCongrEq (a : ℝ≥0) : coeffEqSupport Λ (a • z) = a • coeffEqSupport Λ z := L2Filtration.lipschitzWithMkOneEq ..
theorem matrixEqZero_9 : (coeffEqSupport Λ z).matrixInProof_16 = 0 := (lintegral_congr fun a => submonoidEnd_2.valueEqZero_43 (z.step a)).trans lintegral_zero
end submonoidEnd
end BinaryForms
end ArithmeticProofFramework
