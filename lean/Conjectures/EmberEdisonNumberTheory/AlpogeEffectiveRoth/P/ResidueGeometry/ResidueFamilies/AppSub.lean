module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.ERealCoeLeCoeIff

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

namespace SubBoundedLatticeHomData
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} (L : SubBoundedLatticeHomData M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem evalIdentityEqStep (s : K) (ξ : L2Filtration L.S) (a : ℝ) : (L.evalIdentity_14 s ξ).step a = L.ev s (ξ.step a) := rfl

theorem evalIdentityEqX (s : K) (x : M.F) : L.evalIdentity_14 s (L.constantCoeffIdentity_2 x) = x :=
  L2Filtration.ext (funext fun a => L.hUIdentity s (x.step a))

theorem valueEqZero_192 (x : M.F) : L.stepSub_2 (L.constantCoeffIdentity_2 x) = 0 :=
  (lintegral_congr fun a => L.valueEqZero_43 (x.step a)).trans lintegral_zero

private theorem evalIdentityEqZero (s : K) : L.evalIdentity_14 s 0 = 0 := by
  ext a
  rw [evalIdentityEqStep, L2Filtration.stepEqBot, L2Filtration.stepEqBot, apply_ite (L.ev s), L.specMapIdentity_4, L.botIdentity_27]

private theorem valueEqZero_279 : L.stepSub_2 0 = 0 := by
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [L2Filtration.stepEqBot, apply_ite L.dg, L.botMapBot.top, L.botMapBot.bot, ite_self]

theorem evalIdentityIdentity_8 (s : K) (c : ℝ≥0) (ξ : L2Filtration L.S) : L.evalIdentity_14 s (c • ξ) = c • L.evalIdentity_14 s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_smul', evalIdentityEqZero]
  · ext a
    rw [evalIdentityEqStep, L2Filtration.stepBoundInProof hc, L2Filtration.stepBoundInProof hc, evalIdentityEqStep]

theorem evalIdentityIdentity_21 (s : K) (c : ℝ) (ξ : L2Filtration L.S) : L.evalIdentity_14 s (ξ.shift c) = (L.evalIdentity_14 s ξ).shift c := rfl

theorem evalIdentityIdentity_11 (s : K) (ξ : L2Filtration L.S) : radius (L.evalIdentity_14 s ξ) = radius ξ := (L2Filtration.matrixIdentity_18 _ _ _ ξ ξ).2

private theorem matrixBound_163 (s : K) (ξ ζ : L2Filtration L.S) : conePairing ξ ζ ≤ conePairing (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) :=
  (L2Filtration.matrixIdentity_18 _ _ _ ξ ζ).1

theorem distBound_40 (s : K) (ξ ζ : L2Filtration L.S) : dist (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) ≤ dist ξ ζ := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, integrableOnEqIoi, integrableOnEqIoi, evalIdentityIdentity_11, evalIdentityIdentity_11]
  linarith [L.matrixBound_163 s ξ ζ]

theorem stepConditionIff (s : K) {ξ : L2Filtration L.S} : StepCondition (L.evalIdentity_14 s ξ) R ↔ StepCondition ξ R := by
  refine ⟨fun h => ⟨CompleteRankLattice.aEqTop_2 ?_, fun a ha => CompleteRankLattice.aEqBot_2 ?_⟩, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [totalRank, ← L.aevalEqEval_2 s, ← L.aevalEqEval_2 s, ← evalIdentityEqStep, h.1, L.specMapIdentity_4]
  · rw [← L.aevalEqEval_2 s, ← evalIdentityEqStep, h.2 a ha, CompleteRankLattice.val_bot]
  · rw [evalIdentityEqStep, h.1, L.specMapIdentity_4]
  · rw [evalIdentityEqStep, h.2 a ha, L.botIdentity_27]

theorem mulIdentity_109 (c : ℝ≥0) (ξ : L2Filtration L.S) : L.stepSub_2 (c • ξ) = c * L.stepSub_2 ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', valueEqZero_279, ENNReal.coe_zero, zero_mul]
  · have hc' : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hc)
    have h := lintegral_map (μ := volume) (L.botMapBot.measurableGtStep ξ) (measurable_mul_const (c : ℝ)⁻¹)
    rw [Real.map_volume_mul_right hc', lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
      smul_eq_mul] at h
    simp only [stepSub_2, L2Filtration.stepBoundInProof hc, div_eq_mul_inv, h]

theorem natAbsIdentity_16 (c : ℝ) (ξ : L2Filtration L.S) : L.stepSub_2 (ξ.shift c) = L.stepSub_2 ξ :=
  lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c

theorem stepSubBound_2 {ξ ζ : L2Filtration L.S} (hξ : StepCondition ξ R) (hζ : StepCondition ζ R) : L.stepSub_2 (ξ ⊞₂ ζ) ≤ L.stepSub_2 ξ + L.stepSub_2 ζ :=
  L.botMapBot.stepBoundInProof_24 L.hOneIdentity_3 hξ hζ

private theorem matrixLeToReal_3 {ξ : L2Filtration L.S} (hR : 0 ≤ R) (hξ : StepCondition ξ R) (h₁ : L.stepSub_2 ξ ≠ ∞) {y : L.S}
    (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, (conePairing (L2Filtration.ofLatticeElement (L.ev s y)) (L.evalIdentity_14 s ξ) - conePairing (L2Filtration.ofLatticeElement y) ξ) ≤
      (L.stepSub_2 ξ).toReal + 2 * R * (L.dg y).toReal := by
  have int : ∀ s, IntervalIntegrable (fun a => L.logInProof s (ξ.step a) y) volume (-R) R := fun s =>
    (intervalIntegrableGtStep (L.evalIdentity_14 s ξ) (L.ev s y) _ _).sub (intervalIntegrableGtStep ξ y _ _)
  have cardBound_2 : ∀ s, conePairing (L2Filtration.ofLatticeElement (L.ev s y)) (L.evalIdentity_14 s ξ) - conePairing (L2Filtration.ofLatticeElement y) ξ = ∫ a in -R..R, L.logInProof s (ξ.step a) y := by
    intro s
    rw [matrixIdentity, matrixIdentity _ ξ, ((L.stepConditionIff s).2 hξ).matrixEqRange_2 hR, hξ.matrixEqRange_2 hR, L.aevalEqEval_2, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (intervalIntegrableGtStep _ _ _ _)
        (intervalIntegrableGtStep _ _ _ _)]
    rfl
  have hD := (integrableGtStep_12 h₁).intervalIntegrable (a := -R) (b := R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) (hD.add (intervalIntegrable_const (c := (L.dg y).toReal)))
    (ae_restrict_of_ae ((stepDistinct_2 h₁).mono fun a ha => by
      have := logLeToReal ha hy T
      rw [Finset.sum_apply]
      linarith [(L.dg (ξ.step a ⊔ y)).toReal_nonneg, (L.dg (ξ.step a ⊓ y)).toReal_nonneg]))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add hD intervalIntegrable_const,
    stepEqStepSub hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [cardBound_2]
  linarith

theorem matrixLeToReal_2 {ξ ζ : L2Filtration L.S} (hR : 0 ≤ R) (hξ : StepCondition ξ R) (hζ : StepCondition ζ R) (h₁ : L.stepSub_2 ξ ≠ ∞)
    (h₂ : L.stepSub_2 ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (conePairing (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) - conePairing ξ ζ) ≤ 2 * R * ((L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal) := by
  have int : ∀ s, IntervalIntegrable (fun a => conePairing (L2Filtration.ofLatticeElement (L.ev s (ξ.step a))) (L.evalIdentity_14 s ζ) -
      conePairing (L2Filtration.ofLatticeElement (ξ.step a)) ζ) volume (-R) R := fun s =>
    (L2Filtration.intervalIntegrableGtMatrix (L.evalIdentity_14 s ξ) _ _ _).sub (L2Filtration.intervalIntegrableGtMatrix ξ _ _ _)
  have cardBound_2 : ∀ s, conePairing (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) - conePairing ξ ζ =
      ∫ a in -R..R, (conePairing (L2Filtration.ofLatticeElement (L.ev s (ξ.step a))) (L.evalIdentity_14 s ζ) - conePairing (L2Filtration.ofLatticeElement (ξ.step a)) ζ) := by
    intro s
    have hs := (L.stepConditionIff s).2 hξ
    rw [L2Filtration.matrixIdentity_60 hR hs.1 hs.2, L2Filtration.matrixIdentity_60 hR hξ.1 hξ.2, evalIdentity_14, evalIdentity_14, L2Filtration.measurableSndEq, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (L2Filtration.intervalIntegrableGtMatrix _ _ _ _)
        (L2Filtration.intervalIntegrableGtMatrix _ _ _ _)]
    rfl
  have hD := ((integrableGtStep_12 h₁).intervalIntegrable (a := -R) (b := R)).const_mul (2 * R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) ((intervalIntegrable_const (c := (L.stepSub_2 ζ).toReal)).add hD)
    (ae_restrict_of_ae ((stepDistinct_2 h₁).mono fun a ha => by
      rw [Finset.sum_apply]
      exact L.matrixLeToReal_3 hR hζ h₂ ha T))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add intervalIntegrable_const hD,
    intervalIntegral.integral_const_mul, stepEqStepSub hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [cardBound_2]
  linarith

theorem matrixLeToReal {ξ ζ : L2Filtration L.S} (hν : UnivFilterCondition ν π) (hR : 0 ≤ R) (hξ : StepCondition ξ R) (hζ : StepCondition ζ R)
    (h₁ : L.stepSub_2 ξ ≠ ∞) (h₂ : L.stepSub_2 ζ ≠ ∞) :
    (𝔼 i, (conePairing (L.evalIdentity_14 (ν i) ξ) (L.evalIdentity_14 (ν i) ζ) - conePairing ξ ζ)) ≤
      π * (2 * R * ((L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal)) :=
  hν.mulBoundInProof_73 (f := fun s => conePairing (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) - conePairing ξ ζ) (fun s => sub_nonneg.2 (L.matrixBound_163 s ξ ζ))
    (L.matrixLeToReal_2 hR hξ hζ h₁ h₂)

theorem distLeMatrix_7 (s : K) (ξ ζ : L2Filtration L.S) : dist (L.evalIdentity_14 s (ξ ⊞₂ ζ)) (L.evalIdentity_14 s ξ ⊞₂ L.evalIdentity_14 s ζ) ^ 2 ≤
    2 * (conePairing (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) - conePairing ξ ζ) := by
  have mulMemOfReal : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := IsCompleteCAT0.dist_sq_geodesicPoint_le ξ ζ ξ mulMemOfReal
  have h₂ := IsCompleteCAT0.dist_sq_geodesicPoint_le ξ ζ ζ mulMemOfReal
  have cn := IsCompleteCAT0.dist_sq_geodesicPoint_le (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ) (L.evalIdentity_14 s (IsCompleteCAT0.mid ξ ζ)) mulMemOfReal
  have l₁ := pow_le_pow_left₀ dist_nonneg (L.distBound_40 s (IsCompleteCAT0.mid ξ ζ) ξ) 2
  have l₂ := pow_le_pow_left₀ dist_nonneg (L.distBound_40 s (IsCompleteCAT0.mid ξ ζ) ζ) 2
  have e₁ := integrableOnEqIoi ξ ζ
  have e₂ := integrableOnEqIoi (L.evalIdentity_14 s ξ) (L.evalIdentity_14 s ζ)
  rw [evalIdentityIdentity_11, evalIdentityIdentity_11] at e₂
  rw [dist_self, dist_comm ξ (IsCompleteCAT0.geodesicPoint _ _ _), ← IsCompleteCAT0.mid] at h₁
  rw [dist_self, dist_comm ζ (IsCompleteCAT0.geodesicPoint _ _ _), dist_comm ζ ξ, ← IsCompleteCAT0.mid] at h₂
  rw [← IsCompleteCAT0.mid] at cn
  rw [box, box, evalIdentityIdentity_8, dist_smul_eq_mul, mul_pow, NNReal.coe_ofNat]
  linarith

private theorem subalgebraEndEqCompletionIdentity (z : ι → M.F) (ξ : L2Filtration L.S) :
    L.subalgebraEnd_2 ν ϑ z ξ = (𝔼 i, radius (z i) ^ 2) / 2 - L.matrixEvalIdentity ν ϑ z ξ + radius ξ ^ 2 / 2 := by
  simp only [subalgebraEnd_2, matrixEvalIdentity, integrableOnEqIoi, evalIdentityIdentity_11, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  ring

private theorem matrixLePow_19 {z : ι → M.F} {ξ : L2Filtration L.S} : L.StepSubSubalgebraEndCondition ν ϑ z ξ ↔ L.stepSub_2 ξ ≠ ∞ ∧
    ∀ ζ, L.stepSub_2 ζ ≠ ∞ → L.matrixEvalIdentity ν ϑ z ζ - conePairing ζ ξ ≤ L.matrixEvalIdentity ν ϑ z ξ - radius ξ ^ 2 := by
  refine and_congr_right fun _ => forall₂_congr fun ζ _ => ?_
  rw [subalgebraEndEqCompletionIdentity, subalgebraEndEqCompletionIdentity, integrableOnEqIoi]
  constructor <;> intro h <;> linarith

private theorem topIdentity_3 {L : Type*} [CompleteRankLattice L] (x : L2Filtration L) : conePairing (L2Filtration.ofLatticeElement ⊤) x = x.firstMoment := by
  have e : (L2Filtration.ofLatticeElement ⊤ : L2Filtration L) = L2Filtration.const 1 := by
    ext a
    rw [L2Filtration.stepEqBot_2, L2Filtration.constEqBot]
    split_ifs with h₀ h₁
    exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
  rw [e, L2Filtration.matrixEqMul, one_mul]

private theorem intervalIntegrableGtMatrix_3 (s : K) (ξ : L2Filtration L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => conePairing (L2Filtration.ofLatticeElement (L.ev s (ξ.step c))) y) volume a b :=
  L2Filtration.intervalIntegrableGtMatrix (L.evalIdentity_14 s ξ) y a b

omit [Nonempty ι] in
private theorem intervalIntegrableGtLab (z : ι → M.F) (ξ : L2Filtration L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.lab ν z (ξ.step c)) volume a b := by
  simp only [lab, Fintype.expect_eq_sum_div_card, matrixIdentity (z _)]
  refine IntervalIntegrable.div_const ?_ _
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum _ fun i _ => L.intervalIntegrableGtMatrix_3 (ν i) ξ (z i) a b

omit [Nonempty ι] in
private theorem labIdentity_20 (z : ι → M.F) {ξ : L2Filtration L.S} (hR : 0 ≤ R) (hξ : StepCondition ξ R) (h : L.stepSub_2 ξ ≠ ∞) :
    L.matrixEvalIdentity ν ϑ z ξ = -R * L.lab ν z ⊤ + ∫ a in -R..R, (L.lab ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have cardBound_2 : ∀ i, conePairing (z i) (L.evalIdentity_14 (ν i) ξ) =
      -R * conePairing (z i) (L2Filtration.ofLatticeElement ⊤) + ∫ a in -R..R, conePairing (L2Filtration.ofLatticeElement (L.ev (ν i) (ξ.step a))) (z i) := fun i => by
    have hs := (L.stepConditionIff (ν i)).2 hξ
    rw [matrixIdentity, L2Filtration.matrixIdentity_60 hR hs.1 hs.2, matrixIdentity (z i), topIdentity_3]
    rfl
  rw [intervalIntegral.integral_sub (L.intervalIntegrableGtLab z ξ _ _)
    ((integrableGtStep_12 h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    stepEqStepSub hξ h, matrixEvalIdentity, ← add_sub_assoc]
  simp only [cardBound_2, lab, L.specMapIdentity_4, Finset.expect_add_distrib, ← Finset.mul_expect, matrixIdentity (z _) (L2Filtration.ofLatticeElement (L.ev _ _))]
  simp only [Fintype.expect_eq_sum_div_card, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum fun i _ => L.intervalIntegrableGtMatrix_3 (ν i) ξ (z i) _ _]

omit [Nonempty ι] in
private theorem matrixBound_202 (hValuePos_4 : 0 ≤ ϑ) {z : ι → M.F} {h : L2Filtration L.S}
    (H : ∀ (ζ : L2Filtration L.S) (A : ℝ≥0), StepCondition ζ A → L.stepSub_2 ζ ≠ ∞ → L.matrixEvalIdentity ν ϑ z ζ ≤ conePairing h ζ) {ζ : L2Filtration L.S}
    (hζ : L.stepSub_2 ζ ≠ ∞) : L.matrixEvalIdentity ν ϑ z ζ ≤ conePairing h ζ := by
  have ev : ∀ s, Continuous (L.evalIdentity_14 s) := fun s =>
    (LipschitzWith.mk_one (L.distBound_40 s)).continuous
  have cont : Continuous fun ξ => (𝔼 i, conePairing (z i) (L.evalIdentity_14 (ν i) ξ)) - ϑ * (L.stepSub_2 ζ).toReal := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact ((continuous_finsetSum _ fun i _ => (continuousMatrix_3 _).comp (ev _)).div_const _).sub continuous_const
  refine le_of_tendsto_of_tendsto' ((cont.tendsto ζ).comp (tendstoGeAtTop ζ))
    (((continuousMatrix_3 h).tendsto ζ).comp (tendstoGeAtTop ζ)) fun n => ?_
  refine le_trans ?_ (H _ n (StepCondition.inlConditionLeDist n ζ) (ne_top_of_le_ne_top hζ (stepSubBound n ζ)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (stepSubBound n ζ)) hValuePos_4) _

theorem existsMatrixIsUnit (hν : UnivFilterCondition ν π) (hValuePos_4 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, StepCondition (z i) R) : ∃ ξ, L.StepSubSubalgebraEndCondition ν ϑ z ξ ∧ StepCondition ξ R := by
  obtain ⟨h, hh, hle, heq⟩ := L.labDistinct hν hValuePos_4 hR hπ hz
  have top : L.lab ν z ⊤ = h.firstMoment := by
    have e := (heq (-R)).2
    rwa [hh.1, L.botMapBot.top, ENNReal.toReal_zero, mul_zero, sub_zero, topIdentity_3] at e
  have fin : L.stepSub_2 h ≠ ∞ := by
    refine stepSubDistinct hh (fun a => (heq a).1) ?_
    have int := ((L.intervalIntegrableGtLab (ν := ν) z h (-R) R).sub
      (L2Filtration.intervalIntegrableGtMatrix h h (-R) R)).div_const ϑ
    simpa only [← (heq _).2, sub_sub_cancel, mul_div_cancel_left₀ _ hValuePos_4.ne'] using int
  have self : L.matrixEvalIdentity ν ϑ z h = radius h ^ 2 := by
    simp only [L.labIdentity_20 z hR hh fin, ← matrixEqPow, L2Filtration.matrixIdentity_60 hR hh.1 hh.2, top, (heq _).2]
  refine ⟨h, L.matrixLePow_19.2 ⟨fin, fun ζ hζ => ?_⟩, hh⟩
  rw [self, sub_self, sub_nonpos, matrixIdentity]
  refine L.matrixBound_202 hValuePos_4.le (fun ζ A hA hζ => ?_) hζ
  rw [L.labIdentity_20 z A.coe_nonneg hA hζ, matrixIdentity, L2Filtration.matrixIdentity_60 A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict (by linarith [A.coe_nonneg])
    ((L.intervalIntegrableGtLab z ζ _ _).sub ((integrableGtStep_12 hζ).intervalIntegrable.const_mul ϑ))
    (L2Filtration.intervalIntegrableGtMatrix ζ h _ _) ?_)
  exact ae_restrict_of_ae ((stepDistinct_2 hζ).mono fun a ha => hle _ ha)

variable {L} {z z' : ι → M.F} {ξ finiteIndexInProof : L2Filtration L.S}

theorem StepSubSubalgebraEndCondition.powIdentity_53 (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) : L.matrixEvalIdentity ν ϑ z ξ = radius ξ ^ 2 := by
  obtain ⟨fin, h⟩ := L.matrixLePow_19.1 h
  have h₀ := h 0 (by rw [valueEqZero_279]; exact ENNReal.zero_ne_top)
  have h₂ := h ((2 : ℝ≥0) • ξ) (by rw [mulIdentity_109]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
  have e₀ : L.matrixEvalIdentity ν ϑ z 0 = 0 := by simp [matrixEvalIdentity, evalIdentityEqZero, valueEqZero_279, matrixEqZero]
  have e₂ : L.matrixEvalIdentity ν ϑ z ((2 : ℝ≥0) • ξ) = 2 * L.matrixEvalIdentity ν ϑ z ξ := by
    simp only [matrixEvalIdentity, evalIdentityIdentity_8, mulIdentity_109, matrixIdentity_2, ← Finset.mul_expect, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_ofNat]
    ring
  rw [e₀, matrixEqZero_2] at h₀
  rw [e₂, matrixIdentity_4, matrixEqPow, NNReal.coe_ofNat] at h₂
  linarith

theorem StepSubSubalgebraEndCondition.finrankBound_22 (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) {ζ : L2Filtration L.S} (hζ : L.stepSub_2 ζ ≠ ∞) : L.matrixEvalIdentity ν ϑ z ζ ≤ conePairing ζ ξ := by
  linarith [(L.matrixLePow_19.1 h).2 ζ hζ, h.powIdentity_53]

theorem StepSubSubalgebraEndCondition.subalgebraEndLeIntegralClosure (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) : L.subalgebraEnd_2 ν ϑ z ξ ≤ (𝔼 i, radius (z i) ^ 2) / 2 := by
  rw [subalgebraEndEqCompletionIdentity, h.powIdentity_53]
  linarith [sq_nonneg (radius ξ)]

theorem StepSubSubalgebraEndCondition.evalBoundInProof (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) (h' : L.StepSubSubalgebraEndCondition ν ϑ z' finiteIndexInProof) : dist ξ finiteIndexInProof ≤ 𝔼 i, dist (z i) (z' i) := by
  have distBound_4 : (𝔼 i, (conePairing (z i) (L.evalIdentity_14 (ν i) ξ) - conePairing (z' i) (L.evalIdentity_14 (ν i) ξ) - conePairing (z i) (L.evalIdentity_14 (ν i) finiteIndexInProof) +
      conePairing (z' i) (L.evalIdentity_14 (ν i) finiteIndexInProof))) ≤ 𝔼 i, dist (z i) (z' i) * dist ξ finiteIndexInProof :=
    Finset.expect_le_expect fun i _ =>
      (matrixLeDist_3 _ _ _ _).trans (mul_le_mul_of_nonneg_left (L.distBound_40 _ _ _) dist_nonneg)
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul] at distBound_4
  have h₁ := h.finrankBound_22 h'.1
  have h₂ := h'.finrankBound_22 h.1
  have h₃ := h.powIdentity_53
  have h₄ := h'.powIdentity_53
  have sq : dist ξ finiteIndexInProof * dist ξ finiteIndexInProof ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ finiteIndexInProof := by
    rw [← sq, integrableOnEqIoi]
    rw [matrixIdentity] at h₁
    simp only [matrixEvalIdentity] at h₁ h₂ h₃ h₄
    linarith
  rcases (dist_nonneg (x := ξ) (y := finiteIndexInProof)).eq_or_lt with e | pos
  · exact e.ge.trans (Finset.expect_nonneg fun i _ => dist_nonneg)
  · exact le_of_mul_le_mul_right sq pos

omit [Infinite K] in
private theorem distIdentity_71 (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem) (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
    (x y : M.F) : dist (FiniteMassSubmoduleSystem.mapFiltration φ hφ x) (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) = dist x y :=
  L2Filtration.distIdentity_30 _ _ _ (map_inf (φ.app Unit)) x y

private theorem pullDivisibility (L : SubBoundedLatticeHomData M hM) (φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A) :
    ∃ Ψ : L2Filtration L.S → L2Filtration L.S, Isometry Ψ ∧ (∀ ζ s, L.evalIdentity_14 s (Ψ ζ) = FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (L.evalIdentity_14 s ζ)) ∧
      (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧ ∀ ζ R, StepCondition ζ R → StepCondition (Ψ ζ) R := by
  obtain ⟨ψ, hvImpl, logHeightLeFinrank, torsionPoints⟩ := L.push φ hφ
  refine ⟨L2Filtration.mapRankPreserving (⟨ψ, OrderHomClass.mono ψ⟩ : L.S →o L.S) hvImpl ψ.map_top',
    Isometry.of_dist_eq (L2Filtration.distIdentity_30 _ _ _ (map_inf ψ)), fun ζ s => L2Filtration.ext (funext fun a => logHeightLeFinrank s _),
    fun ζ => lintegral_mono fun a => torsionPoints _, fun ζ R h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [L2Filtration.stepIdentity_2, h.1]; exact ψ.map_top'
  · rw [L2Filtration.stepIdentity_2, h.2 a ha]; exact ψ.map_bot'

theorem appSub_2 (L : SubBoundedLatticeHomData M hM) (φ φ' : M.toSubmoduleSystem.Hom M.toSubmoduleSystem)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) (φ'.app ι A) = FiniteMassSubmoduleSystem.rank A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : L2Filtration L.S → L2Filtration L.S, Isometry Ψ ∧ (∀ ζ s, L.evalIdentity_14 s (Ψ ζ) = FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (L.evalIdentity_14 s ζ)) ∧
      (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧ (∀ ζ R, StepCondition ζ R → StepCondition (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : L2Filtration L.S), 0 ≤ ϑ →
        L.StepSubSubalgebraEndCondition ν ϑ z ζ → L.StepSubSubalgebraEndCondition ν ϑ (fun i => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, range⟩ := L.pullDivisibility φ hφ
  obtain ⟨toAffinePoint_50, -, evalEqZero_5, kLeFinrank, -⟩ := L.pullDivisibility φ' hφ'
  refine ⟨Ψ, iso, ev, dg, range, fun ν ϑ z ζ ζ' hValuePos_4 h h' => ?_⟩
  have back : ∀ x, FiniteMassSubmoduleSystem.mapFiltration φ' (hφ' Unit) (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) x) = x := fun x =>
    L2Filtration.ext (funext fun a => inv _)
  have h₁ : L.subalgebraEnd_2 ν ϑ (fun i => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.subalgebraEnd_2 ν ϑ z ζ := by
    simp only [subalgebraEnd_2, ev, distIdentity_71]
    gcongr
    exacts [h.1, dg ζ]
  have h₂ : L.subalgebraEnd_2 ν ϑ z (toAffinePoint_50 ζ') ≤ L.subalgebraEnd_2 ν ϑ (fun i => FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (z i)) ζ' := by
    simp only [subalgebraEnd_2, evalEqZero_5, ← distIdentity_71 φ' (hφ' Unit) (FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) _), back]
    gcongr
    exacts [h'.1, kLeFinrank ζ']
  have h₃ := h.2 (toAffinePoint_50 ζ') (ne_top_of_le_ne_top h'.1 (kLeFinrank ζ'))
  have h₄ := h'.2 (Ψ ζ) (ne_top_of_le_ne_top h.1 (dg ζ))
  have h₅ : dist (Ψ ζ) ζ' ^ 2 ≤ 0 := by linarith [sq_nonneg (dist (toAffinePoint_50 ζ') ζ)]
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h₅.antisymm (sq_nonneg _)))).symm

end SubBoundedLatticeHomData

end ArithmeticProofFramework.ResidueGeometry
