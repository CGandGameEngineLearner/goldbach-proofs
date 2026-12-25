module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.OfNormedAddCommGroupContinuous
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.TendstoGtAtTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.MemLpStrongDual

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

def PosMoveAddData.AtTopMeasureCondition (W : ℕ → PosMoveAddData) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def PosMoveAddData.castGtNeSec (W : PosMoveAddData) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s => μ).map fun ω => ∑ c : W.s, W.w c • ω c

section NodeInterpolation
open ProbabilityTheory IsProbabilityMeasureMemLpTheory
variable (W : PosMoveAddData) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem sumGt_29 : Measurable fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem isProbabilityMeasureInProof_3 : IsProbabilityMeasure (W.castGtNeSec μ) := by
  unfold PosMoveAddData.castGtNeSec
  infer_instance

private theorem memLpInProof (h2 : MemLp id 2 μ) : MemLp id 2 (W.castGtNeSec μ) := by
  rw [PosMoveAddData.castGtNeSec, memLp_map_measure_iff aestronglyMeasurable_id (sumGt_29 W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).const_smul (W.w c)

private theorem charFunDualEqCharFun (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.castGtNeSec μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [← Finset.prod_coe_sort, charFunDual_apply, PosMoveAddData.castGtNeSec,
    integral_map (sumGt_29 W).aemeasurable (by fun_prop)]
  simp_rw [charFun_map_eq_charFunDual_smul, charFunDual_apply, ← integral_fintype_prod_eq_prod, map_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp

private theorem integralEqZero_6 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  have hint : Integrable (fun z : ℝ × ℝ => z) μ := h2.integrable one_le_two
  rw [L.integral_comp_comm hint, h0, map_zero]

private theorem integralIdentity_29 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.castGtNeSec μ = ∫ z, L z ^ 2 ∂μ := by
  have hL (c : W.s) : MemLp (fun z => W.w c * L z) 2 μ := (memLpInProof_5 h2 L).const_mul _
  have spanUniv_33 : ∫ ω, ∑ c : W.s, W.w c * L (ω c) ∂Measure.pi (fun _ : W.s => μ) = 0 := by
    have hint (c : W.s) : Integrable (fun ω : W.s → ℝ × ℝ => W.w c * L (ω c)) (Measure.pi fun _ : W.s => μ) :=
      ((hL c).comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).integrable one_le_two
    rw [integral_finsetSum _ fun c _ => hint c]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : W.s => μ) (f := L) (by fun_prop),
      integralEqZero_6 h2 h0, mul_zero]
  have hvar : Var[fun ω => ∑ c : W.s, W.w c * L (ω c); Measure.pi fun _ : W.s => μ] =
      ∑ c : W.s, W.w c ^ 2 * Var[L; μ] := by
    simpa only [Finset.sum_fn, variance_const_mul] using variance_sum_pi hL
  rw [variance_of_integral_eq_zero (Measurable.aemeasurable (by fun_prop)) spanUniv_33, ← Finset.sum_mul,
    Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul,
    variance_of_integral_eq_zero (by fun_prop) (integralEqZero_6 h2 h0 L)] at hvar
  rw [PosMoveAddData.castGtNeSec, integral_map (sumGt_29 W).aemeasurable (by fun_prop), ← hvar]
  simp

private theorem tendstoGtCharFunDual {W : ℕ → PosMoveAddData} (hW : PosMoveAddData.AtTopMeasureCondition W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).castGtNeSec μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : AEMeasurable L μ := L.continuous.aemeasurable
  have hL2 : MemLp id 2 (μ.map L) := (memLp_map_measure_iff aestronglyMeasurable_id hL).2 (memLpInProof_5 h2 L)
  have hL0Impl : ∫ x, x ∂μ.map L = 0 := by
    rw [integral_map hL (by fun_prop), integralEqZero_6 h2 h0]
  have ho := charFunEqPow (μ.map L) hL2 hL0Impl
  rw [integral_map hL (by fun_prop)] at ho
  have hw : ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, |(W i).w c| ≤ ε := fun ε hε =>
    (hW ε hε).mono fun i hi c hc => (abs_of_pos ((W i).pos c hc)).trans_le (hi c hc)
  simpa only [charFunDualEqCharFun] using tendstoGtAtTop_45 (fun i => (W i).sq) hw norm_charFun_le_one
    (integral_nonneg fun z => sq_nonneg (L z)) ho

end NodeInterpolation

theorem PosMoveAddData.AtTopMeasureCondition.tendstoBound_15 {W : ℕ → PosMoveAddData} (hW : PosMoveAddData.AtTopMeasureCondition W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).castGtNeSec μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hq, hr⟩ := IsProbabilityMeasureMemLpTheory.powIdentity_138 fun s t =>
    (integral_nonneg fun z => sq_nonneg _).trans_eq (IsProbabilityMeasureMemLpTheory.integralIdentity_17 h2 s t)
  refine ⟨p, q, r, hp, hq, hr, fun f C hf hC => ?_⟩
  have (i : ℕ) : IsProbabilityMeasure ((W i).castGtNeSec μ) := isProbabilityMeasureInProof_3 (W i)
  have hchar (L : StrongDual ℝ (ℝ × ℝ)) : Tendsto (fun i => charFunDual ((W i).castGtNeSec μ) L) atTop
      (𝓝 (charFunDual (IsProbabilityMeasureMemLpTheory.measureInProof_5 p q r) L)) := by
    have hQ : (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 = ∫ z, L z ^ 2 ∂μ := by
      rw [integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ 2) (IsProbabilityMeasureMemLpTheory.aevalIdentity_64 L z)),
        IsProbabilityMeasureMemLpTheory.integralIdentity_17 h2, ← hp, ← hq, ← hr]
      ring
    rw [IsProbabilityMeasureMemLpTheory.charFunDualEqCexp, hQ]
    exact tendstoGtCharFunDual hW h2 h0 L
  have hbound (i : ℕ) : ∫ z, f z ^ 2 ∂(W i).castGtNeSec μ ≤ 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
    have h₁ : ∫ z, z.1 ^ 2 ∂(W i).castGtNeSec μ = ∫ z, z.1 ^ 2 ∂μ :=
      integralIdentity_29 (W i) h2 h0 (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h₂ : ∫ z, z.2 ^ 2 ∂(W i).castGtNeSec μ = ∫ z, z.2 ^ 2 ∂μ :=
      integralIdentity_29 (W i) h2 h0 (ContinuousLinearMap.snd ℝ ℝ ℝ)
    rw [← h₁, ← h₂]
    exact IsProbabilityMeasureMemLpTheory.integralBound_8 (memLpInProof (W i) h2) hf hC
  rw [← IsProbabilityMeasureMemLpTheory.integralEqGaussianReal p q r hf]
  exact IsProbabilityMeasureMemLpTheory.tendstoGtAtTop_35 (IsProbabilityMeasureMemLpTheory.tendstoGtAtTop_38 hchar) hf
    (fun i => IsProbabilityMeasureMemLpTheory.memLpInProof_4 (memLpInProof (W i) h2) hf hC)
    (IsProbabilityMeasureMemLpTheory.memLpInProof_4 (IsProbabilityMeasureMemLpTheory.memLpMeasure p q r) hf hC) hbound

end ArithmeticProofFramework
