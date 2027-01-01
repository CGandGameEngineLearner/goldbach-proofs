import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllLayerBound

noncomputable section
namespace GSQ
open MeasureTheory

lemma ellMeasure_sFinite : SFinite ellMeasure := by
  unfold ellMeasure
  infer_instance

lemma ellCenter_int {η : ℂ} {T : ℝ} (he : ‖η‖ ≤ 1/4) (hT : 0 < T)
    {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun z => f (ellA η z / T)) := by
  obtain ⟨C,hC⟩ := hs.isCompact.exists_bound_of_continuousOn continuousOn_id
  have hc : Continuous (fun z => f (ellA η z / T)) :=
    hf.comp ((ellA η).continuous_of_finiteDimensional.div_const _)
  apply hc.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ)
    (4/3 * (C*T))) ?_
  intro z hz
  have hv : f (ellA η z / T) ≠ 0 := hz
  have h := hC (ellA η z / T) (subset_tsupport f hv)
  rw [id_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT, div_le_iff₀ hT] at h
  exact mem_closedBall_zero_iff.mpr (by linarith [ellA_norm_ge he z])

lemma ellTest_norm_bound {η : ℂ} {W T : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (hT : 0 < T) {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ K : ℝ, ∀ p q : ℂ, (∫ z, ‖ellTest η W T f p q z‖ ∂ellMeasure) ≤ K := by
  obtain ⟨C,_,hc⟩ := ellAbsLayer_bound
  refine ⟨∫ z : ℂ, |f (ellA η z/T)| * C, fun p q => ?_⟩
  have hi := (ellTest_int he hW p q T hf).norm
  rw [ellMeasure, integral_prod _ hi]
  simp only [ellTest_abs_eq]
  apply integral_mono (show Integrable _ volume from (ellInt_layer he hW p q T hf.abs).2)
    ((ellCenter_int he hT hf hs).abs.mul_const C)
  intro z
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hc he hW (ellA η z) p q))
    (abs_nonneg _)

lemma ellTest_prod {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ]
    {η : ℂ} {W T : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hT : 0 < T)
    {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    {p q : ι → ℂ} (hp : Measurable p) (hq : Measurable q) :
    Integrable (fun z : ι × (ℂ × ℝ) => ellTest η W T f (p z.1) (q z.1) z.2)
      (μ.prod ellMeasure) := by
  let _ := ellMeasure_sFinite
  have hm := (ellTest_meas η W T hf (hp.comp measurable_fst) (hq.comp measurable_fst)
    (show Measurable (Prod.snd : ι × (ℂ × ℝ) → ℂ × ℝ) from measurable_snd))
  simp only [Function.comp_def] at hm
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall (fun x => ellTest_int he hW (p x) (q x) T hf), ?_⟩
  obtain ⟨C,hC⟩ := ellTest_norm_bound he hW hT hf hs
  apply (integrable_const (μ := μ) C).mono'
    (hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hC (p x) (q x)

lemma ellAvg_swap {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ]
    {η : ℂ} {W T : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hT : 0 < T)
    {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    {p q : ι → ℂ} (hp : Measurable p) (hq : Measurable q) :
    (W ^ 2)⁻¹ * (∫ z, ∫ x, ellTest η W T f (p x) (q x) z ∂μ ∂ellMeasure) =
      ∫ x, (ellPair η W T f (p x) (q x) + ellPair η W T f (q x) (p x)) / 2 ∂μ := by
  let _ := ellMeasure_sFinite
  have hi := ellTest_prod (μ := μ) he hW hT hf hs hp hq
  rw [← integral_prod_symm _ hi, integral_prod _ hi, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    ellTest_integral he hW (p x) (q x) T hf)

end GSQ
