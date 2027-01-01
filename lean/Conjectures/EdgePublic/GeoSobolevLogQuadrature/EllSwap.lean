import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllPairBound

noncomputable section
namespace GSQ
open MeasureTheory

variable {η : ℂ} {W T : ℝ} {f : ℂ → ℝ}

lemma ellPair_finite_int (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (hT : 0 < T) (hf : Continuous f) (hs : HasCompactSupport f)
    (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry (ellPair η W T f)) μ := by
  obtain ⟨M,hM⟩ := ellPair_bound he hW hT hf hs
  apply (integrable_const (μ := μ) M).mono' (ellPair_meas η W T hf).aestronglyMeasurable
  exact ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (hM z.1 z.2)

lemma ellAvg_pair_prod (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (hT : 0 < T) (hf : Continuous f) (hs : HasCompactSupport f)
    (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (W ^ 2)⁻¹ * (∫ z, ∫ x : ℂ × ℂ, ellTest η W T f x.1 x.2 z ∂μ.prod ν ∂ellMeasure) =
    ((∫ x : ℂ × ℂ, ellPair η W T f x.1 x.2 ∂μ.prod ν) +
      (∫ x : ℂ × ℂ, ellPair η W T f x.1 x.2 ∂ν.prod μ)) / 2 := by
  have hi := ellPair_finite_int he hW hT hf hs (μ.prod ν)
  have hj := ellPair_finite_int he hW hT hf hs (ν.prod μ)
  rw [ellAvg_swap he hW hT hf hs measurable_fst measurable_snd, integral_div, integral_add _ _]
  · have h := integral_prod_swap (μ := ν) (ν := μ) (Function.uncurry (ellPair η W T f))
    simpa only [Function.uncurry, Prod.fst_swap, Prod.snd_swap] using
      congrArg (fun y => ((∫ x : ℂ × ℂ, ellPair η W T f x.1 x.2 ∂μ.prod ν) + y) / 2) h
  · exact hi
  · exact hj.swap

lemma ellAvg_pair_self (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (hT : 0 < T) (hf : Continuous f) (hs : HasCompactSupport f)
    (μ : Measure ℂ) [IsFiniteMeasure μ] :
    (W ^ 2)⁻¹ * (∫ z, ∫ x : ℂ × ℂ, ellTest η W T f x.1 x.2 z ∂μ.prod μ ∂ellMeasure) =
    ∫ x : ℂ × ℂ, ellPair η W T f x.1 x.2 ∂μ.prod μ := by
  rw [ellAvg_pair_prod he hW hT hf hs]
  ring

end GSQ
