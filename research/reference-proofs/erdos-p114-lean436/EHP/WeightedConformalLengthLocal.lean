module

public import EHP.WeightedConformalLength

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal Classical

namespace EHP

/-- Only local regularity of the source map is needed for weighted
arclength substitution. Its arbitrary values away from the source set
do not enter the formula. -/
theorem weighted_hausdorff_image_local (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : InjOn f S)
    (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  let F := S.piecewise f (fun _ => 0)
  have hFm : Measurable F := hf.measurable_piecewise continuous_const.continuousOn hS.measurableSet
  have hF (z : ℂ) (hz : z ∈ S) : F z = f z := piecewise_eq_of_mem _ _ _ hz
  have hFc : ContinuousOn F S := hf.congr hF
  have hFi : InjOn F S := by
    intro z hz w hw he
    exact hinj hz hw (by simpa only [hF z hz, hF w hw] using he)
  have him : F '' S = f '' S := image_congr hF
  have hμ : imageLengthMeasure F S = imageLengthMeasure f S := by
    unfold imageLengthMeasure
    congr 2
    funext z
    exact hF z z.property
  rw [← him, ← map_imageLengthMeasure F S hS hFc hFi hFm, lintegral_map hg hFm,
    hμ, imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.eNorm.aemeasurable hS.measurableSet
  refine (lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hFm).aemeasurable)).trans ?_
  apply setLIntegral_congr_fun hS.measurableSet
  intro z hz
  dsimp only [Pi.mul_apply, Function.comp_def]
  rw [hF z hz]

end EHP
