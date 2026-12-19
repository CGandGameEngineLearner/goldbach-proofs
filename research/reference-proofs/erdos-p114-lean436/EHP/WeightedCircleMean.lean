module

public import EHP.WeightedConformalLengthLocal
public import EHP.CircleMeanLength

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal

namespace EHP

theorem weighted_unitCircle_image_eq_average (f df : ℂ → ℂ) (B : ℂ[X])
    (hinj : InjOn f (sphere (0 : ℂ) 1))
    (hdfc : ContinuousOn df (sphere (0 : ℂ) 1))
    (hderiv : ∀ z ∈ sphere (0 : ℂ) 1, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ sphere (0 : ℂ) 1, df z ≠ 0) :
    (∫⁻ w in f '' sphere (0 : ℂ) 1, ENNReal.ofReal (‖B.eval w‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖df z‖ * ‖B.eval (f z)‖ ^ 2) 0 1) := by
  have hf : ContinuousOn f (sphere (0 : ℂ) 1) := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hw : ContinuousOn (fun z => df z * (B.eval (f z)) ^ 2) (sphere (0 : ℂ) 1) :=
    hdfc.mul ((B.continuous.comp_continuousOn hf).pow 2)
  rw [weighted_hausdorff_image_local f df (sphere (0 : ℂ) 1) (isCompact_sphere 0 1)
    (by rw [hausdorffMeasure_unitCircle]; exact ENNReal.ofReal_lt_top)
    hinj hdfc hderiv hdf _ (by fun_prop)]
  have he : (∫⁻ z in sphere (0 : ℂ) 1,
      (‖df z‖₊ : ℝ≥0∞) * ENNReal.ofReal (‖B.eval (f z)‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ∫⁻ z in sphere (0 : ℂ) 1, ENNReal.ofReal ‖df z * (B.eval (f z)) ^ 2‖ ∂(μH[1] : Measure ℂ) := by
    apply lintegral_congr
    intro z
    rw [norm_mul, norm_pow, ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [he, lintegral_unitCircle_norm_eq_average _ hw]
  congr 2
  apply Real.circleAverage_congr_sphere
  intro z _
  simp only [norm_mul, norm_pow]

end EHP
