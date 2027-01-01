import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllLift

noncomputable section
namespace GSQ
open MeasureTheory Set

def ellFactor (η h : ℂ) (a : ℝ) (z : EllVar) : ℝ :=
  -2 * ‖ellB η h‖ * ellSlope (ellShift η h a) z.1

def ellJ (η h : ℂ) (a : ℝ) (z : EllVar) : ℝ := ellFactor η h a z * z.1.re

def ellD (η h : ℂ) (a : ℝ) (z : EllVar) : ℝ :=
  ellJ η h a z * ellDirLog η h z.2.1 - ellFactor η h a z * (z.2.2 * z.2.1.re)

def ellProfile (η h u : ℂ) (w a : ℝ) (f : ℂ → ℝ) (z : EllVar) : ℝ :=
  ellEval η u w f (ellArg η h a z.1)

def ellCoef (η h u : ℂ) (w a : ℝ) (f : ℂ → ℝ) (H : EllVar → ℝ) : ℝ :=
  ∫ z in ellBox, ellProfile η h u w a f z * H z ∂ellMass

def ellJMean (η h u : ℂ) (w a : ℝ) (f : ℂ → ℝ) : ℝ :=
  ellCoef η h u w a f (ellJ η h a)

def ellDMean (η h u : ℂ) (w a : ℝ) (f : ℂ → ℝ) : ℝ :=
  ellCoef η h u w a f (ellD η h a)

lemma ellLift_J (η h : ℂ) (a : ℝ) (v : ℂ) :
    ellGap (ellShift η h a) v = a * ellJ η h a (ellLift v) := by
  rw [ellGap_eq, ellJ, ellFactor]
  change -2 * (a * ‖ellB η h‖) * v.re * ellSlope (ellShift η h a) v =
      a * (-2 * ‖ellB η h‖ * ellSlope (ellShift η h a) v * v.re)
  ring

lemma ellLift_D (η h : ℂ) (a : ℝ) {v : ℂ} (hv : v ≠ 0) :
    ellGap (ellShift η h a) v * ellXform η h a v =
    a * Real.log a * ellJ η h a (ellLift v) + a * ellD η h a (ellLift v) := by
  rw [ellLift_J, ellD, ellLift_log hv, ellJ, ellXform]
  change a * (ellFactor η h a (ellLift v) * v.re) *
      (Real.log a - Real.log ‖v‖ + ellDirLog η h (ellDir v)) =
    a * Real.log a * (ellFactor η h a (ellLift v) * v.re) +
    a * (ellFactor η h a (ellLift v) * v.re * ellDirLog η h (ellDir v) -
      ellFactor η h a (ellLift v) * (v.re * Real.log ‖v‖))
  ring

lemma ellBox_dir {z : EllVar} (hz : z ∈ ellBox) : ‖z.2.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp hz.2.1

lemma ellBox_ne {z : EllVar} (hz : z ∈ ellBox) : z.2.1 ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [ellBox_dir hz]; norm_num)

lemma ellHalf_ne {v : ℂ} (hv : v ∈ ellHalf) : v ≠ 0 := by
  have h : v.re < 0 := hv
  rintro rfl
  simp at h

lemma ellDir_arg_ne {η h θ : ℂ} (he : ‖η‖ < 1) (hh : h ≠ 0) (hθ : θ ≠ 0) :
    ellA η (ellO η h * (1 - Complex.I) * θ) ≠ 0 := by
  have ho : ellO η h ≠ 0 := norm_ne_zero_iff.mp (by rw [ellO_unit he hh]; norm_num)
  have hi : 1 - Complex.I ≠ 0 := left_ne_zero_of_mul_eq_one ellC_mul
  exact ellA_ne he (mul_ne_zero (mul_ne_zero ho hi) hθ)

lemma ellFactor_cont (η h : ℂ) (a : ℝ) : Continuous (ellFactor η h a) := by
  have hd : Continuous (fun z : EllVar => ellSlope (ellShift η h a) z.1) :=
    by
      have hu : Continuous (fun z : EllVar => (ellShift η h a, z.1)) :=
        continuous_const.prodMk continuous_fst
      have hc := ellSlope_smooth.continuous.comp hu
      simp only [Function.comp_def] at hc
      exact hc
  exact continuous_const.mul hd

lemma ellJ_cont (η h : ℂ) (a : ℝ) : Continuous (ellJ η h a) :=
  (ellFactor_cont η h a).mul (Complex.continuous_re.comp continuous_fst)

lemma ellD_cont {η h : ℂ} (he : ‖η‖ < 1) (hh : h ≠ 0) (a : ℝ) :
    ContinuousOn (ellD η h a) ellBox := by
  have hA := (ellA η).continuous_of_finiteDimensional
  have hd : ContinuousOn (fun z : EllVar => ellDirLog η h z.2.1) ellBox := by
    apply continuousOn_const.sub
    refine ContinuousOn.log ?_ (fun _ hz => norm_ne_zero_iff.mpr
      (ellDir_arg_ne he hh (ellBox_ne hz)))
    exact (hA.comp (continuous_const.mul (continuous_fst.comp continuous_snd))).norm.continuousOn
  exact ((ellJ_cont η h a).continuousOn.mul hd).sub
    (((ellFactor_cont η h a).mul (show Continuous (fun z : EllVar => z.2.2 * z.2.1.re)
      by fun_prop)).continuousOn)

lemma ellProfile_cont (η h u : ℂ) (w a : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    Continuous (ellProfile η h u w a f) := by
  have := (ellA η).continuous_of_finiteDimensional
  unfold ellProfile ellEval ellArg
  fun_prop

lemma ellCross_int_eq {η h : ℂ} {a : ℝ} (hs : |ellShift η h a| ≤ 64)
    (u : ℂ) (w : ℝ) (f : ℂ → ℝ) (F : ℝ → ℝ) {H : EllVar → ℝ}
    (hH : ContinuousOn H ellBox)
    (hrep : ∀ v ∈ ellDisk, ellCrossBody η h u w a f F v = H (ellLift v)) :
    IntegrableOn (ellCrossBody η h u w a f F) ellHalf ∧
      (∫ v in ellHalf, ellCrossBody η h u w a f F v) = ∫ z in ellBox, H z ∂ellMass := by
  have hi := (ellLift_int hH).congr_fun (fun v hv => (hrep v hv).symm) ellDisk_measurable
  constructor
  · rw [← integrable_indicator_iff ellHalf_measurable, ellCrossBody_supported hs,
      integrable_indicator_iff ellDisk_measurable]
    exact hi
  · rw [← integral_indicator ellHalf_measurable, ellCrossBody_supported hs,
      integral_indicator ellDisk_measurable, ← ellLift_integral hH]
    exact setIntegral_congr_fun ellDisk_measurable hrep

end GSQ
