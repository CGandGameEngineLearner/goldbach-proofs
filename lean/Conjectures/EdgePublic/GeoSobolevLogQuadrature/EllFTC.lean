import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllChange

noncomputable section
namespace GSQ
open MeasureTheory Set
open scoped ContDiff

def ellMean (f : ℝ → ℝ) (r d : ℝ) : ℝ :=
  ∫ l in Icc (0 : ℝ) 1, deriv f (r+l*d)

lemma ellMean_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => ellMean f x.1 x.2) := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  let F := fun (x : ℝ × ℝ) (l : ℝ) => deriv f (x.1 + l * x.2)
  have hF : ContDiff ℝ ∞ F.uncurry := by
    apply hd.comp
    fun_prop
  exact hF.parametric_integral isCompact_Icc (Subset.refl _)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

lemma ellMean_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (r d : ℝ) :
    f (r+d) - f r = d * ellMean f r d := by
  have hh := contDiff_infty_iff_deriv.mp hf
  have hder (l : ℝ) (_ : l ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => f (r+t*d)) (d * deriv f (r+l*d)) l := by
    have hx := ((hasDerivAt_id' l).mul_const d).const_add r
    rw [one_mul] at hx
    rw [mul_comm]
    exact (hh.1 (r+l*d)).hasDerivAt.comp l hx
  have hc : Continuous (fun l => d * deriv f (r+l*d)) :=
    continuous_const.mul (hh.2.continuous.comp (by fun_prop))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_const_mul, one_mul, zero_mul, add_zero] at h
  exact h.symm

def ellBase (s : ℝ) (v : ℂ) : ℝ :=
  2 - ‖v + (ellC-1) * s‖ ^ 2

def ellSlope (s : ℝ) (v : ℂ) : ℝ :=
  ellMean Real.smoothTransition (ellBase s v) (-2 * s * v.re)

lemma ellG_smooth : ContDiff ℝ ∞ ellG :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private lemma ell_base_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × ℂ => ellBase z.1 z.2) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℂ => (z.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun z : ℝ × ℂ => z.2 + (ellC-1) * (z.1 : ℂ)) :=
    contDiff_snd.add (contDiff_const.mul h1)
  exact contDiff_const.sub ((contDiff_norm_sq ℝ).comp h2)

private lemma ell_d_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × ℂ => -2 * z.1 * z.2.re) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℂ => z.2.re) :=
    Complex.reCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.mul contDiff_fst).mul h1

lemma ellSlope_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × ℂ => ellSlope z.1 z.2) := by
  have h := (ellMean_smooth Real.smoothTransition.contDiff).comp (ell_base_smooth.prodMk ell_d_smooth)
  simp only [Function.comp_def] at h
  exact h

lemma ellGap_eq (s : ℝ) (v : ℂ) :
    ellGap s v = (-2 * s * v.re) * ellSlope s v := by
  have h : 2 - ‖v + ellC * s‖ ^ 2 = ellBase s v + (-2 * s * v.re) := by
    unfold ellBase
    linarith [ellGap_sq s v]
  rw [ellGap, ellG, h, ellSlope, ← ellMean_mul Real.smoothTransition.contDiff]
  rfl

lemma ellGap_zero {s : ℝ} (hs : |s| ≤ 64) {v : ℂ} (hv : 100 ≤ ‖v‖) :
    ellGap s v = 0 := by
  have h {c : ℂ} (hc : ‖c‖ < 1) : ellG (v+c*s) = 0 := by
    have h1 := norm_sub_norm_le v (-(c*s))
    rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : 2 ≤ ‖v+c*s‖ := by nlinarith [abs_nonneg s]
    apply ellG_zero
    nlinarith
  rw [ellGap, h ellC_norm_lt, h ellC_sub_norm_lt, sub_self]

def ellDisk : Set ℂ := ellHalf ∩ Metric.closedBall (0 : ℂ) 100

lemma ellDisk_measurable : MeasurableSet ellDisk :=
  ellHalf_measurable.inter measurableSet_closedBall

lemma ellDisk_finite : volume ellDisk ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (inter_subset_right (s := ellHalf)
    (t := Metric.closedBall (0 : ℂ) 100))) measure_closedBall_lt_top).ne

lemma ellShift_small {η h : ℂ} {a : ℝ} (he : ‖η‖ ≤ 1/4) (hh : ‖h‖ ≤ 3)
    (ha : |a| ≤ 16) : |ellShift η h a| ≤ 64 := by
  rw [ellShift, abs_mul, abs_of_nonneg (norm_nonneg (ellB η h))]
  have hu : ‖ellB η h‖ ≤ 4 := by linarith [ellB_norm_le he h]
  nlinarith [abs_nonneg a]

lemma ellCrossBody_zero {η h : ℂ} {a : ℝ} (hs : |ellShift η h a| ≤ 64)
    (u : ℂ) (w : ℝ) (f : ℂ → ℝ) (F : ℝ → ℝ) {v : ℂ} (hv : 100 ≤ ‖v‖) :
    ellCrossBody η h u w a f F v = 0 := by
  rw [ellCrossBody, ellGap_zero hs hv, zero_mul, mul_zero]

lemma ellCrossBody_supported {η h : ℂ} {a : ℝ} (hs : |ellShift η h a| ≤ 64)
    (u : ℂ) (w : ℝ) (f : ℂ → ℝ) (F : ℝ → ℝ) :
    ellHalf.indicator (ellCrossBody η h u w a f F) =
      ellDisk.indicator (ellCrossBody η h u w a f F) := by
  ext v
  by_cases hv : v ∈ Metric.closedBall (0 : ℂ) 100
  · by_cases hx : v ∈ ellHalf
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show v ∈ ellDisk from ⟨hx,hv⟩)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show v ∉ ellDisk from fun h => hx h.1)]
  · have h' : 100 ≤ ‖v‖ := by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hv
      exact hv.le
    simp [Set.indicator, ellCrossBody_zero hs u w f F h']

end GSQ
