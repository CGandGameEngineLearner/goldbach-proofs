import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllRegion

noncomputable section
namespace GSQ
open MeasureTheory

def ellC : ℂ := (1 + Complex.I) / 2

def ellO (η h : ℂ) : ℂ := ellB η h / ‖ellB η h‖

def ellShift (η h : ℂ) (a : ℝ) : ℝ := a * ‖ellB η h‖

def ellArg (η h : ℂ) (a : ℝ) (v : ℂ) : ℂ :=
  ellO η h * (v + ellC * (ellShift η h a : ℂ))

def ellCtr (η : ℂ) (W : ℝ) (p v : ℂ) : ℂ := ellB η p + W * v

def ellPoint (η : ℂ) (W : ℝ) (p v : ℂ) : ℂ := p + W * ellA η v

def ellGap (s : ℝ) (v : ℂ) : ℝ :=
  ellG (v + ellC * s) - ellG (v + (ellC - 1) * s)

def ellHalf : Set ℂ := {v : ℂ | v.re < 0}

lemma ellHalf_measurable : MeasurableSet ellHalf := measurableSet_lt
  Complex.continuous_re.measurable measurable_const

lemma ellC_mul : (1 - Complex.I) * ellC = 1 := by
  unfold ellC
  linear_combination -(1/2 : ℂ) * Complex.I_sq

lemma ellC_normSq : Complex.normSq ellC = 1/2 := by
  rw [ellC, Complex.normSq_apply]
  norm_num [Complex.div_re, Complex.div_im]

lemma ellC_norm_lt : ‖ellC‖ < 1 := by
  have h := ellC_normSq
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith

lemma ellC_sub_norm_lt : ‖ellC - 1‖ < 1 := by
  have h : Complex.normSq (ellC - 1) = 1/2 := by
    rw [ellC, Complex.normSq_apply]
    norm_num [Complex.div_re, Complex.div_im]
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith

lemma ellGap_sq (s : ℝ) (v : ℂ) :
    ‖v + ellC * s‖ ^ 2 - ‖v + (ellC - 1) * s‖ ^ 2 = 2 * s * v.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, ellC]
  simp
  ring

lemma ellGap_nonneg {s : ℝ} (hs : 0 ≤ s) {v : ℂ} (hv : v.re ≤ 0) :
    0 ≤ ellGap s v := by
  apply sub_nonneg.mpr
  apply Real.smoothTransition.monotone
  linarith [ellGap_sq s v, mul_nonpos_of_nonneg_of_nonpos hs hv]

lemma ellGap_nonpos {s : ℝ} (hs : 0 ≤ s) {v : ℂ} (hv : 0 ≤ v.re) :
    ellGap s v ≤ 0 := by
  apply sub_nonpos.mpr
  apply Real.smoothTransition.monotone
  linarith [ellGap_sq s v, mul_nonneg hs hv]

lemma ellO_unit {η h : ℂ} (he : ‖η‖ < 1) (hh : h ≠ 0) : ‖ellO η h‖ = 1 := by
  rw [ellO, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (ellB_ne he hh))

lemma ellO_mul {η h : ℂ} (he : ‖η‖ < 1) (hh : h ≠ 0) :
    ellO η h * (‖ellB η h‖ : ℂ) = ellB η h := by
  rw [ellO, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (ellB_ne he hh)))]

lemma ellA_scale (η : ℂ) (c : ℝ) (z : ℂ) : ellA η (c*z) = c*ellA η z := by
  simpa only [Complex.real_smul] using map_smul (ellA η) c z

lemma ellB_scale (η : ℂ) (c : ℝ) (z : ℂ) : ellB η (c*z) = c*ellB η z := by
  simpa only [Complex.real_smul] using map_smul (ellB η) c z

lemma ellU_scale (η : ℂ) (c : ℝ) (z : ℂ) : ellU η (c*z) = c*ellU η z := by
  simpa only [Complex.real_smul] using map_smul (ellU η) c z

lemma ellA_ctr {η : ℂ} (he : ‖η‖ < 1) (W : ℝ) (p v : ℂ) :
    ellA η (ellCtr η W p v) = ellPoint η W p v := by
  rw [ellCtr, map_add, ellAB he, ellA_scale, ellPoint]

lemma ellWeight_point {η : ℂ} {W : ℝ} (he : ‖η‖ < 1) (hW : 0 < W) (p v : ℂ) :
    ellWeight η W (ellPoint η W p v) p = ellG v := by
  rw [ellWeight, ellPoint, sub_add_cancel_left, map_neg, ellB_scale, ellBA he,
    neg_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hW.ne'), ellG_neg]

lemma ellRot_point {η : ℂ} (he : ‖η‖ < 1) (W : ℝ) (p v : ℂ) :
    ellRot η (ellPoint η W p v) p = p + W * ellA η ((1-Complex.I)*v) := by
  rw [ellRot, ellPoint, sub_add_cancel_left, map_neg, ellU_scale, ellUA he, sub_mul,
    one_mul, map_sub]
  ring

lemma ellShift_pos {η h : ℂ} (he : ‖η‖ < 1) (hh : h ≠ 0) {a : ℝ} (ha : 0 < a) :
    0 < ellShift η h a :=
  mul_pos ha (norm_pos_iff.mpr (ellB_ne he hh))

lemma ellO_shift {η h : ℂ} (he : ‖η‖ < 1) (hh : h ≠ 0) (a : ℝ) :
    ellO η h * (ellShift η h a : ℂ) = a * ellB η h := by
  rw [ellShift, Complex.ofReal_mul, mul_left_comm, ellO_mul he hh]

lemma ell_centered {η h : ℂ} {W : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (t : ℝ) :
    (W : ℂ) * (ellO η h * (ellShift η h (t/W) : ℂ)) = t * ellB η h := by
  rw [ellO_shift he hh, Complex.ofReal_div, ← mul_assoc,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hW.ne')]

lemma ell_centered_A {η h : ℂ} {W : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (t : ℝ) :
    (W : ℂ) * ellA η (ellO η h * (ellShift η h (t/W) : ℂ)) = t*h := by
  rw [← ellA_scale, ell_centered he hh hW, ellA_scale, ellAB he]

end GSQ
