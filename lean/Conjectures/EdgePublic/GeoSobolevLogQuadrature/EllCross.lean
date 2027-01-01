import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllFrame

noncomputable section
namespace GSQ
open MeasureTheory

def ellDir (v : ℂ) : ℂ := v / ‖v‖

def ellDirLog (η h θ : ℂ) : ℝ :=
  Real.log ‖h‖ - Real.log ‖ellA η (ellO η h * (1 - Complex.I) * θ)‖

def ellXform (η h : ℂ) (a : ℝ) (v : ℂ) : ℝ :=
  Real.log a - Real.log ‖v‖ + ellDirLog η h (ellDir v)

lemma ellDir_unit {v : ℂ} (hv : v ≠ 0) : ‖ellDir v‖ = 1 := by
  rw [ellDir, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr hv)

lemma ellDir_mul {v : ℂ} (hv : v ≠ 0) : (‖v‖ : ℂ) * ellDir v = v := by
  rw [ellDir, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))]

lemma ellG_mul {o : ℂ} (ho : ‖o‖ = 1) (v : ℂ) : ellG (o*v) = ellG v := by
  rw [ellG, norm_mul, ho, one_mul, ellG]

lemma ellWeight_arg {η h : ℂ} {W : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (p : ℂ) (a : ℝ) (v : ℂ) :
    ellWeight η W (ellPoint η W p (ellArg η h a v)) p =
      ellG (v + ellC * (ellShift η h a : ℂ)) := by
  rw [ellWeight_point he hW, ellArg, ellG_mul (ellO_unit he hh)]

lemma ellPoint_arg {η h : ℂ} {W : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (p : ℂ) (t : ℝ) (v : ℂ) :
    ellPoint η W p (ellArg η h (t/W) v) =
    ellPoint η W (p+t*h) (ellO η h * (v + (ellC-1) * (ellShift η h (t/W) : ℂ))) := by
  have h1 : ellArg η h (t/W) v =
      ellO η h * (ellShift η h (t/W) : ℂ) +
      ellO η h * (v + (ellC-1) * (ellShift η h (t/W) : ℂ)) := by
    unfold ellArg
    ring
  rw [ellPoint, ellPoint, h1, map_add, mul_add, ell_centered_A he hh hW]
  abel

lemma ellWeight_arg_right {η h : ℂ} {W : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (p : ℂ) (t : ℝ) (v : ℂ) :
    ellWeight η W (ellPoint η W p (ellArg η h (t/W) v)) (p+t*h) =
      ellG (v + (ellC-1) * (ellShift η h (t/W) : ℂ)) := by
  rw [ellPoint_arg he hh hW, ellWeight_point he hW, ellG_mul (ellO_unit he hh)]

lemma ellOnly_arg {η h : ℂ} {W t : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (ht : 0 < t) (p v : ℂ) :
    ellOnly η W (ellPoint η W p (ellArg η h (t/W) v)) p (p+t*h) =
      ellHalf.indicator (ellGap (ellShift η h (t/W))) v := by
  rw [ellOnly, ellWeight_arg he hh hW, ellWeight_arg_right he hh hW]
  change max (ellGap _ _) 0 = _
  have hs := (ellShift_pos he hh (div_pos ht hW)).le
  by_cases hv : v ∈ ellHalf
  · rw [Set.indicator_of_mem hv, max_eq_left (ellGap_nonneg hs (le_of_lt hv))]
  · rw [Set.indicator_of_notMem hv, max_eq_right (ellGap_nonpos hs (le_of_not_gt hv))]

lemma ellRot_arg {η h : ℂ} {W : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (p : ℂ) (t : ℝ) (v : ℂ) :
    ellRot η (ellPoint η W p (ellArg η h (t/W) v)) p - (p+t*h) =
      W * ellA η (ellO η h * (1 - Complex.I) * v) := by
  have h1 : (1-Complex.I) * ellArg η h (t/W) v =
      ellO η h * (ellShift η h (t/W) : ℂ) + ellO η h * (1 - Complex.I) * v := by
    unfold ellArg
    linear_combination (ellO η h * (ellShift η h (t/W) : ℂ)) * ellC_mul
  rw [ellRot_point he, h1, map_add, mul_add, ell_centered_A he hh hW]
  abel

lemma ellL_scale {t : ℝ} (ht : 0 < t) {η h : ℂ} (he : ‖η‖ < 1) (hh : h ≠ 0) :
    ellL η (t*h) = ellL η h := by
  rw [ellL, ellU_scale, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, Real.log_mul ht.ne' (norm_ne_zero_iff.mpr hh),
    Real.log_mul ht.ne' (norm_ne_zero_iff.mpr (ellU_ne he hh)), ellL]
  ring

lemma ellX_arg {η h v : ℂ} {W t : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (ht : 0 < t) (hv : v ≠ 0) (p : ℂ) :
    ellX η (ellPoint η W p (ellArg η h (t/W) v)) p (p+t*h) = ellXform η h (t/W) v := by
  have ho : ellO η h ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [ellO_unit he hh]; norm_num)
  have hd : ellDir v ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [ellDir_unit hv]; norm_num)
  have hi : 1 - Complex.I ≠ 0 := by
    intro h0
    have hx := ellC_mul
    rw [h0, zero_mul] at hx
    exact zero_ne_one hx
  have hpos := norm_ne_zero_iff.mpr (ellA_ne he (mul_ne_zero (mul_ne_zero ho hi) hd))
  have h1 : ellA η (ellO η h * (1 - Complex.I) * v) =
      (‖v‖ : ℂ) * ellA η (ellO η h * (1 - Complex.I) * ellDir v) := by
    rw [← ellA_scale, mul_left_comm, ellDir_mul hv]
  have hvn := norm_ne_zero_iff.mpr hv
  rw [ellX, ellRot_arg he hh hW, add_sub_cancel_left, h1, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hW, abs_of_nonneg (norm_nonneg v),
    Real.log_mul ht.ne' (norm_ne_zero_iff.mpr hh), Real.log_mul hW.ne' (mul_ne_zero hvn hpos),
    Real.log_mul hvn hpos, ellXform, ellDirLog, Real.log_div ht.ne' hW.ne']
  ring

lemma ellCross_arg {η h : ℂ} {W t : ℝ} (he : ‖η‖ < 1) (hh : h ≠ 0)
    (hW : 0 < W) (ht : 0 < t) (p v : ℂ) (F : ℝ → ℝ) :
    let y := ellPoint η W p (ellArg η h (t/W) v)
    ellOnly η W y p (p+t*h) * F (ellX η y p (p+t*h)) =
      ellHalf.indicator (fun z => ellGap (ellShift η h (t/W)) z * F (ellXform η h (t/W) z)) v := by
  intro y
  dsimp only [y]
  rw [ellOnly_arg he hh hW ht]
  by_cases hv : v ∈ ellHalf
  · have hv0 : v ≠ 0 := by
      intro h0
      have hx : v.re < 0 := hv
      simp [h0] at hx
    rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, ellX_arg he hh hW ht hv0]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_mul]

end GSQ
