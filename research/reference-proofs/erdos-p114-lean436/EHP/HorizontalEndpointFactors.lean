module

public import EHP.RotatingEndpointArgumentMean

@[expose] public section
noncomputable section
open Complex Set

namespace EHP

theorem horizontal_drop_abs_lt_pi (zL zR ζ : ℂ)
    (hh : zL.im=zR.im) (hex : ζ.im≠zR.im) :
    |(zL-ζ).arg-(zR-ζ).arg|<Real.pi := by
  rcases lt_or_gt_of_ne hex with h|h
  · have hp : 0<(zR-ζ).im := by simpa using sub_pos.mpr h
    have hm : 0<(zL-ζ).im := by simpa [sub_im,hh] using hp
    have hp' := Complex.arg_nonneg_iff.mpr hp.le
    have hm' := Complex.arg_nonneg_iff.mpr hm.le
    have hp'' := Complex.arg_lt_pi_iff.mpr (Or.inr hp.ne')
    have hm'' := Complex.arg_lt_pi_iff.mpr (Or.inr hm.ne')
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · have hp : (zR-ζ).im<0 := by simpa using sub_neg.mpr h
    have hm : (zL-ζ).im<0 := by simpa [sub_im,hh] using hp
    have hp' := Complex.arg_neg_iff.mpr hp
    have hm' := Complex.arg_neg_iff.mpr hm
    have hp'' := Complex.neg_pi_lt_arg (zR-ζ)
    have hm'' := Complex.neg_pi_lt_arg (zL-ζ)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

private theorem angle_eq_on_Ioc {a b : ℝ} (ha : a∈Ioc (-Real.pi) Real.pi)
    (hb : b∈Ioc (-Real.pi) Real.pi) (hab : (a:Real.Angle)=(b:Real.Angle)) : a=b := by
  simpa only [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ha,
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hb] using congrArg Real.Angle.toReal hab

private theorem angle_eq_on_positive_turn {a b : ℝ} (ha : 0<a ∧ a≤2*Real.pi)
    (hb : 0<b ∧ b≤2*Real.pi) (hab : (a:Real.Angle)=(b:Real.Angle)) : a=b := by
  have hs : a-Real.pi=b-Real.pi := angle_eq_on_Ioc ⟨by linarith [ha.1],by linarith [ha.2]⟩
    ⟨by linarith [hb.1],by linarith [hb.2]⟩ (by simp only [Real.Angle.coe_sub,hab])
  linarith

/-- On the left endpoint the lifted argument crosses the negative real ray
exactly when the root is above the segment. -/
theorem horizontal_drop_inner_factor (zL zR ζ : ℂ)
    (hmre : zL.re<0) (hpre : 0<zR.re) (him : 0<zR.im) (hh : zL.im=zR.im)
    (hr : ‖zL‖=‖zR‖) (hb : ‖ζ‖≤‖zR‖) (hex : ζ.im≠zR.im) :
    (zL-ζ).arg-(zR-ζ).arg =
      (zL.arg-zR.arg)+(1-ζ/zL).arg-(1-ζ/zR).arg-
        (if zR.im<ζ.im then 2*Real.pi else 0) := by
  have hp₀ : zR≠0 := ne_of_apply_ne Complex.re (by simpa using hpre.ne')
  have hm₀ : zL≠0 := ne_of_apply_ne Complex.re (by simpa using hmre.ne)
  have factor (z : ℂ) (hz : z≠0) (him' : z.im=zR.im) :
      z*(1-ζ/z)=z-ζ ∧ 1-ζ/z≠0 := by
    have he : z*(1-ζ/z)=z-ζ := by field_simp
    refine ⟨he,fun h => hex ?_⟩
    rw [h,mul_zero] at he
    exact (congrArg Complex.im (sub_eq_zero.mp he.symm).symm).trans him'
  have fm := factor zL hm₀ hh
  have fp := factor zR hp₀ rfl
  have bound (z : ℂ) (hz : z≠0) (he : ‖z‖=‖zR‖) :=
    abs_lt.mp (abs_arg_one_sub_of_norm_le_one (ζ/z) (by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hz)).mpr (he.symm ▸ hb)))
  have bm := bound zL hm₀ hr
  have bp := bound zR hp₀ rfl
  have ap := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpre))
  have right : (zR-ζ).arg=zR.arg+(1-ζ/zR).arg := by
    rw [←fp.1]
    exact Complex.arg_mul hp₀ fp.2 ⟨by linarith [ap.1,bp.1],by linarith [ap.2,bp.2]⟩
  have am : Real.pi/2<zL.arg := by
    apply lt_of_not_ge
    intro harg
    rcases Complex.arg_le_pi_div_two_iff.mp harg with hx|hy
    · exact hmre.not_ge hx
    · rw [hh] at hy; exact him.not_gt hy
  have mpos : 0<zL.arg+(1-ζ/zL).arg := by linarith [bm.1]
  have mmax : zL.arg+(1-ζ/zL).arg≤2*Real.pi := by
    linarith [Complex.arg_le_pi zL,bm.2,Real.pi_pos]
  have ha := Complex.arg_mul_coe_angle hm₀ fm.2
  rw [fm.1,←Real.Angle.coe_add] at ha
  rw [right]
  split_ifs with h
  · have hbim : (zL-ζ).im<0 := by simpa [sub_im,hh] using sub_neg.mpr h
    have he : (zL-ζ).arg+2*Real.pi=zL.arg+(1-ζ/zL).arg := by
      apply angle_eq_on_positive_turn ⟨by linarith [Complex.neg_pi_lt_arg (zL-ζ),Real.pi_pos],
        by linarith [Complex.arg_neg_iff.mpr hbim]⟩ ⟨mpos,mmax⟩
      simpa only [Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero] using
        (show ((zL-ζ).arg:Real.Angle)=(zL.arg:Real.Angle)+((1-ζ/zL).arg:Real.Angle) by
          simpa only [Real.Angle.coe_add] using ha)
    linarith
  · have hpos : 0<(zL-ζ).im := by
      simpa [sub_im,hh] using sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hex)
    have hzpos : 0<(zL-ζ).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hpos.le)
      (fun e => hpos.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
    have he := angle_eq_on_positive_turn ⟨hzpos,by linarith [Complex.arg_le_pi (zL-ζ),Real.pi_pos]⟩
      ⟨mpos,mmax⟩ ha
    linarith

/-- Outside both endpoints the common polar factor cancels in the argument
difference. Regularity of the height puts the difference on one branch. -/
theorem horizontal_drop_outer_factor (zL zR ζ : ℂ) (hζ : ζ≠0)
    (hr : ‖zL‖=‖zR‖) (hb : ‖zR‖≤‖ζ‖) (hh : zL.im=zR.im) (hex : ζ.im≠zR.im) :
    (zL-ζ).arg-(zR-ζ).arg=(1-zL/ζ).arg-(1-zR/ζ).arg := by
  have hf (z : ℂ) (hz : z.im=zR.im) :
      ((z-ζ).arg:Real.Angle)=((-ζ).arg:Real.Angle)+((1-z/ζ).arg:Real.Angle) := by
    have he : (-ζ)*(1-z/ζ)=z-ζ := by field_simp; ring
    have hf₀ : 1-z/ζ≠0 := by
      intro hf
      rw [hf,mul_zero] at he
      exact hex ((congrArg Complex.im (sub_eq_zero.mp he.symm).symm).trans hz)
    simpa only [he] using Complex.arg_mul_coe_angle (neg_ne_zero.mpr hζ) hf₀
  have bounds (z : ℂ) (hz : ‖z‖≤‖ζ‖) :=
    abs_lt.mp (abs_arg_one_sub_of_norm_le_one (z/ζ) (by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hζ)).mpr hz))
  have hbm := bounds zL (hr.trans_le hb)
  have hbp := bounds zR hb
  have hdiff := abs_lt.mp (horizontal_drop_abs_lt_pi zL zR ζ hh hex)
  apply angle_eq_on_Ioc ⟨hdiff.1,hdiff.2.le⟩ ⟨by linarith [hbm.1,hbp.2],by linarith [hbm.2,hbp.1]⟩
  simp only [Real.Angle.coe_sub,hf zL hh,hf zR rfl,add_sub_add_left_eq_sub]

end EHP
