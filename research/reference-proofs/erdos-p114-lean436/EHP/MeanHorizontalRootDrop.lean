module

public import EHP.RotatingHeightDirections
public import EHP.HorizontalEndpointFactors

@[expose] public section
noncomputable section
open Complex Set MeasureTheory Filter

namespace EHP

private theorem inner_angular_correction (ξ z : ℂ) (h : ‖ξ‖≤‖z‖) (hz : z≠0) :
    (∫ θ in (0:ℝ)..2*Real.pi, (1-Complex.exp (-(θ:ℂ)*I)*ξ/z).arg)=0 := by
  simp_rw [mul_div_assoc]
  exact integral_arg_one_sub_clockwise _ (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hz)).mpr h)

private theorem outer_angular_correction (ξ z : ℂ) (h : ‖z‖≤‖ξ‖) (hξ : ξ≠0) :
    (∫ θ in (0:ℝ)..2*Real.pi, (1-z/(Complex.exp (-(θ:ℂ)*I)*ξ)).arg)=0 := by
  have he (θ : ℝ) : z/(Complex.exp (-(θ:ℂ)*I)*ξ)=Complex.exp ((θ:ℂ)*I)*(z/ξ) := by
    rw [neg_mul,Complex.exp_neg]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  simp_rw [he]
  exact integral_arg_one_sub_counterclockwise _ (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hξ)).mpr h)

theorem rotatingRootDrop_inner_integral (ξ : ℂ) (s h : ℝ) (hs : 0<s) (hh : 0<h)
    (hb : ‖ξ‖≤‖(s:ℂ)+(h:ℂ)*I‖) :
    (∫ θ in (0:ℝ)..2*Real.pi, rotatingRootDrop ξ s h θ)=
      2*Real.pi*(2*Real.arctan (s/h))-
        2*Real.pi*∫ θ in (0:ℝ)..2*Real.pi, if h<normalProjection θ ξ then (1:ℝ) else 0 := by
  let zL : ℂ := ((-s:ℝ):ℂ)+(h:ℂ)*I
  let zR : ℂ := (s:ℂ)+(h:ℂ)*I
  let rot := fun θ : ℝ => Complex.exp (-(θ:ℂ)*I)*ξ
  have him : zL.im=zR.im := by simp [zL,zR]
  have hzL : zL≠0 := ne_of_apply_ne Complex.im (by simpa [zL] using hh.ne')
  have hzR : zR≠0 := ne_of_apply_ne Complex.im (by simpa [zR] using hh.ne')
  have hnorm : ‖zL‖=‖zR‖ := horizontal_endpoint_norm s h
  have hbase : zL.arg-zR.arg=2*Real.arctan (s/h) := by
    simpa [horizontalRootArgument,zL,zR] using horizontalRootArgument_model_decrease h s hh
  let eL := fun θ : ℝ => (1-rot θ/zL).arg
  let eR := fun θ : ℝ => (1-rot θ/zR).arg
  let step := fun θ : ℝ => if h<normalProjection θ ξ then (1:ℝ) else 0
  have hiL : IntervalIntegrable eL volume 0 (2*Real.pi) :=
    intervalIntegrable_endpoint_arg _ (by dsimp only [rot]; fun_prop) _ _
  have hiR : IntervalIntegrable eR volume 0 (2*Real.pi) :=
    intervalIntegrable_endpoint_arg _ (by dsimp only [rot]; fun_prop) _ _
  have hiS : IntervalIntegrable step volume 0 (2*Real.pi) := intervalIntegrable_above_root _ _ _ _
  have he : (∫ θ in (0:ℝ)..2*Real.pi, rotatingRootDrop ξ s h θ)=
      ∫ θ in (0:ℝ)..2*Real.pi, 2*Real.arctan (s/h)+eL θ-eR θ-2*Real.pi*step θ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_rotating_root_height ξ h hh] with θ hex _
    have ht := horizontal_drop_inner_factor zL zR (rot θ)
      (by simpa [zL] using neg_lt_zero.mpr hs) (by simpa [zR] using hs) (by simpa [zR] using hh)
      him hnorm (by simpa [rot,neg_mul,Complex.exp_neg] using hb)
      (by simpa [rot,zR,normalProjection] using hex)
    rw [hbase] at ht
    change (zL-rot θ).arg-(zR-rot θ).arg=_
    rw [ht]
    by_cases hhθ : h<normalProjection θ ξ <;> simp [step,eL,eR,zR,rot,normalProjection] at hhθ ⊢
  rw [he,intervalIntegral.integral_sub ((intervalIntegrable_const.add hiL).sub hiR) (hiS.const_mul _),
    intervalIntegral.integral_sub (intervalIntegrable_const.add hiL) hiR,
    intervalIntegral.integral_add intervalIntegrable_const hiL,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  have hL : (∫ θ in (0:ℝ)..2*Real.pi, eL θ)=0 := inner_angular_correction ξ zL (hnorm.symm ▸ hb) hzL
  have hR : (∫ θ in (0:ℝ)..2*Real.pi, eR θ)=0 := inner_angular_correction ξ zR hb hzR
  simp only [hL,hR,add_zero,sub_zero,smul_eq_mul,step]
  rw [intervalIntegral.integral_const_mul (2*Real.pi)]
  ring

theorem rotatingRootDrop_outer_integral (ξ : ℂ) (s h : ℝ) (hs : 0<s) (hh : 0<h)
    (hb : ‖(s:ℂ)+(h:ℂ)*I‖≤‖ξ‖) :
    (∫ θ in (0:ℝ)..2*Real.pi, rotatingRootDrop ξ s h θ)=0 := by
  let zL : ℂ := ((-s:ℝ):ℂ)+(h:ℂ)*I
  let zR : ℂ := (s:ℂ)+(h:ℂ)*I
  let rot := fun θ : ℝ => Complex.exp (-(θ:ℂ)*I)*ξ
  have hξ : ξ≠0 := norm_pos_iff.mp (hs.trans_le ((horizontal_endpoint_norm_ge s h hs.le).trans hb))
  have hnorm : ‖zL‖=‖zR‖ := horizontal_endpoint_norm s h
  let eL := fun θ : ℝ => (1-zL/rot θ).arg
  let eR := fun θ : ℝ => (1-zR/rot θ).arg
  have he : (∫ θ in (0:ℝ)..2*Real.pi, rotatingRootDrop ξ s h θ)=
      ∫ θ in (0:ℝ)..2*Real.pi, eL θ-eR θ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_rotating_root_height ξ h hh] with θ hex _
    exact horizontal_drop_outer_factor zL zR (rot θ) (mul_ne_zero (Complex.exp_ne_zero _) hξ)
      hnorm (by simpa [rot,neg_mul,Complex.exp_neg] using hb) (by simp [zL,zR])
      (by simpa [rot,zR,normalProjection] using hex)
  have hiL : IntervalIntegrable eL volume 0 (2*Real.pi) := intervalIntegrable_endpoint_arg _
    (by dsimp only [rot]; fun_prop) _ _
  have hiR : IntervalIntegrable eR volume 0 (2*Real.pi) := intervalIntegrable_endpoint_arg _
    (by dsimp only [rot]; fun_prop) _ _
  have hL : (∫ θ in (0:ℝ)..2*Real.pi, eL θ)=0 := outer_angular_correction ξ zL (hnorm.trans_le hb) hξ
  have hR : (∫ θ in (0:ℝ)..2*Real.pi, eR θ)=0 := outer_angular_correction ξ zR hb hξ
  rw [he,intervalIntegral.integral_sub hiL hiR,hL,hR,sub_self]

/-- At every positive height the angularly averaged loss is at most two
half-turns times the angular measure of roots above that height. For inner
roots this is an identity. For outer roots compare radially to an endpoint
of the segment, where both integral identities hold. -/
theorem rotatingRootDrop_integral_lower (ξ : ℂ) (s h : ℝ) (hs : 0<s) (hh : 0<h) :
    2*Real.pi*(2*Real.arctan (s/h))-2*Real.pi*
      (∫ θ in (0:ℝ)..2*Real.pi, if h<normalProjection θ ξ then (1:ℝ) else 0) ≤
        ∫ θ in (0:ℝ)..2*Real.pi, rotatingRootDrop ξ s h θ := by
  let R := ‖(s:ℂ)+(h:ℂ)*I‖
  by_cases hb : ‖ξ‖≤R
  · exact (rotatingRootDrop_inner_integral ξ s h hs hh hb).symm.le
  have hR : 0<R := hs.trans_le (horizontal_endpoint_norm_ge s h hs.le)
  have hb' : R<‖ξ‖ := lt_of_not_ge hb
  let q := R/‖ξ‖
  let η : ℂ := (q:ℂ)*ξ
  have hq : 0<q := div_pos hR (hR.trans hb')
  have hq1 : q≤1 := (div_le_one (hR.trans hb')).mpr hb'.le
  have he : ‖η‖=R := by simp [η,q,Complex.norm_real,hR.le,div_mul_cancel₀ _ (hR.trans hb').ne']
  have houter := rotatingRootDrop_outer_integral η s h hs hh he.ge
  have hinner := rotatingRootDrop_inner_integral η s h hs hh he.le
  rw [houter] at hinner
  rw [rotatingRootDrop_outer_integral ξ s h hs hh hb'.le]
  have hsub : (∫ θ in (0:ℝ)..2*Real.pi, if h<normalProjection θ η then (1:ℝ) else 0) ≤
      ∫ θ in (0:ℝ)..2*Real.pi, if h<normalProjection θ ξ then (1:ℝ) else 0 := by
    apply intervalIntegral.integral_mono (by positivity) (intervalIntegrable_above_root _ _ _ _)
      (intervalIntegrable_above_root _ _ _ _)
    intro θ
    have hproj : normalProjection θ η=q*normalProjection θ ξ := by
      dsimp only [normalProjection,η]
      rw [show Complex.exp (-(θ:ℂ)*I)*((q:ℂ)*ξ)=(q:ℂ)*(Complex.exp (-(θ:ℂ)*I)*ξ) by ring]
      simp
    by_cases hθ : h<normalProjection θ η
    · have hpos : 0<normalProjection θ ξ := (mul_pos_iff_of_pos_left hq).mp (hproj ▸ hh.trans hθ)
      have hθ' : h<normalProjection θ ξ :=
        hθ.trans_le (hproj.trans_le (mul_le_of_le_one_left hpos.le hq1))
      simp [hθ,hθ']
    · simp [hθ]; split_ifs <;> norm_num
  linarith only [hinner,mul_le_mul_of_nonneg_left hsub (show 0≤2*Real.pi by positivity)]

end EHP
