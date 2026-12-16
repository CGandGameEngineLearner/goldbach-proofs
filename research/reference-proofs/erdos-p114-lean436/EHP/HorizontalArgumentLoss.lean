module

public import EHP.HorizontalArgument

@[expose] public section

noncomputable section

open Complex Real Set

namespace EHP

theorem horizontal_endpoint_norm (s h:ℝ) :
    ‖((-s:ℝ):ℂ)+(h:ℂ)*I‖=‖(s:ℂ)+(h:ℂ)*I‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,add_re,ofReal_re,
    mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero,
    add_im,mul_im,mul_one,zero_add]
  ring

theorem horizontal_endpoint_norm_ge (s h:ℝ) (hs:0≤s) :
    s≤‖(s:ℂ)+(h:ℂ)*I‖ := by
  simpa [abs_of_nonneg hs] using Complex.abs_re_le_norm ((s:ℂ)+(h:ℂ)*I)

theorem horizontalRootArgument_loss_below (ζ:ℂ) (s h:ℝ)
    (hs:0<s) (hh:0<h) (hζ:ζ.im<h) :
    2*Real.arctan (s/h)-Real.pi*‖ζ‖/s ≤
      horizontalRootArgument ζ h (-s)-horizontalRootArgument ζ h s := by
  have hbase := horizontalRootArgument_model_decrease h s hh
  have hnorm := horizontal_endpoint_norm_ge s h hs.le
  by_cases hsmall:‖ζ‖<‖(s:ℂ)+(h:ℂ)*I‖
  · have hpert (x:ℝ) (hx:‖(x:ℂ)+(h:ℂ)*I‖=‖(s:ℂ)+(h:ℂ)*I‖) :
        |horizontalRootArgument ζ h x-horizontalRootArgument 0 h x| ≤
          (Real.pi/2)*(‖ζ‖/s) := by
      have hhx:0<((x:ℂ)+(h:ℂ)*I).im:=by simpa using hh
      have hhz:0<((x:ℂ)+(h:ℂ)*I-ζ).im:=by simpa using sub_pos.mpr hζ
      have hdist:‖((x:ℂ)+(h:ℂ)*I-ζ)-((x:ℂ)+(h:ℂ)*I)‖=‖ζ‖:=by
        have he:((x:ℂ)+(h:ℂ)*I-ζ)-((x:ℂ)+(h:ℂ)*I)= -ζ:=by ring
        rw [he,norm_neg]
      have hP:=upper_half_plane_argument_perturbation
        ((x:ℂ)+(h:ℂ)*I-ζ) ((x:ℂ)+(h:ℂ)*I) hhz hhx (by rwa [hdist,hx])
      rw [hdist,hx] at hP
      simpa only [horizontalRootArgument,sub_zero] using hP.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (norm_nonneg ζ) hs hnorm) (by positivity))
    have hleft:=hpert (-s) (horizontal_endpoint_norm s h)
    have hright:=hpert s rfl
    have hl: - (Real.pi/2)*(‖ζ‖/s) ≤
        horizontalRootArgument ζ h (-s)-horizontalRootArgument 0 h (-s) := by
      linarith [(abs_le.mp hleft).1]
    have hr:horizontalRootArgument ζ h s-horizontalRootArgument 0 h s ≤
        (Real.pi/2)*(‖ζ‖/s):=(abs_le.mp hright).2
    have he:Real.pi*‖ζ‖/s=2*((Real.pi/2)*(‖ζ‖/s)):=by ring
    rw [he]
    linarith only [hbase,hl,hr]
  · have hζs:s≤‖ζ‖:=hnorm.trans (le_of_not_gt hsmall)
    have hratio:(1:ℝ)≤‖ζ‖/s:=(one_le_div hs).mpr hζs
    have hcost:Real.pi≤Real.pi*‖ζ‖/s:=by
      have hp:=mul_le_mul_of_nonneg_left hratio Real.pi_pos.le
      simpa only [mul_one,mul_div_assoc] using hp
    have ha:2*Real.arctan (s/h)≤Real.pi:=by linarith [(Real.arctan_mem_Ioo (s/h)).2]
    have hD:=horizontalRootArgument_decrease_nonneg ζ h s hζ hs.le
    linarith only [hcost,ha,hD]

theorem horizontalRootArgument_loss_above (ζ:ℂ) (s h:ℝ)
    (hs:0<s) (hζ:h<ζ.im) :
    2*Real.arctan (s/h)-Real.pi*‖ζ‖/s-2*Real.pi ≤
      horizontalRootArgument ζ h (-s)-horizontalRootArgument ζ h s := by
  have hlo: -Real.pi < horizontalRootArgument ζ h (-s):=Complex.neg_pi_lt_arg _
  have hhi:horizontalRootArgument ζ h s<0:=by
    apply Complex.arg_neg_iff.mpr
    simpa using sub_neg.mpr hζ
  have ha:2*Real.arctan (s/h)≤Real.pi:=by linarith [(Real.arctan_mem_Ioo (s/h)).2]
  have hc:0≤Real.pi*‖ζ‖/s:=by positivity
  linarith only [hlo,hhi,ha,hc]

theorem horizontalRootArgument_loss (ζ:ℂ) (s h:ℝ)
    (hs:0<s) (hh:0<h) (hζ:ζ.im≠h) :
    2*Real.arctan (s/h)-Real.pi*‖ζ‖/s-
      (if h<ζ.im then 2*Real.pi else 0) ≤
      horizontalRootArgument ζ h (-s)-horizontalRootArgument ζ h s := by
  split_ifs with habove
  · exact horizontalRootArgument_loss_above ζ s h hs habove
  · rw [sub_zero]
    exact horizontalRootArgument_loss_below ζ s h hs hh
      (lt_of_le_of_ne (le_of_not_gt habove) hζ)

end EHP
