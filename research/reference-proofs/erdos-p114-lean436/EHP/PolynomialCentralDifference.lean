module

public import EHP.PolynomialDerivativeEstimates

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set

namespace EHP

def polynomialCentralDifference (p:ℂ[X]) (η:ℝ) (z:ℂ) : ℂ :=
  (p.eval (z+(η:ℂ)*I)-p.eval (z-(η:ℂ)*I))/(2*(η:ℂ)*I)

theorem polynomial_taylor_error_bound (p:ℂ[X]) (R η C:ℝ) (hC:0≤C) (hη:0≤η)
    (hbound:∀ w:ℂ,‖w‖≤R→‖p.derivative.derivative.eval w‖≤C)
    (z w:ℂ) (hz:‖z‖+η≤R) (hw:‖w-z‖≤η) :
    ‖p.eval w-p.eval z-p.derivative.eval z*(w-z)‖≤C*η*‖w-z‖ := by
  let G:ℂ[X]:=p-Polynomial.C (p.derivative.eval z)*X
  have hzR:‖z‖≤R:=by linarith only [hz,hη]
  have hG:∀ v:ℂ,‖v-z‖≤η→‖G.derivative.eval v‖≤C*η:=by
    intro v hv
    have hvR:‖v‖≤R:=by have hh:=norm_le_norm_sub_add v z; linarith only [hh,hv,hz]
    have he:G.derivative.eval v=p.derivative.eval v-p.derivative.eval z:=by
      simp [G,derivative_sub]
    rw [he]
    have hh:=polynomial_lipschitz_on_disk p.derivative 0 R C
      (fun t ht => hbound t (by simpa only [sub_zero] using ht)) v z
      (by simpa only [sub_zero] using hvR) (by simpa only [sub_zero] using hzR)
    exact hh.trans (mul_le_mul_of_nonneg_left hv hC)
  have hh:=polynomial_lipschitz_on_disk G z η (C*η) hG w z hw (by simpa using hη)
  convert hh using 1
  congr 1
  simp only [G,eval_sub,eval_mul,eval_C,eval_X]
  ring

theorem polynomialCentralDifference_error (p:ℂ[X]) (R η C:ℝ) (hC:0≤C) (hη:0<η)
    (hbound:∀ w:ℂ,‖w‖≤R→‖p.derivative.derivative.eval w‖≤C)
    (z:ℂ) (hz:‖z‖+η≤R) :
    ‖polynomialCentralDifference p η z-p.derivative.eval z‖≤C*η := by
  have hηC:(η:ℂ)≠0:=by exact_mod_cast hη.ne'
  have hstep:‖(η:ℂ)*I‖=η:=by simp only [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hη]
  have hplus:=polynomial_taylor_error_bound p R η C hC hη.le hbound z (z+(η:ℂ)*I) hz
    (by simpa only [add_sub_cancel_left,hstep] using (le_refl η))
  have hminus:=polynomial_taylor_error_bound p R η C hC hη.le hbound z (z-(η:ℂ)*I) hz
    (by simpa only [sub_sub_cancel_left,norm_neg,hstep] using (le_refl η))
  simp only [add_sub_cancel_left,hstep] at hplus
  simp only [sub_sub_cancel_left,norm_neg,hstep] at hminus
  have he:polynomialCentralDifference p η z-p.derivative.eval z=
      ((p.eval (z+(η:ℂ)*I)-p.eval z-p.derivative.eval z*((η:ℂ)*I))-
       (p.eval (z-(η:ℂ)*I)-p.eval z+p.derivative.eval z*((η:ℂ)*I)))/(2*(η:ℂ)*I):=by
    unfold polynomialCentralDifference
    field_simp
    ring
  rw [he,norm_div]
  have hden:‖(2:ℂ)*(η:ℂ)*I‖=2*η:=by
    simp only [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hη]
    norm_num
  rw [hden]
  apply (div_le_iff₀ (by positivity:0<2*η)).mpr
  apply (norm_sub_le _ _).trans
  have hm:‖p.eval (z-(η:ℂ)*I)-p.eval z+p.derivative.eval z*((η:ℂ)*I)‖≤C*η*η:=by
    simpa only [mul_neg,sub_neg_eq_add] using hminus
  nlinarith only [hplus,hm]

theorem polynomial_derivative_bound_of_difference (p:ℂ[X]) (k:ℕ) (hk:0<k)
    (hdeg:p.derivative.natDegree≤k) (s η D:ℝ) (hs:0<s) (hη:0<η)
    (hηs:η≤s/(16*(k:ℝ)))
    (hbound:∀ z:ℂ,‖z‖≤s/2→‖polynomialCentralDifference p η z‖≤D)
    (z:ℂ) (hz:‖z‖≤s/2) : ‖p.derivative.eval z‖≤2*D := by
  obtain ⟨w,hw,hwmax⟩:=(isCompact_closedBall (0:ℂ) (s/2)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity)) p.derivative.continuous.norm.continuousOn
  have hws:‖w‖≤s/2:=by simpa only [mem_closedBall,dist_zero_right] using hw
  have hM:∀ v:ℂ,‖v‖≤s/2→‖p.derivative.eval v‖≤‖p.derivative.eval w‖:=by
    intro v hv
    exact hwmax (by simpa only [mem_closedBall,dist_zero_right] using hv)
  have hsecond:∀ v:ℂ,‖v‖≤s/2+η→‖p.derivative.derivative.eval v‖≤
      8*(k:ℝ)*‖p.derivative.eval w‖/s:=by
    intro v hv
    exact polynomial_derivative_near_small_disk p.derivative k hk hdeg s η _ hs hη.le hηs
      (norm_nonneg _) hM v hv
  have herr:=polynomialCentralDifference_error p (s/2+η) η
    (8*(k:ℝ)*‖p.derivative.eval w‖/s) (by positivity) hη hsecond w (by linarith only [hws])
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hη':η*(16*(k:ℝ))≤s:=(le_div_iff₀ (by positivity)).mp hηs
  have herror:(8*(k:ℝ)*‖p.derivative.eval w‖/s)*η≤‖p.derivative.eval w‖/2:=by
    apply (mul_le_mul_iff_right₀ hs).mp
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hη' (norm_nonneg (p.derivative.eval w))]
  have htri:=norm_le_norm_sub_add (p.derivative.eval w) (polynomialCentralDifference p η w)
  rw [norm_sub_rev] at htri
  have hD:=hbound w hws
  have hMw:‖p.derivative.eval w‖≤2*D:=by linarith only [htri,herr,herror,hD]
  exact (hM z hz).trans hMw

end EHP
