import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenTranslate

noncomputable section
namespace GLim.Tri
open Topology
open scoped Real

private def arg (u v : ℝ) := (u:ℂ)+(v:ℂ)*τ

private def state (u v : ℝ) :=
  ‖jacobiTheta₂ (arg u v) τ‖ * Real.exp (-π*b*v^2)

private lemma jacobi_diff : Differentiable ℂ (fun z => jacobiTheta₂ z τ) :=
  fun z => differentiableAt_jacobiTheta₂_fst z τ_im_pos

private lemma theta_ne : jacobiTheta₂ 0 τ ≠ 0 := by
  rw [← jacobiTheta_eq_jacobiTheta₂]
  have hb : 2/3 < b := by
    unfold b
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg (3:ℝ)]
  have hπ : 2 < π*b := by
    nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_three) bPositive]
  have he : Real.exp (-π*b) < 1/3 := by
    rw [neg_mul,Real.exp_neg,← one_div,one_div_lt_one_div (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (π*b)]
  have hn := norm_jacobiTheta_sub_one_le τ_im_pos
  rw [τ_im] at hn
  have hs : 2/(1-Real.exp (-π*b))*Real.exp (-π*b) < 1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith)]
    linarith
  intro h
  rw [h,zero_sub,norm_neg,norm_one] at hn
  linarith

private lemma first_period (v : ℝ) : Function.Periodic (fun u => state u v) 1 := by
  intro u
  have he : arg (u+1) v = arg u v + 1 := by unfold arg; push_cast; ring
  simp only [state,he,jacobiTheta₂_add_left]

private lemma second_period (u : ℝ) : Function.Periodic (state u) 1 := by
  intro v
  have he : arg u (v+1) = arg u v + τ := by unfold arg; push_cast; ring
  have ht : (-(π:ℂ)*Complex.I*(τ+2*arg u v)).re = π*(b+2*v*b) := by
    simp [arg,Complex.mul_re,Complex.mul_im,τ_im]
    ring
  rw [state,state,he,jacobiTheta₂_add_left',norm_mul,Complex.norm_exp,ht]
  rw [mul_right_comm,← Real.exp_add, mul_comm _ ‖jacobiTheta₂ (arg u v) τ‖]
  congr 2
  ring

private lemma second_lift : Function.Periodic (fun v => (first_period v).lift) 1 := by
  intro v
  funext x
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact second_period u v

private def descend (q : UnitAddCircle × UnitAddCircle) := second_lift.lift q.2 q.1

private lemma state_cont : Continuous (fun p : ℝ × ℝ => state p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ => arg p.1 p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have he : Continuous (fun p : ℝ × ℝ => Real.exp (-π*b*p.2^2)) := by fun_prop
  exact (jacobi_diff.continuous.comp hc).norm.mul he

private lemma descend_raw : descend ∘ Prod.map (fun x : ℝ => (x:UnitAddCircle))
      (fun y : ℝ => (y:UnitAddCircle)) = (fun p : ℝ × ℝ => state p.1 p.2) :=
  funext fun _ => rfl

private lemma descend_cont : Continuous descend := by
  have h : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  rw [← (h.prodMap h).continuous_comp_iff,descend_raw]
  exact state_cont

private def amplitude (x : UnitAddTorus (Fin 2)) := descend (x 0,x 1)

private lemma amplitude_cont : Continuous amplitude :=
  descend_cont.comp ((continuous_apply 0).prodMk (continuous_apply 1))

private lemma amplitude_pos : 0 < amplitude 0 := by
  change 0 < descend ((0:UnitAddCircle),(0:UnitAddCircle))
  rw [← AddCircle.coe_zero (1:ℝ)]
  change 0 < state 0 0
  simpa [state,arg] using norm_pos_iff.mpr theta_ne

private lemma translated (x : UnitAddTorus (Fin 2)) {u v : ℝ}
    (hu : (u : UnitAddCircle) = x 0) (hv : (v : UnitAddCircle) = x 1) (z : ℂ) :
    amplitude (x + translate z) = state (u+(z.re-z.im/(2*b))/d) (v+z.im/(b*d)) := by
  change descend (x 0 + (((z.re-z.im/(2*b))/d : ℝ) : UnitAddCircle),
    x 1 + ((z.im/(b*d) : ℝ) : UnitAddCircle)) = _
  rw [← hu,← hv,← AddCircle.coe_add,← AddCircle.coe_add]
  rfl

private lemma arg_translate (u v : ℝ) (z : ℂ) :
    arg (u+(z.re-z.im/(2*b))/d) (v+z.im/(b*d)) = arg u v + z/(d:ℂ) := by
  have hb := bPositive
  have hd := d_pos
  have ht : τ.re = 1/2 := by simp [τ]
  apply Complex.ext
  · simp only [arg,Complex.add_re,Complex.ofReal_re,Complex.mul_re,ht,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.div_ofReal_re]
    field_simp
    ring
  · simp only [arg,Complex.add_im,Complex.ofReal_im,Complex.mul_im,τ_im,
      Complex.ofReal_re,zero_mul,add_zero,zero_add,Complex.div_ofReal_im]
    field_simp

private def adjust (v : ℝ) (z : ℂ) :=
  ((1/2:ℝ):ℂ)*z*z + ((2*b*d*v:ℝ):ℂ)*Complex.I*z - ((π*b*v^2:ℝ):ℂ)

private lemma adjust_re (v : ℝ) (z : ℂ) :
    (adjust v z).re + -‖z‖^2/2 = -π*b*(v+z.im/(b*d))^2 := by
  have hb := bPositive
  have hd := d_pos
  have hπ : π = d^2*b := by rw [d_sq,div_mul_cancel₀ _ hb.ne']
  simp only [adjust,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sq_norm,Complex.normSq_apply]
  rw [hπ]
  field_simp
  ring

theorem theta_state : ∃ V : UnitAddTorus (Fin 2) → ℝ, Continuous V ∧ (∃ x, 0 < V x) ∧
    ∀ x, ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z, ‖F z‖ * Real.exp (-‖z‖^2/2) = V (x + translate z) := by
  refine ⟨amplitude,amplitude_cont,⟨0,amplitude_pos⟩,fun x => ?_⟩
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (x 1)
  refine ⟨fun z => jacobiTheta₂ (arg u v + z/(d:ℂ)) τ * Complex.exp (adjust v z),?_,?_⟩
  · have h : Differentiable ℂ (fun z : ℂ => arg u v + z/(d:ℂ)) := by fun_prop
    exact (jacobi_diff.comp h).mul (by unfold adjust; fun_prop)
  intro z
  rw [translated x hu hv,state,arg_translate,norm_mul,Complex.norm_exp,mul_assoc,
    ← Real.exp_add,adjust_re]

end GLim.Tri
end
