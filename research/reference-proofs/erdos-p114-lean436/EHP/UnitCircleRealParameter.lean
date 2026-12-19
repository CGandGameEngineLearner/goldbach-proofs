module

public import EHP.RealCurveIntegral
public import EHP.UnitCircleArcGeometry

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Set Metric
open scoped ENNReal NNReal Topology

namespace EHP

def unitCircleRealParameter (q z : ℂ) : ℂ := (q-z)/(1-q*z)

theorem unitCircleRealParameter_real_no_pole (q : ℂ) (hq : q.im≠0) (t : ℝ) :
    1-q*(t:ℂ)≠0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [sub_im,one_im,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,zero_im] at hi
  have ht : t=0 := (mul_eq_zero.mp (show q.im*t=0 by linarith)).resolve_left hq
  simp [ht] at h

theorem nonreal_sq_ne_one (q : ℂ) (hq : q.im≠0) : q^2≠1 := by
  intro h
  have hh : q^2=(1:ℂ)^2 := by simpa using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h <;> simp [h] at hq

theorem unitCircleRealParameter_inverse (q z : ℂ) (hq : q^2≠1)
    (hz : 1-q*z≠0) :
    unitCircleRealParameter q (unitCircleRealParameter q z)=z := by
  have hnum : 1-q^2≠0 := sub_ne_zero.mpr (Ne.symm hq)
  have hden : 1-q*((q-z)/(1-q*z))=(1-q^2)/(1-q*z) := by field_simp; ring
  unfold unitCircleRealParameter
  rw [hden]
  field_simp
  ring

theorem unitCircleRealParameter_injOn (q : ℂ) (hq : q^2≠1) :
    InjOn (unitCircleRealParameter q) {z : ℂ | 1-q*z≠0} := by
  intro z hz w hw he
  have hh := congrArg (unitCircleRealParameter q) he
  simpa only [unitCircleRealParameter_inverse q z hq hz,
    unitCircleRealParameter_inverse q w hq hw] using hh

theorem unitCircleRealParameter_hasDerivAt (q z : ℂ) (hz : 1-q*z≠0) :
    HasDerivAt (unitCircleRealParameter q)
      ((q^2-1)/(1-q*z)^2) z := by
  have hh := ((hasDerivAt_const z q).sub (hasDerivAt_id z)).div
    ((hasDerivAt_const z 1).sub ((hasDerivAt_id z).const_mul q)) hz
  simp only [Pi.sub_apply,id_eq,zero_sub,mul_one] at hh
  convert hh using 1 <;> first | rfl | ring

theorem unitCircleRealParameter_norm (q : ℂ) (hq : ‖q‖=1) (hqi : q.im≠0) (t : ℝ) :
    ‖unitCircleRealParameter q t‖=1 := by
  have hq2 := unit_norm_coordinates q hq
  have he : ‖q-(t:ℂ)‖=‖1-q*(t:ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,mul_re,mul_im,
      ofReal_re,ofReal_im,one_re,one_im,mul_zero,sub_zero,zero_add]
    linear_combination (1-t^2)*hq2
  rw [unitCircleRealParameter,norm_div,he]
  exact div_self (norm_ne_zero_iff.mpr (unitCircleRealParameter_real_no_pole q hqi t))

theorem unitCircleRealParameter_real_of_unit (q w : ℂ) (hq : ‖q‖=1) (hw : ‖w‖=1) :
    (unitCircleRealParameter q w).im=0 := by
  have hq2 := unit_norm_coordinates q hq
  have hw2 := unit_norm_coordinates w hw
  unfold unitCircleRealParameter
  rw [div_im,←sub_div]
  apply div_eq_zero_iff.mpr
  left
  simp only [sub_re,sub_im,mul_re,mul_im,one_re,one_im]
  linear_combination -q.im*hw2+w.im*hq2

/-- The real parameter covers the entire unit circle except one point. -/
theorem unitCircleRealParameter_range (q : ℂ) (hq : ‖q‖=1) (hqi : q.im≠0) :
    (unitCircleRealParameter q '' range Complex.ofReal) ∪ {q⁻¹}=sphere (0:ℂ) 1 := by
  have hq0 : q≠0 := norm_pos_iff.mp (by rw [hq]; norm_num)
  ext w
  constructor
  · rintro (⟨z,⟨t,rfl⟩,rfl⟩|hw)
    · simpa only [mem_sphere,dist_zero_right] using unitCircleRealParameter_norm q hq hqi t
    · rw [mem_singleton_iff] at hw
      simp [hw,hq]
  · intro hw
    have hwn : ‖w‖=1 := by simpa only [mem_sphere,dist_zero_right] using hw
    by_cases hend : w=q⁻¹
    · exact Or.inr hend
    have hpole : 1-q*w≠0 := by
      intro he
      apply hend
      apply (mul_left_cancel₀ hq0)
      rw [mul_inv_cancel₀ hq0]
      exact (sub_eq_zero.mp he).symm
    left
    refine ⟨unitCircleRealParameter q w,?_,unitCircleRealParameter_inverse q w
      (nonreal_sq_ne_one q hqi) hpole⟩
    refine ⟨(unitCircleRealParameter q w).re,?_⟩
    apply Complex.ext
    · simp
    · simpa only [ofReal_im] using (unitCircleRealParameter_real_of_unit q w hq hwn).symm

theorem length_eq_real_circle_parameter_integral (p : ℂ[X]) (hn : 0<p.natDegree)
    (q : ℂ) (hq : ‖q‖=1) (hqi : q.im≠0) :
    length p=∫⁻ t : ℝ,
      ENNReal.ofReal (‖q^2-1‖/‖1-q*(t:ℂ)‖^2)*
        inverseSpeed p (unitCircleRealParameter q t) := by
  let f := unitCircleRealParameter q
  let df : ℂ → ℂ := fun z => (q^2-1)/(1-q*z)^2
  have hpole (t : ℝ) := unitCircleRealParameter_real_no_pole q hqi t
  have hdf (t : ℝ) : df t≠0 :=
    div_ne_zero (sub_ne_zero.mpr (nonreal_sq_ne_one q hqi)) (pow_ne_zero 2 (hpole t))
  have hder (t : ℝ) : HasStrictDerivAt f (df t) (t:ℂ) := by
    have ha : AnalyticAt ℂ f (t:ℂ) :=
      (analyticAt_const.sub analyticAt_id).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (hpole t)
    convert ha.hasStrictDerivAt using 1
    exact (unitCircleRealParameter_hasDerivAt q t (hpole t)).deriv.symm
  have hi : InjOn f (range Complex.ofReal) :=
    (unitCircleRealParameter_injOn q (nonreal_sq_ne_one q hqi)).mono (by
      rintro z ⟨t,rfl⟩; exact hpole t)
  have hdc : ContinuousOn df (range Complex.ofReal) := by
    apply continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
    rintro z ⟨t,rfl⟩
    exact pow_ne_zero 2 (hpole t)
  have he := inverse_real_curve_length p hn f df
    (by change Measurable (fun z : ℂ => (q-z)/(1-q*z)); fun_prop) hi hder hdf hdc
  have hlen : length p=μH[1] (p.eval ⁻¹' (f '' range Complex.ofReal)) := by
    let : NullSingletonClass (μH[1] : Measure ℂ) :=
      Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
    have hz : μH[1] (p.eval ⁻¹' {q⁻¹})=0 := (fiber_finite p hn _).measure_zero _
    rw [length,lemniscate_eq_preimage_sphere,←unitCircleRealParameter_range q hq hqi,
      preimage_union]
    apply le_antisymm
    · exact (measure_union_le _ _).trans_eq (by rw [hz,add_zero])
    · exact measure_mono subset_union_left
  rw [hlen,he]
  apply lintegral_congr
  intro t
  simp only [df,f,norm_div,norm_pow]

end EHP
