import Conjectures.EdgePublic.FerroPressureDifferentiability.Support

noncomputable section
namespace FTOD.Press
open Filter
open scoped Topology

/-- A symmetric change of temperature at fixed positive field. Only even
side lengths are needed. -/
def PulseControl (β C : ℝ) : Prop :=
  ∀ (l : ℕ), Even (l+3) → ∀ t α x : ℝ, 0 < t → t ≤ α → α ≤ 1/1000 →
    0 < x → x ≤ 1/2000 →
    Real.log (part l (β + t*α^2*x/3) t) + Real.log (part l (β - t*α^2*x/3) t) -
      2 * Real.log (part l β t) ≤ 2 * (C*(α+x^2)*t*α^2) * V l

variable {β C : ℝ}

private lemma pass_even (hb : 0 < β) (H : PulseControl β C) {t α x : ℝ}
    (ht : 0 < t) (hta : t ≤ α) (ha : α ≤ 1/1000)
    (hx : 0 < x) (hxr : x ≤ 1/2000) (hs : 0 < β - t*α^2*x/3) :
    limit (β + t*α^2*x/3) t + limit (β - t*α^2*x/3) t -
      2 * limit β t ≤ 2 * (C*(α+x^2)*t*α^2) := by
  let L (n : ℕ) := 2*n+1
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  have hp : 0 < β+t*α^2*x/3 := by positivity
  apply le_of_tendsto ((((value_limit hp t).add (value_limit hs t)).sub
    ((value_limit hb t).const_mul 2)).comp hL)
  refine Eventually.of_forall fun n => ?_
  change value _ _ (L n) + value _ _ _ - 2*value _ _ _ ≤ _
  unfold value
  rw [← mul_div_assoc,← add_div,← sub_div,div_le_iff₀ (volume_pos _)]
  exact H (L n) ⟨n+2, by unfold L;omega⟩ t α x ht hta ha hx hxr

private lemma log_increment (hb : 0 < β) (c : ℝ) :
    Tendsto (fun t => (Real.log (β + c*t) - Real.log β)/t) (𝓝[>] (0:ℝ)) (𝓝 (c/β)) := by
  have hf : HasDerivAt (fun t : ℝ => Real.log (β+c*t)) (c/β) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul c |>.const_add β).log
      (by simpa using hb.ne')
  have h := hf.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (a:=0))
  simpa only [zero_add,mul_zero,add_zero,smul_eq_mul,div_eq_inv_mul] using h

private lemma side_support (hb : 0 < β) (H : PulseControl β C) {α x : ℝ}
    (ha : 0 < α) (ha' : α ≤ 1/1000) (hx : 0 < x) (hxr : x ≤ 1/2000) :
    (rightSlope (Real.log β) - leftSlope (Real.log β)) * x ≤ 6*C*(α+x^2)*β := by
  let c := α^2*x/3
  have hc : 0 < c := by unfold c; positivity
  let r := rightSlope (Real.log β)
  let d := leftSlope (Real.log β)
  have hr : Line (Real.log β) r := lines _ _ (slope_order _) le_rfl
  have hd : Line (Real.log β) d := lines _ _ le_rfl (slope_order _)
  have hlim : r*(c/β) + d*(-c/β) + 2*moment β - 2*moment β ≤
      2 * (C*(α+x^2)*α^2) := by
    apply le_of_tendsto (((((log_increment hb c).const_mul r).add
      ((log_increment hb (-c)).const_mul d)).add_const (2*moment β)).sub
        ((field_limit hb).const_mul 2))
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds ha),
      nhdsWithin_le_nhds (gt_mem_nhds (div_pos hb hc))] with t ht ht' ht''
    have ht0 : 0 < t := ht
    have hl : 0 < β - t*α^2*x/3 := by
      have := (lt_div_iff₀ hc).mp (show t < β / c from ht'')
      unfold c at this
      linarith
    have hp := pass_even hb H ht0 (show t < α from ht').le ha' hx hxr hl
    have hi := line_field hr (Real.log (β+c*t)) ht0
    have hj := line_field hd (Real.log (β+ -c*t)) ht0
    have h1 : β+c*t = β+t*α^2*x/3 := by unfold c;ring
    have h2 : β+ -c*t = β-t*α^2*x/3 := by unfold c;ring
    rw [curve,Real.exp_log hb,Real.exp_log (by positivity : 0 < β+c*t),h1] at hi
    rw [curve,Real.exp_log hb,Real.exp_log (h2.symm ▸ hl : 0 < β+ -c*t),h2] at hj
    rw [h1,h2]
    apply le_of_mul_le_mul_right _ ht0
    field_simp at hi hj hp ⊢
    linarith only [hi,hj,hp]
  change (r-d)*x ≤ _
  have aux := mul_le_mul_of_nonneg_right hlim hb.le
  unfold c at aux
  field_simp at aux
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  linarith only [aux]

theorem gap_zero (hb : 0 < β) (H : PulseControl β C) :
    rightSlope (Real.log β) = leftSlope (Real.log β) := by
  apply le_antisymm _ (slope_order _)
  apply sub_nonpos.mp
  have ht : Tendsto (fun x : ℝ => 12*C*β*x) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun y => y) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h0.const_mul (12*C*β)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2000 by norm_num))] with x hx hx'
  have hp : 0 < x := hx
  have hs : x ≤ 1/2000 := (show x < 1/2000 from hx').le
  have h := side_support hb H (pow_pos hp 2) (by nlinarith : x^2 ≤ 1/1000) hp hs
  exact le_of_mul_le_mul_right (by linarith only [h]) hp

theorem differentiable (hb : 0 < β) (H : PulseControl β C) :
    DifferentiableAt ℝ (fun b => limit b 0) β := by
  have hr : HasDerivWithinAt curve (rightSlope (Real.log β)) (Set.Ioi (Real.log β))
      (Real.log β) := curve_convex.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have hl : HasDerivWithinAt curve (leftSlope (Real.log β)) (Set.Iio (Real.log β))
      (Real.log β) := curve_convex.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
  rw [gap_zero hb H] at hr
  have hg := hl.Iic_of_Iio.union hr.Ici_of_Ioi
  rw [Set.Iic_union_Ici] at hg
  have h := (hg.hasDerivAt univ_mem).differentiableAt.comp β
    (Real.differentiableAt_log hb.ne')
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hb] with b hb'
  simp only [Function.comp_apply,curve,Real.exp_log hb']

end FTOD.Press
