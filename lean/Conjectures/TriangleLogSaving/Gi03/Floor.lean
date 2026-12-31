import Conjectures.TriangleLogSaving.Gi03.FloorPrime

noncomputable section
namespace GIB
open MeasureTheory

-- Pair opposite points of each interval before estimating the logarithms.
private theorem ker_bounds {a b x : ℝ} (ha : 1/3 ≤ a) (hb : b ≤ 1/2)
    (hx : x ∈ Set.Icc a b) :
    Real.log ((3-4*a)*(3-4*b)) / (b*(1-b)) ≤ ker x + ker (a+b-x) ∧
    ker x + ker (a+b-x) ≤ (2 * Real.log (3-2*(a+b))) / (a*(1-a)) := by
  obtain ⟨hax,hxb⟩ := hx
  have hpa : 0 < a*(1-a) := mul_pos (by linarith) (by linarith)
  have hpb : 0 < b*(1-b) := mul_pos (by linarith) (by linarith)
  have den (t : ℝ) (ht : t ∈ Set.Icc a b) :
      Real.log (3-4*t) / (b*(1-b)) ≤ ker t ∧ ker t ≤ Real.log (3-4*t) / (a*(1-a)) := by
    obtain ⟨hat,htb⟩ := ht
    have hp := Real.log_nonneg (show 1 ≤ 3-4*t by linarith)
    have hlo : a*(1-a) ≤ t*(1-t) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hat) (show 0 ≤ 1-t-a by linarith)]
    have hhi : t*(1-t) ≤ b*(1-b) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr htb) (show 0 ≤ 1-b-t by linarith)]
    exact ⟨div_le_div_of_nonneg_left hp (hpa.trans_le hlo) hhi,
      div_le_div_of_nonneg_left hp hpa hlo⟩
  obtain ⟨hx₁,hx₂⟩ := den x ⟨hax,hxb⟩
  obtain ⟨hy₁,hy₂⟩ := den (a+b-x) ⟨by linarith,by linarith⟩
  have hp : 0 < 3-4*x := by linarith
  have hq : 0 < 3-4*(a+b-x) := by linarith
  constructor
  · refine le_trans ?_ (add_le_add hx₁ hy₁)
    rw [← add_div, ← Real.log_mul hp.ne' hq.ne']
    refine div_le_div_of_nonneg_right (Real.log_le_log
      (mul_pos (by linarith) (by linarith)) ?_) hpb.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hxb)]
  · refine (add_le_add hx₂ hy₂).trans ?_
    rw [← add_div, ← Real.log_mul hp.ne' hq.ne',
      show 2 * Real.log (3-2*(a+b)) = Real.log ((3-2*(a+b))^2) by
        rw [Real.log_pow, Nat.cast_ofNat]]
    refine div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hp hq) ?_) hpa.le
    nlinarith only [sq_nonneg (2*x-a-b)]

private theorem ker_int_bounds {a b : ℝ} (ha : 1/3 ≤ a) (hb : b ≤ 1/2) (hab : a ≤ b) :
    (b-a)*(Real.log ((3-4*a)*(3-4*b)) / (b*(1-b))) ≤
        2 * (∫ x in a..b, ker x) ∧
    2 * (∫ x in a..b, ker x) ≤ (b-a)*((2 * Real.log (3-2*(a+b))) / (a*(1-a))) := by
  have hf : IntervalIntegrable ker volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    have hc : ContinuousOn (fun x : ℝ => 3 - 4*x) (Set.Icc a b) := by fun_prop
    have hn : ContinuousOn (fun x : ℝ => Real.log (3-4*x)) (Set.Icc a b) := by
      apply hc.log
      intro x hx
      obtain ⟨_,hu⟩ := hx
      exact (show 0 < 3-4*x by linarith).ne'
    have hd : ContinuousOn (fun x : ℝ => x*(1-x)) (Set.Icc a b) := by fun_prop
    refine hn.div hd ?_
    intro x hx
    obtain ⟨hl,hu⟩ := hx
    exact (mul_pos (by linarith : 0 < x) (by linarith : 0 < 1-x)).ne'
  have hg : IntervalIntegrable (fun x => ker (a+b-x)) volume a b := by
    simpa only [add_sub_cancel_left,add_sub_cancel_right] using
      (hf.comp_sub_left (a+b)).symm
  have he : 2 * (∫ x in a..b, ker x) = ∫ x in a..b, ker x + ker (a+b-x) := by
    rw [intervalIntegral.integral_add hf hg, intervalIntegral.integral_comp_sub_left,
      show a+b-b = a by ring, show a+b-a = b by ring, two_mul]
  rw [he]
  constructor
  · have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hf.add hg) (fun x hx => (ker_bounds ha hb hx).1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  · have h := intervalIntegral.integral_mono_on hab (hf.add hg)
      intervalIntegrable_const (fun x hx => (ker_bounds ha hb hx).2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

private theorem early_bounds :
    (5/36) * Real.log (7/3) ≤ cD ∧ cD ≤ (3/10) * Real.log (23/15) := by
  have h := ker_int_bounds (a := 1/3) (b := 2/5) le_rfl (by norm_num) (by norm_num)
  norm_num at h
  unfold cD
  constructor <;> linarith only [h.1,h.2]

private theorem late_bound :
    cU ≤ Real.log (3/2) + (5/12) * Real.log (6/5) := by
  have h := (ker_int_bounds (a := 2/5) (b := 1/2) (by norm_num) le_rfl (by norm_num)).2
  norm_num at h
  unfold cU
  linarith only [h]

private theorem log_margin_one :
    0 < 72 * Real.log (4/3) + 10 * Real.log (7/3) -
      (60 * Real.log (3/2) + 25 * Real.log (6/5)) := by
  have h : 0 < Real.log (((4/3)^72*(7/3)^10)/((3/2)^60*(6/5)^25)) :=
    Real.log_pos (by norm_num)
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

private theorem log_margin_two :
    0 < 80 * Real.log (4/3) - 51 * Real.log (23/15) := by
  have h : 0 < Real.log ((4/3)^80 / (23/15)^51) :=
    Real.log_pos (by norm_num)
  rw [Real.log_div (by positivity) (by positivity)] at h
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

theorem pos_bound : PosBound := by
  obtain ⟨hd₁,hd₂⟩ := early_bounds
  have hd : 0 < cD := (mul_pos (by norm_num) (Real.log_pos (by norm_num))).trans_le hd₁
  refine ⟨add_pos (Real.log_pos (by norm_num)) hd,?_,?_⟩
  · unfold cE
    linarith only [hd₁, late_bound, log_margin_one]
  · unfold cE
    linarith only [hd₂, log_margin_two]

end GIB
end
