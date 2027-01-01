import Mathlib

noncomputable section
namespace GLim.Perturbation
open MeasureTheory Metric Real Set MeromorphicOn

variable {f : ℂ → ℂ} {r t : ℝ}

theorem jensen (hf : Differentiable ℂ f) (hr : 0 < r) (h0 : f 0 ≠ 0) :
    Real.log ‖f 0‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) 0 r := by
  have ha : AnalyticOnNhd ℂ f (closedBall 0 |r|) := fun z _ => hf.analyticAt z
  rw [ha.circleAverage_log_norm h0]
  refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
  by_cases hu : u ∈ closedBall (0:ℂ) |r|
  · refine mul_nonneg (mod_cast ha.divisor_nonneg ..) ?_
    by_cases hz : u = 0
    · simp [hz]
    have hp : 0 < ‖(0:ℂ)-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
    rw [← div_eq_mul_inv]
    apply Real.log_nonneg
    rw [one_le_div hp]
    simpa [mem_closedBall,dist_eq_norm',abs_of_pos hr] using hu
  rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  simp

theorem jensen_clamp (hf : Differentiable ℂ f) (hr : 0 < r) (ht : 0 < t) :
    Real.log (max t ‖f 0‖) ≤
    Real.circleAverage (fun z => Real.log (max t (‖f z‖*Real.exp (-‖z‖^2/2)))) 0 r + r^2/2 := by
  let L (z : ℂ) := Real.log (max t (‖f z‖*Real.exp (-‖z‖^2/2)))
  have hc : Continuous L := by
    unfold L
    apply Continuous.log _ (fun _ => (lt_max_of_lt_left ht).ne')
    have := hf.continuous
    fun_prop
  have hi : CircleIntegrable L 0 r := hc.continuousOn.circleIntegrable'
  have hl (z : ℂ) : Real.log t ≤ L z := Real.log_le_log ht (le_max_left _ _)
  change _ ≤ circleAverage L 0 r + r^2/2
  rcases le_total ‖f 0‖ t with h|h
  · rw [max_eq_left h]
    have hh := circleAverage_mono (circleIntegrable_const (Real.log t) 0 r) hi (fun z _ => hl z)
    rw [circleAverage_const] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  rw [max_eq_right h]
  let g (z : ℂ) := f z / (t:ℂ)
  have hd : Differentiable ℂ g := by unfold g; fun_prop
  have ha : AnalyticOnNhd ℂ g (sphere 0 |r|) := fun z _ => hd.analyticAt z
  have hgt : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hg₀ : 0 < ‖f 0‖ := ht.trans_le h
  have hj := jensen hd hr (div_ne_zero (norm_pos_iff.mp hg₀) hgt)
  have hg (z : ℂ) (hz : 0 < ‖f z‖) : Real.log ‖g z‖ = Real.log ‖f z‖ - Real.log t := by
    unfold g
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,Real.log_div hz.ne' ht.ne']
  have hm (z : ℂ) (hz : z ∈ sphere (0:ℂ) |r|) :
      Real.log ‖g z‖ ≤ L z + (r^2/2-Real.log t) := by
    rcases eq_zero_or_norm_pos (f z) with he|he
    · simp only [g,he,zero_div,norm_zero,Real.log_zero]
      linarith [hl z,sq_nonneg r]
    rw [hg z he]
    have hh : Real.log (‖f z‖*Real.exp (-‖z‖^2/2)) ≤ L z :=
      Real.log_le_log (by positivity) (le_max_right _ _)
    rw [Real.log_mul he.ne' (Real.exp_pos _).ne',Real.log_exp,
      mem_sphere_zero_iff_norm.mp hz,abs_of_pos hr] at hh
    linarith
  have hc' := circleIntegrable_const (r^2/2-Real.log t) 0 r
  have hu : circleAverage (fun z => Real.log ‖g z‖) 0 r ≤
      circleAverage (fun z => L z + (r^2/2-Real.log t)) 0 r :=
    circleAverage_mono ha.meromorphicOn.circleIntegrable_log_norm (hi.add hc') hm
  rw [circleAverage_fun_add hi hc',circleAverage_const] at hu
  rw [hg 0 hg₀] at hj
  linarith

end GLim.Perturbation
end
