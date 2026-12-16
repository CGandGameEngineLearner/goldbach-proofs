module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric Real
open scoped Topology ComplexConjugate

namespace EHP

theorem circleAverage_eq_on_annulus (f : ℂ → ℂ) (r R : ℝ)
    (hr : 0 < r) (hrR : r ≤ R)
    (hf : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, AnalyticAt ℂ f z) :
    circleAverage f 0 R = circleAverage f 0 r := by
  rw [circleAverage_eq_circleIntegral (hr.trans_le hrR).ne',
    circleAverage_eq_circleIntegral hr.ne']
  congr 1
  apply Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hr hrR (s := ∅) Set.countable_empty
  · exact fun z hz => (hf z hz).continuousAt.continuousWithinAt
  · intro z hz
    exact (hf z ⟨ball_subset_closedBall hz.1.1,
      fun h => hz.1.2 (ball_subset_closedBall h)⟩).differentiableAt

theorem norm_circleAverage_le_on_sphere (f : ℂ → ℂ) (R B : ℝ) (hR : 0 < R)
    (hf : ContinuousOn f (sphere 0 R)) (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖circleAverage f 0 R‖ ≤ B := by
  apply norm_circleAverage_le_circleAverage_norm.trans
  apply circleAverage_mono_on_of_le_circle
  · exact ContinuousOn.circleIntegrable hR.le hf.norm
  · simpa only [abs_of_pos hR] using hB

theorem circleAverage_annulus_bound (f : ℂ → ℂ) (R B : ℝ) (hR : 1 ≤ R)
    (hf : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 1, AnalyticAt ℂ f z)
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖circleAverage f 0 1‖ ≤ B := by
  rw [← circleAverage_eq_on_annulus f 1 R zero_lt_one hR hf]
  apply norm_circleAverage_le_on_sphere f R B (lt_of_lt_of_le zero_lt_one hR) _ hB
  intro z hz
  have hn : ‖z‖=R := mem_sphere_zero_iff_norm.mp hz
  apply (hf z ?_).continuousAt.continuousWithinAt
  constructor
  · exact mem_closedBall_zero_iff.mpr hn.le
  · simpa only [mem_ball_zero_iff,hn,not_lt] using hR

theorem analytic_conjugate_reflection (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (fun z => conj (f (conj z))) (ball (0 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  have hc : conj z ∈ ball (0 : ℂ) 1 := by simpa only [mem_ball_zero_iff,norm_conj] using hz
  have hd := (hf (conj z) hc).differentiableAt.conj_conj
  simpa only [conj_conj,Function.comp_apply] using! hd.differentiableWithinAt

end EHP
