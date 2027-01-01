import Conjectures.EdgePublic.FerroPressureDifferentiability.ScalarPoisson

noncomputable section
namespace FTOD.Press
open Finset Metric Real InnerProductSpace

namespace Disc

variable {R x : ℝ}

private lemma log_line {T u : ℝ} (hT : 0 < T) (hu : 0 < u) (a : ℝ) :
    (2*T)*Real.log u + (T*(1-a-Real.log T)) ≤ Real.exp (-a)*u^2 := by
  have h := Real.log_le_sub_one_of_pos
    (div_pos (mul_pos (Real.exp_pos (-a)) (sq_pos_of_pos hu)) hT)
  rw [Real.log_div (by positivity) hT.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp, Nat.cast_ofNat] at h
  have he := (le_div_iff₀ hT).mp (le_sub_iff_add_le.mp h)
  linarith only [he]

private theorem line_avg (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R/2)
    {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F (closedBall 0 R))
    (hn : ∀ z ∈ closedBall (0:ℂ) R, F z ≠ 0) {T : ℝ} (hT : 0 < T) (b : ℝ) :
    (2*T)*((Real.log ‖F x‖ + Real.log ‖F (-(x:ℂ))‖)/2 -
      (1-gap R x)*Real.log ‖F 0‖) + (T*(1-b-Real.log T))*gap R x ≤
    Real.exp (-b) * circleAverage (fun z => kernel R x z * ‖F z‖^2) 0 R := by
  have hg : HarmonicOnNhd (fun z => Real.log ‖F z‖) (closedBall 0 R) :=
    fun z hz => (ha z hz).harmonicAt_log_norm (hn z hz)
  have hk := cont hR hx hr
  have hl := hg.continuousOn.mono sphere_subset_closedBall
  have hf := ha.continuousOn.mono sphere_subset_closedBall
  let a := T*(1-b-Real.log T)
  have hi : CircleIntegrable (fun z => (2*T)*(kernel R x z*Real.log ‖F z‖)) 0 R :=
    (continuousOn_const.fun_mul (hk.fun_mul hl)).circleIntegrable hR.le
  have hj : CircleIntegrable (fun z => a*kernel R x z) 0 R :=
    (continuousOn_const.fun_mul hk).circleIntegrable hR.le
  have hq : CircleIntegrable (fun z => Real.exp (-b)*(kernel R x z*‖F z‖^2)) 0 R :=
    (continuousOn_const.fun_mul (hk.fun_mul (hf.norm.pow 2))).circleIntegrable hR.le
  have hm := Real.circleAverage_mono (hi.add hj) hq (fun z hz => by
    rw [abs_of_pos hR] at hz
    have hp := norm_pos_iff.mpr (hn z (sphere_subset_closedBall hz))
    have ht := mul_le_mul_of_nonneg_left (log_line hT hp b) (nonneg hR hx hr hz)
    simp only [Pi.add_apply,a]
    linarith only [ht])
  rw [circleAverage_add hi hj, av_smul, av_smul, av_smul, average hR hx hr hg, mass hR hx hr] at hm
  exact hm

theorem line (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R/2)
    {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F (closedBall 0 R))
    (hn : ∀ z ∈ closedBall (0:ℂ) R, F z ≠ 0) (a b : ℝ) :
    ‖F x * F (-(x:ℂ))‖ * Real.exp (-((1-gap R x)*a+gap R x*b)) ≤
    (1-gap R x) * (Real.exp (-a)*‖F 0‖^2) +
      Real.exp (-b) * circleAverage (fun z => kernel R x z * ‖F z‖^2) 0 R := by
  let T := ‖F x * F (-(x:ℂ))‖ * Real.exp (-((1-gap R x)*a+gap R x*b))
  obtain ⟨hp,hm⟩ := inside hR hx hr
  have hp' := norm_pos_iff.mpr (hn x (ball_subset_closedBall hp))
  have hm' := norm_pos_iff.mpr (hn _ (ball_subset_closedBall hm))
  have h0 := norm_pos_iff.mpr (hn 0 (mem_closedBall_self hR.le))
  have hT : 0 < T := by unfold T; rw [norm_mul]; positivity
  have he : Real.log T = Real.log ‖F x‖ + Real.log ‖F (-(x:ℂ))‖ -
      ((1-gap R x)*a+gap R x*b) := by
    unfold T
    rw [norm_mul,Real.log_mul (by positivity) (by positivity),Real.log_mul hp'.ne' hm'.ne',
      Real.log_exp]; ring
  have hi := line_avg hR hx hr ha hn hT b
  have hj := mul_le_mul_of_nonneg_left (log_line hT h0 a) (sub_nonneg.mpr (small hR hx hr))
  rw [he] at hi hj
  change T ≤ _
  linarith only [hi,hj]

end Disc

open Disc

theorem signed_pair {ι : Type} (S : Finset ι) (w : ι → ℝ) (F : ι → ℂ → ℂ)
    {R x a b : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R/2)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (ha : ∀ i ∈ S, AnalyticOnNhd ℂ (F i) (closedBall 0 R))
    (hne : ∀ i ∈ S, ∀ z ∈ closedBall (0:ℂ) R, F i z ≠ 0)
    (h0 : ∑ i ∈ S, w i*‖F i 0‖^2 ≤ Real.exp a)
    (h1 : ∀ z ∈ sphere (0:ℂ) R, ∑ i ∈ S, w i*‖F i z‖^2 ≤ Real.exp b) :
    ‖∑ i ∈ S, (w i:ℂ)*(F i x * F i (-(x:ℂ)))‖ ≤
      Real.exp ((1-2*x^2/R^2)*a+2*x^2/R^2*b) := by
  let q := kernel R x
  let G (i : ι) (z : ℂ) := q z*‖F i z‖^2
  have hq : ContinuousOn q (sphere 0 R) := Disc.cont hR hx hr
  have hi (i : ι) (hi : i ∈ S) :
      CircleIntegrable (fun z => w i*G i z) 0 R :=
    (continuousOn_const.fun_mul (hq.fun_mul
      (((ha i hi).continuousOn.mono sphere_subset_closedBall).norm.pow 2))).circleIntegrable hR.le
  have hp : CircleIntegrable (fun z => Real.exp b*q z) 0 R :=
    (continuousOn_const.fun_mul hq).circleIntegrable hR.le
  have hsum : CircleIntegrable (fun z => ∑ i ∈ S, w i*G i z) 0 R := by
    apply ContinuousOn.circleIntegrable hR.le
    exact continuousOn_finsetSum S fun i hi => continuousOn_const.fun_mul (hq.fun_mul
      (((ha i hi).continuousOn.mono sphere_subset_closedBall).norm.pow 2))
  have hu := Real.circleAverage_mono hsum hp (fun z hz => by
    rw [abs_of_pos hR] at hz
    simp only [G,mul_left_comm (w _) (q z),← Finset.mul_sum]
    rw [mul_comm (Real.exp b)]
    exact mul_le_mul_of_nonneg_left (h1 z hz) (Disc.nonneg hR hx hr hz))
  rw [Real.circleAverage_fun_sum (f:=fun i z => w i*G i z) hi,av_smul] at hu
  simp only [av_smul, q, Disc.mass hR hx hr] at hu
  let A := Real.exp (-((1-gap R x)*a+gap R x*b))
  have ht : (∑ i ∈ S, w i * ‖F i x * F i (-(x:ℂ))‖) * A ≤
      ((1-gap R x)*Real.exp (-a)) * (∑ i ∈ S, w i*‖F i 0‖^2) +
      Real.exp (-b) * (∑ i ∈ S, w i*circleAverage (G i) 0 R) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have e := mul_le_mul_of_nonneg_left (Disc.line hR hx hr (ha i hi) (hne i hi) a b) (hw i hi)
    unfold A G q
    linarith only [e]
  have hj := ht.trans (add_le_add
    (mul_le_mul_of_nonneg_left h0 (mul_nonneg (sub_nonneg.mpr (Disc.small hR hx hr))
      (Real.exp_pos _).le)) (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le))
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← mul_assoc (Real.exp (-b)),
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, sub_add_cancel] at hj
  unfold A at hj
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hj
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hj)
  refine sum_congr rfl fun i hi => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]

theorem signed_one (F : ℂ → ℂ) {R x a b : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R/2)
    (ha : AnalyticOnNhd ℂ F (closedBall 0 R))
    (hne : ∀ z ∈ closedBall (0:ℂ) R, F z ≠ 0)
    (h0 : ‖F 0‖^2 ≤ Real.exp a)
    (h1 : ∀ z ∈ sphere (0:ℂ) R, ‖F z‖^2 ≤ Real.exp b) :
    ‖F x * F (-(x:ℂ))‖ ≤ Real.exp ((1-2*x^2/R^2)*a+2*x^2/R^2*b) := by
  simpa using signed_pair ({()} : Finset Unit) (fun _ => 1) (fun _ => F)
    (a:=a) (b:=b) hR hx hr (fun _ _ => zero_le_one) (fun _ _ => ha)
    (fun _ _ => hne) (by simpa using h0) (fun z hz => by simpa using h1 z hz)

end FTOD.Press
