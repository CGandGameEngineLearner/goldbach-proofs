import Conjectures.EdgePublic.FerroPressureDifferentiability.Core

noncomputable section
namespace FTOD.Press

open Finset Metric Complex Real InnerProductSpace
open scoped Topology

namespace Disc

variable {R x : ℝ}

private theorem comparison {r s u v : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (he : s ≤ r) (hu : 0 < u) (hv : 0 < v) (hc : u+v = 2*(r+s)) :
    1 - 2*s/r ≤ ((r-s)/u+(r-s)/v)/2 := by
  calc
    _ ≤ (r-s)/(r+s) := by field_simp; nlinarith [sq_nonneg s]
    _ = 2*(r-s)/(u+v) := by rw [hc]; field_simp
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (u-v))]

def gap (R x : ℝ) := 2*x^2/R^2

def kernel (R x : ℝ) (z : ℂ) :=
  (poissonKernel 0 x z + poissonKernel 0 (-(x:ℂ)) z)/2 - (1 - gap R x)

lemma small (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R/2) : gap R x ≤ 1 := by
  rw [gap, div_le_one (by positivity)]
  nlinarith only [mul_self_le_mul_self hx hr, sq_nonneg R]

lemma inside (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R/2) :
    (x:ℂ) ∈ ball (0:ℂ) R ∧ -(x:ℂ) ∈ ball (0:ℂ) R := by
  simp only [mem_ball,dist_zero_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
  exact ⟨by linarith,by linarith⟩

private theorem away {z w : ℂ} (hz : z ∈ sphere (0:ℂ) R)
    (hw : w ∈ ball (0:ℂ) R) : 0 < ‖z-w‖ := by
  rw [← dist_eq_norm, dist_pos]
  exact fun e => (ne_of_lt (mem_ball.mp hw)) (e ▸ mem_sphere.mp hz)

lemma nonneg (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R/2)
    {z : ℂ} (hz : z ∈ sphere (0:ℂ) R) : 0 ≤ kernel R x z := by
  obtain ⟨hp,hm⟩ := inside hR hx hr
  have hn : ‖z‖ = R := by simpa using mem_sphere.mp hz
  have ha := parallelogram_law_with_norm ℝ z (x:ℂ)
  have hb := away hz hm
  simp only [kernel,sub_nonneg,poissonKernel_def,sub_zero,sub_neg_eq_add,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,hn,gap] at ha hb ⊢
  exact comparison (sq_pos_of_pos hR) (sq_nonneg x)
    (pow_le_pow_left₀ hx (by linarith : x ≤ R) _) (sq_pos_of_pos (away hz hp))
    (sq_pos_of_pos hb) (by linarith only [ha])

private lemma pk_cont {w : ℂ} (hw : w ∈ ball (0:ℂ) R) :
    ContinuousOn (poissonKernel 0 w) (sphere (0:ℂ) R) := by
  unfold poissonKernel
  simp only [sub_zero]
  have h₁ : ContinuousOn (fun z : ℂ => ‖z‖^2 - ‖w‖^2) (sphere (0:ℂ) R) := ((continuous_norm.pow 2).sub continuous_const).continuousOn
  have h₂ : ContinuousOn (fun z : ℂ => ‖z-w‖^2) (sphere (0:ℂ) R) := (((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
  exact h₁.div h₂ fun z hz => (sq_pos_of_pos (away hz hw)).ne'

lemma cont (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R/2) :
    ContinuousOn (kernel R x) (sphere (0:ℂ) R) := by
  obtain ⟨hp,hm⟩ := inside hR hx hr
  exact (((pk_cont hp).add (pk_cont hm)).div_const 2).sub continuousOn_const

lemma av_smul (a : ℝ) (f : ℂ → ℝ) :
    circleAverage (fun z => a*f z) 0 R = a * circleAverage f 0 R :=
  by simpa only [smul_eq_mul] using (circleAverage_fun_smul (a:=a) (f:=f) (c:=0) (R:=R))

theorem average (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R/2)
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f (closedBall 0 R)) :
    circleAverage (fun z => kernel R x z * f z) 0 R =
      (f x + f (-(x:ℂ)))/2 - (1 - gap R x)*f 0 := by
  obtain ⟨hp,hm⟩ := inside hR hx hr
  have hc := hf.continuousOn.mono sphere_subset_closedBall
  let g := fun w z => poissonKernel 0 w z * f z
  have hi (w : ℂ) (hw : w ∈ ball (0:ℂ) R) :
      ContinuousOn (g w) (sphere (0:ℂ) R) := (pk_cont hw).mul hc
  have he (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : circleAverage (g w) 0 R = f w :=
    hf.circleAverage_poissonKernel_smul hw
  have h₀ : circleAverage f 0 R = f 0 :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos hR])
  have eq (z : ℂ) : kernel R x z * f z =
      (1/2:ℝ)*(g x z + g (-(x:ℂ)) z) - (1-gap R x)*f z := by
    unfold kernel g
    ring
  simp_rw [eq]
  rw [circleAverage_fun_sub (ContinuousOn.circleIntegrable hR.le
    (continuousOn_const.fun_mul ((hi _ hp).fun_add (hi _ hm))))
    (ContinuousOn.circleIntegrable hR.le (continuousOn_const.fun_mul hc)), av_smul, av_smul,
    circleAverage_fun_add ((hi _ hp).circleIntegrable hR.le) ((hi _ hm).circleIntegrable hR.le),
    he _ hp,he _ hm,h₀]
  ring

lemma mass (hR : 0 < R) (hx : 0 ≤ x) (hr : x ≤ R/2) :
    circleAverage (kernel R x) 0 R = gap R x := by
  have h := average hR hx hr (harmonicOnNhd_const (1:ℝ))
  simp only [mul_one] at h
  linarith only [h]

end Disc
end FTOD.Press
