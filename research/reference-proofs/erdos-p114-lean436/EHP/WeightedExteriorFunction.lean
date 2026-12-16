module

public import EHP.ExteriorScaledCircle

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

/-- Multiplication by the power t^degree(B) removes the pole of B(f(1/t)). -/
def weightedExteriorFunction (B : ℂ[X]) (g H : ℂ → ℂ) (t : ℂ) : ℂ :=
  bivariateEval (homogenizedPolynomial B) t (g t) * H t

theorem weightedExteriorFunction_analytic (B : ℂ[X]) (g H : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (weightedExteriorFunction B g H) (ball (0 : ℂ) 1) := by
  intro z hz
  exact (bivariateEval_analyticAt (homogenizedPolynomial B) id g z analyticAt_id
    (hg z hz)).mul (hH z hz)

theorem weightedExteriorFunction_zero (B : ℂ[X]) (g H : ℂ → ℂ)
    (hg : g 0 = 1) (hH : H 0 = 1) :
    weightedExteriorFunction B g H 0 = B.leadingCoeff := by
  simp [weightedExteriorFunction, homogenizedPolynomial_eval, scaleRoots_zero, hg, hH]

theorem weightedExteriorFunction_circle_norm (B : ℂ[X]) (g H : ℂ → ℂ)
    (hH : ∀ s ∈ ball (0 : ℂ) 1, H s ^ 2 = exteriorJacobian g s)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖weightedExteriorFunction B g H ((t : ℂ) / z)‖ ^ 2 =
      ‖exteriorJacobian g ((t : ℂ) / z)‖ * ‖(B.scaleRoots (t : ℂ)).eval (scaledExteriorInverse g t z)‖ ^ 2 := by
  have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz1]; norm_num)
  have hin : (t : ℂ) / z ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_div, hz1, div_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using ht1
  have he : (B.scaleRoots (t : ℂ)).eval (scaledExteriorInverse g t z) =
      z ^ B.natDegree * bivariateEval (homogenizedPolynomial B) ((t : ℂ) / z) (g ((t : ℂ) / z)) := by
    rw [scaledExteriorInverse_eq g t ht.ne', ← homogenizedPolynomial_eval]
    have hm : z * ((t : ℂ) / z) = t := by field_simp
    conv_lhs => arg 2; rw [← hm]
    exact homogenizedPolynomial_homogeneous B z ((t : ℂ) / z) (g ((t : ℂ) / z))
  have hs : ‖H ((t : ℂ) / z)‖ ^ 2 = ‖exteriorJacobian g ((t : ℂ) / z)‖ := by
    rw [← norm_pow, hH _ hin]
  rw [he]
  simp only [weightedExteriorFunction, norm_mul, norm_pow, hz1, one_pow, one_mul, mul_pow, hs]
  ring

end EHP
