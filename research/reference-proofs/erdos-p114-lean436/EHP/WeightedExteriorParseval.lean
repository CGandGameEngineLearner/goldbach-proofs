module

public import EHP.WeightedExteriorFunction
public import EHP.WeightedCircleMean
public import EHP.WeightedPolynomialContinuity
public import EHP.NonnegativeSeriesBoundary

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real BigOperators

namespace EHP

theorem weighted_scaleRoots_eq_exterior_mean
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
      ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ENNReal.ofReal (2 * Real.pi *
        Real.circleAverage (fun z => ‖weightedExteriorFunction B g H z‖ ^ 2) 0 t) := by
  obtain ⟨him, hi, hdc, hd, hne⟩ := scaledExteriorInverse_geometry p hp hn hcv g hg0 hga hg t ht ht1
  rw [← him, weighted_unitCircle_image_eq_average _ _ _ hi hdc hd hne]
  congr 1
  congr 1
  calc
    _ = Real.circleAverage (fun z => ‖weightedExteriorFunction B g H ((t : ℂ) / z)‖ ^ 2) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      exact (weightedExteriorFunction_circle_norm B g H hH t ht ht1 z
        (by simpa only [abs_one] using hz)).symm
    _ = Real.circleAverage (fun z => ‖weightedExteriorFunction B g H ((t : ℂ) * z)‖ ^ 2) 0 1 := by
      simp only [div_eq_mul_inv]
      exact Real.circleAverage_zero_one_congr_inv
        (f := fun z => ‖weightedExteriorFunction B g H ((t : ℂ) * z)‖ ^ 2)
    _ = _ := by
      conv_rhs => rw [Real.circleAverage_eq_circleAverage_zero_one]
      simp only [add_zero]

theorem weighted_scaleRoots_eq_exterior_series
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
      ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ∑' k : ℕ, ENNReal.ofReal
        ((2 * Real.pi * ‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
          (k.factorial : ℂ)‖ ^ 2) * t ^ (2 * k)) := by
  rw [weighted_scaleRoots_eq_exterior_mean p B hp hn hcv g hg0 hga hg H hH t ht ht1]
  have hs := (analytic_circle_parseval (weightedExteriorFunction B g H) t ht
    ((weightedExteriorFunction_analytic B g H hga hHa).mono (closedBall_subset_ball ht1))).mul_left
      (2 * Real.pi)
  have he : (∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * (‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
        (k.factorial : ℂ)‖ ^ 2 * t ^ (2 * k)))) =
      ENNReal.ofReal (2 * Real.pi *
        Real.circleAverage (fun z => ‖weightedExteriorFunction B g H z‖ ^ 2) 0 t) := by
    rw [← hs.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable).symm
  simpa only [mul_assoc] using he.symm

/-- The exact weighted coefficient formula at the critical level. The
coefficients are Taylor coefficients of t^degree(B) B(f(1/t)) sqrt(f'(1/t)),
so this is the usual Laurent-coefficient formula with its indices shifted. -/
theorem weighted_exterior_parseval
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ∑' k : ℕ, ENNReal.ofReal
        (2 * Real.pi * ‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
          (k.factorial : ℂ)‖ ^ 2) := by
  apply ennreal_nonnegative_series_boundary
    (fun k => 2 * Real.pi * ‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
      (k.factorial : ℂ)‖ ^ 2) (fun k => by positivity)
    (fun t : ℝ => ∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
      ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) _
  · have hc := (continuous_polynomial_weighted_circle_scaleRoots p B hp hn).comp
      Complex.continuous_ofReal
    simpa only [Function.comp_def, Complex.ofReal_one, scaleRoots_one] using
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · exact weighted_scaleRoots_eq_exterior_series p B hp hn hcv g hg0 hga hg H hHa hH

theorem weighted_lemniscate_length_ge_leadingCoeff
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ENNReal.ofReal (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤
      ∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ) := by
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn hcv
  obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn g hg0 hga
    (fun t ht => (hg t ht).1)
  rw [weighted_exterior_parseval p B hp hn hcv g hg0 hga (fun t ht => (hg t ht).1)
    H hHa (fun t ht => (hH t ht).1)]
  have h := le_tsum (fun k : ℕ => ENNReal.ofReal
    (2 * Real.pi * ‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
      (k.factorial : ℂ)‖ ^ 2)) 0
  simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    weightedExteriorFunction_zero B g H hg0 hH0] using h

end EHP
