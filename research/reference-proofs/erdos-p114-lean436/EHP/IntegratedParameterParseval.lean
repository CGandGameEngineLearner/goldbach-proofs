module

public import EHP.ParameterCoefficientMeasurability
public import EHP.Deformation.ParameterParseval

@[expose] public section

noncomputable section

open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal

namespace EHP

theorem ofReal_circleAverage_norm (f : ℂ → ℂ) (r : ℝ)
    (hc : Continuous (fun θ => f (circleMap 0 r θ))) :
    ENNReal.ofReal (Real.circleAverage (fun β => ‖f β‖) 0 r) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal ‖f (circleMap 0 r θ)‖ := by
  rw [Real.circleAverage, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ofReal_integral_eq_lintegral_ofReal (hc.norm.intervalIntegrable 0 (2 * Real.pi)).1]
  exact Filter.Eventually.of_forall (fun θ => norm_nonneg _)

/-- Tonelli and analytic Parseval identify the angular average of the
integrated Jacobian norm with the sum of integrated coefficient squares.
The square roots may be chosen separately at the source points. -/
theorem integrated_normalized_sqrt_parseval {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (J H : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hH : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hH0 : ∀ x, H x 0 = 1)
    (hpow : ∀ x β, β ∈ ball (0 : ℂ) R → H x β ^ 2 = J x β) :
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ =
    ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
      ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
  have hR : 0 < R := hr.trans hrR
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply (closedBall_subset_ball hrR)
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hcont (x : X) : Continuous (fun θ => J x (circleMap 0 r θ)) :=
    (ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle
  have hjoint : Measurable (Function.uncurry (fun θ x => J x (circleMap 0 r θ))) :=
    measurable_uncurry_of_continuous_of_measurable hcont (fun θ => hm _ (hcircle θ))
  have hmcoeff (k : ℕ) : Measurable
      (fun x => ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2)) :=
    (((measurable_normalized_sqrt_deriv J H R hR ha hm hH hH0 hpow k).div_const _).norm.pow_const 2).ennreal_ofReal
  have hsum (x : X) :
      ENNReal.ofReal (Real.circleAverage (fun β => ‖J x β‖) 0 r) =
        ∑' k : ℕ, ENNReal.ofReal
          (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k)) := by
    have hs := square_root_circle_parseval (J x) (H x) R r hr hrR (hH x) (hpow x)
    rw [← hs.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable
  rw [lintegral_lintegral_swap hjoint.norm.ennreal_ofReal.aemeasurable]
  rw [← lintegral_const_mul' _ _ (by
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)))]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (Real.circleAverage (fun β => ‖J x β‖) 0 r) ∂μ := by
      apply lintegral_congr
      intro x
      exact (ofReal_circleAverage_norm (J x) r (hcont x)).symm
    _ = ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
        ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
      apply lintegral_congr
      intro x
      rw [hsum x]
      apply tsum_congr
      intro k
      rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    _ = ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
        ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ := by
      rw [lintegral_tsum (fun k => ((hmcoeff k).const_mul _).aemeasurable)]
      apply tsum_congr
      intro k
      exact lintegral_const_mul _ (hmcoeff k)

end EHP
