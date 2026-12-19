module

public import EHP.ExteriorAnalyticFamily
public import EHP.ExteriorStraightTail
public import EHP.RadialRootExcessVariation

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology BigOperators

namespace EHP

theorem exterior_square_root_coefficients_analytic
    (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hg : ∀ β ∈ U, g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ β ∈ U, H β 0 = 1 ∧ AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H β t^2 = exteriorJacobian (g β) t) :
    ∀ j, AnalyticOnNhd ℂ (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U := by
  have hzero : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  intro j b hb
  apply exterior_jacobian_coefficient_analyticAt n (by omega) F g H b
    (fun i hi => hFa i hi b hb) _ _ j
  · filter_upwards [hU.mem_nhds hb] with β hβ
    refine ⟨(hF β hβ).1, (hF β hβ).2, (hg β hβ).1, (hg β hβ).2.1 0 hzero, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hzero] with t ht
    exact (hg β hβ).2.2 t ht
  · filter_upwards [hU.mem_nhds hb] with β hβ
    refine ⟨(hH β hβ).1, ((hH β hβ).2.1 0 hzero).continuousAt, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hzero] with t ht
    exact (hH β hβ).2.2 t ht

/-- Variation of the actual two-ray length excess for a coefficient-
analytic polynomial family with uniformly normalized critical values.
All analyticity and energy requirements of the series estimate are
deduced from the polynomial family. -/
theorem exterior_straight_family_variation
    (n : ℕ) (hn : 2 ≤ n) [NeZero (2*n)]
    (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ) (b R : ℝ) (hb : 0 < b) (hR : 1 < R)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b))
    (hF : ∀ β ∈ ball (0 : ℂ) b, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1)
    (hg : ∀ β ∈ ball (0 : ℂ) b,
      g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ β ∈ ball (0 : ℂ) b,
      H β 0 = 1 ∧ deriv (H β) 0 = 0 ∧ AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H β t^2 = exteriorJacobian (g β) t)
    (β : ℂ) (hβ : ‖β‖ < b) :
    let x : ℝ := (n : ℝ)⁻¹
    let E := mobiusUniversalBound n/(2*Real.pi)-1
    (∫ r in Ioi R, twoRayRelativeDensity (F β) r) -
      (∫ r in Ioi R, twoRayRelativeDensity (F 0) r) ≤
        (4*(Real.sqrt E*R^x*(1/R)^2/((2-x)*Real.sqrt (1-(1/R)^4))) +
          2*(2*E*R^(-3*x)/(3*x*(1-(1/R)^4))))*‖β‖/(b-‖β‖) := by
  dsimp only
  have hcoeff := exterior_square_root_coefficients_analytic n hn F g H _ isOpen_ball hFa
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) hg
    (fun t ht => ⟨(hH t ht).1, (hH t ht).2.2.1, (hH t ht).2.2.2⟩)
  have hparam := exterior_square_root_analytic_in_parameter n hn F g H _ isOpen_ball
    hFa hF hg (fun t ht => ⟨(hH t ht).1, (hH t ht).2.2.1, (hH t ht).2.2.2⟩)
  have he (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :=
    exterior_coefficient_square_sum_bound (F t) (hF t ht).1
      (by simpa only [(hF t ht).2.1] using hn) (hF t ht).2.2 (g t) (H t)
      (hg t ht).1 (hg t ht).2.1 (hg t ht).2.2
      (hH t ht).1 (hH t ht).2.1 (hH t ht).2.2.1 (hH t ht).2.2.2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx2 : (n : ℝ)⁻¹ < 2 := by
    have hh := (inv_le_one₀ hn0).mpr (by linarith : (1 : ℝ) ≤ n)
    linarith
  have hmx : (2*n : ℕ)*(n : ℝ)⁻¹ = 2 := by push_cast; field_simp
  have hv := radialRootExcess_variation (2*n) (by omega) H b 1 (n : ℝ)⁻¹ R
    (mobiusUniversalBound n/(2*Real.pi)-1) hb zero_lt_one (inv_pos.mpr hn0) hx2 hmx hR
    (fun t ht => (hH t ht).2.2.1)
    (fun t ht => hparam t (by simpa only [mem_ball, dist_zero_right] using ht)) hcoeff
    (fun t ht => (hH t ht).1) (fun t ht => (hH t ht).2.1)
    (fun t ht => (summable_nat_add_iff 2).mpr (he t ht).1)
    (fun t ht => by simpa only [(hF t ht).2.1] using (he t ht).2) β hβ
  have hi (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :
      (∫ r in Ioi R, twoRayRelativeDensity (F t) r) =
        ∫ r in Ioi R, radialRootExcess (2*n) (H t) 1 (n : ℝ)⁻¹ r := by
    have hdeg := (hF t ht).2.1
    let : NeZero (2*(F t).natDegree) := ⟨by rw [hdeg]; omega⟩
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hh := twoRayRelativeDensity_eq (F t) (by rw [hdeg]; omega)
      (hF t ht).2.2 (g t) (H t) (hg t ht).1 (hg t ht).2.1 (hg t ht).2.2
      (hH t ht).2.2.2 (hF t ht).1 r (hR.trans hr)
    simpa only [hdeg] using hh
  rw [hi β (by simpa only [mem_ball, dist_zero_right] using hβ), hi 0 (mem_ball_self hb)]
  simpa only [Real.one_rpow, mul_one] using hv

theorem exists_exterior_family_data (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1) :
    ∃ g H : ℂ → ℂ → ℂ,
      (∀ β ∈ U, g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1,
          bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1) ∧
      (∀ β ∈ U, H β 0 = 1 ∧ deriv (H β) 0 = 0 ∧
        AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1, H β t^2 = exteriorJacobian (g β) t) := by
  classical
  have hex (β : ℂ) : ∃ g H : ℂ → ℂ, β ∈ U →
      (g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1,
          bivariateEval (homogenizedPolynomial (F β)) t (g t) = 1) ∧
      (H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t) := by
    by_cases hβ : β ∈ U
    · have hdeg : 0 < (F β).natDegree := by rw [(hF β hβ).2.1]; exact hn
      obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk
        (F β) (hF β hβ).1 hdeg (hF β hβ).2.2
      obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root
        (F β) hdeg g hg0 hga (fun t ht => (hg t ht).1)
      exact ⟨g, H, fun _ => ⟨⟨hg0, hga, fun t ht => (hg t ht).1⟩,
        ⟨hH0, hH1, hHa, fun t ht => (hH t ht).1⟩⟩⟩
    · exact ⟨fun _ => 1, fun _ => 1, fun h => (hβ h).elim⟩
  choose g H h using hex
  exact ⟨g, H, (fun β hβ => (h β hβ).1), (fun β hβ => (h β hβ).2)⟩

/-- The straight-tail estimate has no assumed inverse branch or analytic
square-root data: these are constructed from the polynomial family. -/
theorem exterior_straight_family_bound
    (n : ℕ) (hn : 2 ≤ n) [NeZero (2*n)]
    (F : ℂ → ℂ[X]) (b R : ℝ) (hb : 0 < b) (hR : 1 < R)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b))
    (hF : ∀ β ∈ ball (0 : ℂ) b, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1)
    (β : ℂ) (hβ : ‖β‖ < b) :
    let x : ℝ := (n : ℝ)⁻¹
    let E := mobiusUniversalBound n/(2*Real.pi)-1
    (∫ r in Ioi R, twoRayRelativeDensity (F β) r) -
      (∫ r in Ioi R, twoRayRelativeDensity (F 0) r) ≤
        (4*(Real.sqrt E*R^x*(1/R)^2/((2-x)*Real.sqrt (1-(1/R)^4))) +
          2*(2*E*R^(-3*x)/(3*x*(1-(1/R)^4))))*‖β‖/(b-‖β‖) := by
  obtain ⟨g, H, hg, hH⟩ := exists_exterior_family_data n (by omega) F _ hF
  exact exterior_straight_family_variation n hn F g H b R hb hR hFa hF hg hH β hβ

end EHP
