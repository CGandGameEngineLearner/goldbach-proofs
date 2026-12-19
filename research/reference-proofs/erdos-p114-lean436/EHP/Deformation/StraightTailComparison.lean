module

public import EHP.ExteriorStraightNormalization
public import EHP.Deformation.FlowBounds

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric MeasureTheory
open scoped Topology

namespace EHP

/-- The real-ray part of the quantitative curvature comparison, for
the actual polynomial differential equation. -/
theorem mobius_straight_tail_comparison
    (n : ℕ) (hn : 2 ≤ n) [NeZero (2*n)] (F : ℂ → ℂ[X])
    (b R : ℝ) (hb : 0 < b) (hb1 : b < 1) (hR : 1/(1-b) < R)
    (hF : ∀ β ∈ ball (0 : ℂ) b, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) b → HasDerivAt
      (fun t => (F t).coeff j) ((deformationRemainder (F β)).coeff j) β)
    (hinit : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (β : ℂ) (hβ : ‖β‖ < b) :
    let x : ℝ := (n : ℝ)⁻¹
    let E := mobiusUniversalBound n/(2*Real.pi)-1
    let c := 1/(1-b)
    (∫ r in Ioi R, twoRayRelativeDensity (F β) r) -
      (∫ r in Ioi R, twoRayRelativeDensity (F 0) r) ≤
        (4*(Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4))) +
          2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))))*‖β‖/(b-‖β‖) := by
  have hcv := mobius_flow_critical_value_bound n hn F (ball (0 : ℂ) b)
    isOpen_ball (convex_ball (0 : ℂ) b).isPreconnected (mem_ball_self hb)
    hF hcenter hder hinit b hb1 ball_subset_closedBall
  have ha (j : ℕ) : AnalyticOnNhd ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b) :=
    (show DifferentiableOn ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b) from
      fun β hβ => (hder j β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  exact exterior_straight_family_bound_radius n hn F b (1/(1-b)) R hb
    (one_div_pos.mpr (sub_pos.mpr hb1)) hR (fun j _ => ha j)
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2, hcv t ht⟩) β hβ

end EHP
