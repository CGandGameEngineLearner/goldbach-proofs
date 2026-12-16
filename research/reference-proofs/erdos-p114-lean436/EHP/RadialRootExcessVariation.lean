module

public import EHP.RadialRootExcess
public import EHP.RadialRootEnergyVariation

@[expose] public section

noncomputable section

open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators

namespace EHP

/-- Combining the linear and square terms preserves the cancellation
from the full root average and gives the exterior-ray variation bound. -/
theorem radialRootExcess_variation (m : ℕ) (hm : 2 ≤ m) [NeZero m]
    (H : ℂ → ℂ → ℂ) (b c x R E : ℝ) (hb : 0 < b)
    (hc : 0 < c) (hx : 0 < x) (hx2 : x < 2) (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (ha : ∀ β ∈ ball (0 : ℂ) b, AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1))
    (hparam : ∀ t ∈ ball (0 : ℂ) 1,
      AnalyticOnNhd ℂ (fun β => H β t) (ball (0 : ℂ) b))
    (hcoef : ∀ j, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) (ball (0 : ℂ) b))
    (h0 : ∀ β ∈ ball (0 : ℂ) b, H β 0 = 1)
    (h1 : ∀ β ∈ ball (0 : ℂ) b, deriv (H β) 0 = 0)
    (hu : ∀ β ∈ ball (0 : ℂ) b, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2))
    (hE : ∀ β ∈ ball (0 : ℂ) b, (∑' k : ℕ,
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖^2) ≤ E)
    (β : ℂ) (hβ : ‖β‖ < b) :
    (∫ r in Ioi R, radialRootExcess m (H β) c x r) -
      (∫ r in Ioi R, radialRootExcess m (H 0) c x r) ≤
        (4*(Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4))) +
          2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4))))*‖β‖/(b-‖β‖) := by
  have hβb : β ∈ ball (0 : ℂ) b := by simpa only [mem_ball, dist_zero_right] using hβ
  have hb0 : (0 : ℂ) ∈ ball 0 b := mem_ball_self hb
  have hlin := exteriorLinearTail_variation m hm H b c x R E hb hc hRc hx2 hcoef hu hE β hβ
  have hquad := radialRootEnergy_variation m H b c x R E hb hc hx hmx hRc
    ha hparam h0 h1 hu hE β hβ
  have he (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :=
    (radialRootExcess_integral m hm (H t) (ha t ht) (h0 t ht) (h1 t ht)
      c x R E hc hx hx2 hmx hRc (hu t ht) (hE t ht)).2
  rw [he β hβb, he 0 hb0]
  have hre : (exteriorLinearTail m (H β) c x R).re -
      (exteriorLinearTail m (H 0) c x R).re ≤
        ‖exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R‖ := by
    simpa only [sub_re] using Complex.re_le_norm
      (exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R)
  calc
    _ ≤ 4*‖exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R‖ +
        ((∫ r in Ioi R, radialRootEnergy m (H β) c x r) -
          ∫ r in Ioi R, radialRootEnergy m (H 0) c x r) := by linarith
    _ ≤ 4*((Real.sqrt E*R^x*(c/R)^2/((2-x)*Real.sqrt (1-(c/R)^4)))*‖β‖/(b-‖β‖)) +
        2*(2*E*c^(4*x)*R^(-3*x)/(3*x*(1-(c/R)^4)))*‖β‖/(b-‖β‖) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hlin (by norm_num)) hquad
    _ = _ := by ring

end EHP
