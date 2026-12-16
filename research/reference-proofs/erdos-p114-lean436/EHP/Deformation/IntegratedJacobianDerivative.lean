module

public import EHP.SpatialDerivativeIntegral
public import EHP.Deformation.Jacobian
public import EHP.LengthFiniteness

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal

namespace EHP

theorem source_jacobian_integral_hasDerivAt_zero
    (n : ℕ) (hn : 2≤n) (F : ℂ→ℂ[X]) (R:ℝ) (hR:0<R) (hR1:R<1)
    (Φ:ℂ→ℂ→ℂ)
    (hF : ∀ β∈ball (0:ℂ) R, (F β).Monic ∧ (F β).natDegree=n)
    (hder : ∀ j β, β∈ball (0:ℂ) R → HasDerivAt (fun t=>(F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R*‖(F 0).eval z‖<1 → Φ 0 z=z)
    (hΦ : ∀ z, R*‖(F 0).eval z‖<1 → ∀ β∈ball (0:ℂ) R,
      HasDerivAt (fun t=>Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R*‖(F 0).eval z‖<1 → ∀ β∈ball (0:ℂ) R,
      (F β).eval (Φ β z)=mobius β ((F 0).eval z))
    (han : ∀ β∈ball (0:ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R*‖(F 0).eval z‖<1}) :
    HasDerivAt (fun β=>∫ z in lemniscate (F 0), deriv (Φ β) z ∂(μH[1]:Measure ℂ))
      (∫ z in lemniscate (F 0), (deformationQuotient (F 0)).derivative.eval z
        ∂(μH[1]:Measure ℂ)) 0 := by
  let U := ball (0:ℂ) R
  let V := {z:ℂ | R*‖(F 0).eval z‖<1}
  let g := fun β z => (deformationQuotient (F β)).eval (Φ β z)
  have h0 : (0:ℂ)∈U := mem_ball_self hR
  have hV : IsOpen V := isOpen_lt
    (continuous_const.mul (F 0).continuous.norm) continuous_const
  have hn0 : 0<(F 0).natDegree := by rw [(hF 0 h0).2]; omega
  have hK := isCompact_lemniscate (F 0) hn0
  have hKV : lemniscate (F 0)⊆V := by
    intro z hz
    change R*‖(F 0).eval z‖<1
    rw [show ‖(F 0).eval z‖=1 from hz,mul_one]
    exact hR1
  have hg (β:ℂ) (hβ:β∈U) : AnalyticOnNhd ℂ (g β) V :=
    (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (deformationQuotient (F β))).comp
      (han β hβ) (mapsTo_univ _ _)
  have hcoeff : ContinuousOn (fun β=>Polynomial.toFn n (F β)) U := by
    intro β hβ
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hder j β hβ).continuousAt
  have hb (β:ℂ) (hβ:β∈U) :
      ∃ s∈𝓝 β, ∃ B:ℝ, ∀ t∈s, ∀ z∈V, ‖g t z‖≤B := by
    obtain ⟨r,hβr,hrR⟩ := exists_between (show ‖β‖<R by simpa [U] using hβ)
    obtain ⟨B,hB⟩ := source_velocity_uniform_bound n (by omega) F R r hrR Φ
      hF hcoeff hcomp
    refine ⟨ball (0:ℂ) r,isOpen_ball.mem_nhds (by simpa using hβr),B,?_⟩
    exact fun t ht z hz=>hB t (ball_subset_closedBall ht) z hz
  have hi := spatial_derivative_integral_hasDerivAt Φ g U V (lemniscate (F 0))
    (μH[1]:Measure ℂ) isOpen_ball hV hK hKV (length_lt_top (F 0) hn0).ne
    han hg (fun β hβ z hz=>hΦ z hz β hβ) hb 0 h0
  have he : (∫ z in lemniscate (F 0), deriv (g 0) z ∂(μH[1]:Measure ℂ)) =
      ∫ z in lemniscate (F 0), (deformationQuotient (F 0)).derivative.eval z
        ∂(μH[1]:Measure ℂ) := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    have heq : g 0 =ᶠ[𝓝 z] (deformationQuotient (F 0)).eval := by
      filter_upwards [hV.mem_nhds (hKV hz)] with w hw
      dsimp only [g]
      rw [hΦ0 w hw]
    exact heq.deriv_eq.trans ((deformationQuotient (F 0)).hasDerivAt z).deriv
  rw [he] at hi
  exact hi

end EHP
