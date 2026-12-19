module

public import EHP.Deformation.MixedDerivatives

@[expose] public section

noncomputable section

open Metric Set Filter MeasureTheory Complex
open scoped Topology Real

namespace EHP

/-- A chain rule for a holomorphic family evaluated on a moving point.
Cauchy's formula and a uniform bound justify the joint operation, so joint
analyticity is not assumed as an unproved ODE dependency. -/
theorem moving_evaluation_hasDerivAt
    (f g : ℂ → ℂ → ℂ) (y y' : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (β : ℂ) (hβ : β ∈ U) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : ∀ t ∈ U, AnalyticOnNhd ℂ (f t) (closedBall (y β) ρ))
    (hg : ∀ t ∈ U, AnalyticOnNhd ℂ (g t) (closedBall (y β) ρ))
    (hft : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, HasDerivAt (fun u => f u w) (g t w) t)
    (hy : ∀ t ∈ U, HasDerivAt y (y' t) t)
    (hysmall : ∀ t ∈ U, ‖y t - y β‖ ≤ ρ / 2)
    (Bf Bg By : ℝ) (_hBf : 0 ≤ Bf) (_hBg : 0 ≤ Bg) (hBy : 0 ≤ By)
    (hfb : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, ‖f t w‖ ≤ Bf)
    (hgb : ∀ t ∈ U, ∀ w ∈ closedBall (y β) ρ, ‖g t w‖ ≤ Bg)
    (hyb : ∀ t ∈ U, ‖y' t‖ ≤ By) :
    HasDerivAt (fun t => f t (y t)) (g β (y β) + deriv (f β) (y β) * y' β) β := by
  let c := y β
  let A : ℂ → ℂ → ℂ := fun t w => (w - y t)⁻¹ * f t w
  let A' : ℂ → ℂ → ℂ := fun t w =>
    y' t / (w - y t) ^ 2 * f t w + (w - y t)⁻¹ * g t w
  have hhalf : 0 < ρ / 2 := by positivity
  have hsphere : sphere c |ρ| ⊆ closedBall c ρ := by rw [abs_of_pos hρ]; exact sphere_subset_closedBall
  have hden (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      ρ / 2 ≤ ‖w - y t‖ := by
    have hn : ‖w - c‖ = ρ := by simpa only [mem_sphere, dist_eq_norm, abs_of_pos hρ] using hw
    have H := norm_add_le (w - y t) (y t - c)
    rw [sub_add_sub_cancel] at H
    have Hsmall := hysmall t ht
    change ‖y t - c‖ ≤ ρ / 2 at Hsmall
    linarith
  have hne (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) : w - y t ≠ 0 :=
    norm_pos_iff.mp (hhalf.trans_le (hden t ht w hw))
  have hAc (t : ℂ) (ht : t ∈ U) : ContinuousOn (A t) (sphere c |ρ|) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ (hne t ht)).mul
      ((hf t ht).continuousOn.mono hsphere)
  have hA'c (t : ℂ) (ht : t ∈ U) : ContinuousOn (A' t) (sphere c |ρ|) :=
    ((continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun w hw => pow_ne_zero 2 (hne t ht w hw))).mul
        ((hf t ht).continuousOn.mono hsphere)).add
      (((continuousOn_id.sub continuousOn_const).inv₀ (hne t ht)).mul
        ((hg t ht).continuousOn.mono hsphere))
  have hAd (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      HasDerivAt (fun u => A u w) (A' t w) t := by
    simpa only [A, A', Pi.inv_apply, neg_neg] using!
      (((hy t ht).const_sub w).inv (hne t ht w hw)).mul (hft t ht w (hsphere hw))
  have hAb (t : ℂ) (ht : t ∈ U) (w : ℂ) (hw : w ∈ sphere c |ρ|) :
      ‖A' t w‖ ≤ By / (ρ / 2) ^ 2 * Bf + (ρ / 2)⁻¹ * Bg := by
    have hdenw := hden t ht w hw
    have hfw := hfb t ht w (hsphere hw)
    have hgw := hgb t ht w (hsphere hw)
    have hyw := hyb t ht
    calc
      ‖A' t w‖ ≤ ‖y' t / (w - y t) ^ 2 * f t w‖ + ‖(w - y t)⁻¹ * g t w‖ := norm_add_le _ _
      _ = ‖y' t‖ / ‖w - y t‖ ^ 2 * ‖f t w‖ + ‖w - y t‖⁻¹ * ‖g t w‖ := by
        rw [norm_mul, norm_div, norm_pow, norm_mul, norm_inv]
      _ ≤ _ := by gcongr
  have H := hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := A) (F' := A') (c := c) (R := ρ)
    (bound := fun _ => By / (ρ / 2) ^ 2 * Bf + (ρ / 2)⁻¹ * Bg)
    (s := U) (hU.mem_nhds hβ) (by
      filter_upwards [hU.mem_nhds hβ] with t ht
      exact ((hAc t ht).comp_continuous (continuous_circleMap c ρ)
        (circleMap_mem_sphere' c ρ)).aestronglyMeasurable)
    (hAc β hβ).circleIntegrable'
    (((hA'c β hβ).comp_continuous (continuous_circleMap c ρ)
      (circleMap_mem_sphere' c ρ)).aestronglyMeasurable)
    (fun w hw t ht => hAb t ht w hw) (circleIntegrable_const _ c ρ)
    (fun w hw t ht => hAd t ht w hw)
  let C : ℂ := 2 * (Real.pi : ℂ) * I
  have hC : C ≠ 0 := by simp [C, Real.pi_ne_zero]
  have hIf (t : ℂ) (ht : t ∈ U) : (∮ w in C(c, ρ), A t w) = C * f t (y t) := by
    have hyinside : y t ∈ ball c ρ := by
      simp only [mem_ball, dist_eq_norm]
      exact (hysmall t ht).trans_lt (by linarith)
    simpa only [A, C, smul_eq_mul] using (hf t ht).differentiableOn.circleIntegral_sub_inv_smul hyinside
  have hkernel : ContinuousOn (fun w : ℂ => 1 / (w - c) ^ 2) (sphere c |ρ|) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun w hw => pow_ne_zero 2 (hne β hβ w hw))
  have hI2 : (∮ w in C(c, ρ), (1 / (w - c) ^ 2) * f β w) = C * deriv (f β) c := by
    simpa only [C, smul_eq_mul] using (hf β hβ).differentiableOn.deriv_eq_smul_circleIntegral hρ
  have hIg : (∮ w in C(c, ρ), (w - c)⁻¹ * g β w) = C * g β c := by
    simpa only [C, smul_eq_mul] using (hg β hβ).differentiableOn.circleIntegral_sub_inv_smul (mem_ball_self hρ)
  have hI' : (∮ w in C(c, ρ), A' β w) = C * (g β c + deriv (f β) c * y' β) := by
    have he : A' β = fun w => y' β * ((1 / (w - c) ^ 2) * f β w) + (w - c)⁻¹ * g β w := by
      funext w
      dsimp only [A', c]
      ring
    rw [he, circleIntegral.integral_add]
    · rw [circleIntegral.integral_const_mul, hI2, hIg]
      ring
    · exact (continuousOn_const.mul (hkernel.mul ((hf β hβ).continuousOn.mono hsphere))).circleIntegrable'
    · exact (((continuousOn_id.sub continuousOn_const).inv₀ (hne β hβ)).mul
        ((hg β hβ).continuousOn.mono hsphere)).circleIntegrable'
  have Hd := H.2.const_mul C⁻¹
  rw [hI', ← mul_assoc, inv_mul_cancel₀ hC, one_mul] at Hd
  apply Hd.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hβ] with t ht
  rw [hIf t ht, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]

end EHP
