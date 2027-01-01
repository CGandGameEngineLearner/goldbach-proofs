import Conjectures.EdgePublic.GeoSobolevLogQuadrature.RayBound

noncomputable section
namespace GSQ
open MeasureTheory Topology Filter
open scoped RealInnerProductSpace

variable {R : ℝ}

lemma ambient_deriv (hR : 0 < R) (p u : ℂ) :
    HasDerivAt (fun t : ℝ => ambient R (p + t • u)) (R^2 * (⟪p,u⟫ / (4*R^2+‖p‖^2))) 0 := by
  have h := flow_log_b hR (fun _ => u) p
  exact ((h.add_const (Real.log R)).add_const (Real.log 2)).const_mul (R^2)

lemma slope_int_ambient (hR : 0 < R) (p u : ℂ) (t : ℝ) :
    (∫ q : ℂ, slope (lineLog R p u q) 0 t) =
      slope (fun t : ℝ => ambient R (p + t • u)) 0 t := by
  simp only [slope_def_field, lineLog, zero_smul, add_zero, sub_zero]
  rw [integral_div, integral_sub (background_log hR _).1 (background_log hR _).1,
    (background_log hR _).2, (background_log hR _).2]

lemma ray_integral_le (hR : 0 < R) (p u : ℂ) :
    R^2 * (⟪p,u⟫ / (4*R^2+‖p‖^2)) ≤ ∫ q : ℂ, ray p u q * rho R q := by
  let M := major R p u
  let F (t : ℝ) (q : ℂ) := max (slope (lineLog R p u q) 0 t) (-M q)
  have hM : Integrable M := major_int hR p u
  have hi (t : ℝ) : Integrable (F t) :=
    (lineLog_integrable hR p u t).sup hM.neg
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ q : ℂ, ‖F t q‖ ≤ M q := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [slope_major R p u ht] with q hq
    have h0 : 0 ≤ M q := by
      have h1 := rho_pos R q
      dsimp [M,major]
      positivity
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_right _ _, max_le hq (by linarith)⟩
  have hlim : ∀ᵐ q : ℂ, Tendsto (fun t => F t q) (𝓝[>] (0:ℝ)) (𝓝 (ray p u q * rho R q)) := by
    have hne : ∀ᵐ q : ℂ, q ≠ p := by simp [ae_iff]
    filter_upwards [hne] with q hq
    have hm' : -M q ≤ ray p u q * rho R q :=
      (abs_le.mp (by rw [← Real.norm_eq_abs]; exact ray_major R p u q)).1
    have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (lineLog_deriv R u (Ne.symm hq))).2
    simpa only [max_eq_left hm'] using h.max (tendsto_const_nhds (x := -M q))
  have hlim' := tendsto_integral_filter_of_dominated_convergence M
    (Eventually.of_forall (fun t => (hi t).aestronglyMeasurable)) hm hM hlim
  refine le_of_tendsto_of_tendsto
    (hasDerivAt_iff_tendsto_slope_left_right.mp (ambient_deriv hR p u)).2 hlim' ?_
  filter_upwards with t
  rw [← slope_int_ambient hR p u t]
  exact integral_mono (lineLog_integrable hR p u t) (hi t) (fun _ => le_max_left _ _)

theorem ray_integral (hR : 0 < R) (p u : ℂ) :
    (∫ q : ℂ, ray p u q * rho R q) = R^2 * (⟪p,u⟫ / (4*R^2+‖p‖^2)) := by
  refine le_antisymm ?_ (ray_integral_le hR p u)
  have h := ray_integral_le hR p (-u)
  simp only [ray, inner_neg_right, neg_div, neg_mul, mul_neg, integral_neg, neg_le_neg_iff] at h
  exact h

end GSQ
