module

public import EHP.Deformation.BoundedTargetGrowth

@[expose] public section

noncomputable section

open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology ENNReal

namespace EHP

theorem continuousAt_seriesPerturbationFactor (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) :
    ContinuousAt seriesPerturbationFactor q := by
  have hs : Real.sqrt (1 - q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hd : ContinuousAt (fun t : ℝ => t / Real.sqrt (1 - t ^ 2)) q :=
    continuousAt_id.div ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt) hs
  exact hd.add (hd.pow 2)

/-- The parameter circle may approach its maximal admissible radius.
Only the explicit upper bound is passed to the limit, so no assertion
about source maps at a pole is required. -/
theorem bounded_real_target_growth_limit (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (T : ℝ) (hT : 1 < T) (β : ℂ) (hβ : ‖β‖ * T < 1) :
    μH[1] ((F β).eval ⁻¹' (mobius β '' (Complex.ofReal '' Icc (-T) T))) ≤
      μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-T) T)) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖ * T) *
          (mobiusUniversalBound n * (T / 2) ^ ((n : ℝ)⁻¹) /
            (1 - (n : ℝ)⁻¹))) := by
  have hT0 : 0 < T := by linarith
  let b : ℝ := 1 / T
  have hb : 0 < b := by dsimp [b]; positivity
  have hβb : ‖β‖ < b := (lt_div_iff₀ hT0).mpr hβ
  have hq0 : 0 ≤ ‖β‖ / b := div_nonneg (norm_nonneg _) hb.le
  have hq1 : ‖β‖ / b < 1 := (div_lt_one hb).mpr hβb
  have hquot : ContinuousAt (fun r : ℝ => ‖β‖ / r) b :=
    continuousAt_const.div continuousAt_id hb.ne'
  have hfactor : ContinuousAt (fun r : ℝ => seriesPerturbationFactor (‖β‖ / r)) b :=
    (continuousAt_seriesPerturbationFactor _ hq0 hq1).comp hquot
  have hbase : ContinuousAt (fun r : ℝ => 1 / (2 * r)) b :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
  have hpower := hbase.rpow_const (p := (n : ℝ)⁻¹)
    (Or.inl (by positivity : 1 / (2 * b) ≠ 0))
  have hc := hfactor.mul ((hpower.const_mul (mobiusUniversalBound n)).div_const (1 - (n : ℝ)⁻¹))
  have hlimit := ENNReal.tendsto_ofReal hc.tendsto
  have H := ge_of_tendsto
    ((tendsto_const_nhds.add hlimit).mono_left (nhdsWithin_le_nhds : 𝓝[<] b ≤ 𝓝 b))
    (show ∀ᶠ r : ℝ in 𝓝[<] b,
      μH[1] ((F β).eval ⁻¹' (mobius β '' (Complex.ofReal '' Icc (-T) T))) ≤
        μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-T) T)) +
          ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r) *
            (mobiusUniversalBound n * (1 / (2 * r)) ^ ((n : ℝ)⁻¹) /
              (1 - (n : ℝ)⁻¹))) from by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds,
        (eventually_gt_nhds hβb).filter_mono nhdsWithin_le_nhds] with r hr hr0 hβr
      exact bounded_real_target_growth n hn F hF hder hcv T r hT hr0 hr β hβr)
  have hb1 : ‖β‖ / b = ‖β‖ * T := by simp [b]
  have hb2 : 1 / (2 * b) = T / 2 := by dsimp [b]; field_simp
  simpa only [Pi.mul_apply, hb1, hb2] using H

end EHP
