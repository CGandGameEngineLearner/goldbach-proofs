module

public import EHP.QuarticLineNormalization

@[expose] public section

noncomputable section

open Polynomial

namespace EHP

theorem quartic_scale_inequality (r s L : ℝ) (hr : 0 < r) (hs : 0 < s)
    (H : (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * s))) * (r⁻¹ * L)) :
    (29 / 20 : ℝ) * Real.sqrt (Real.sqrt (r ^ 4 * (16 * s / 3) / 2)) < L := by
  let v := Real.sqrt (Real.sqrt (8 * s / 3))
  have hv : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hgamma : Real.sqrt (Real.sqrt (3 / (8 * s))) = v⁻¹ := by
    rw [show 3 / (8 * s) = (8 * s / 3)⁻¹ by field_simp]
    rw [Real.sqrt_inv, Real.sqrt_inv]
  have hroot : Real.sqrt (Real.sqrt (r ^ 4 * (16 * s / 3) / 2)) = r * v := by
    have he : r ^ 4 * (16 * s / 3) / 2 = (r ^ 2) ^ 2 * (8 * s / 3) := by ring
    rw [he, Real.sqrt_mul (sq_nonneg (r ^ 2)), Real.sqrt_sq (sq_nonneg r),
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hdiv : (29 / 20 : ℝ) < L / (r * v) := by
    rw [hgamma] at H
    convert H using 1; field_simp
  rw [hroot]
  exact (lt_div_iff₀ (mul_pos hr hv)).mp hdiv

/-- The full quartic line theorem follows from the normalized parameter
comparison. The latter is an explicit remaining certificate obligation. -/
theorem quartic_line_comparison_of_normalized
    (hall : ∀ ζ : ℂ, ∀ ν ∈ Set.Icc (0 : ℝ) 1,
      ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0 →
        QuarticNormalizedComparison ζ)
    (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 4)
    (hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y)
    (w₀ u : ℂ) (hu : ‖u‖ = 1)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    (29 / 20 : ℝ) * Real.sqrt (Real.sqrt (Metric.diam (criticalValues p) / 2)) <
      affineLineDeficit p w₀ u := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨a, b, ζ, k, ha, hζ, hq, ν, hν, heq⟩ :=
    quartic_collinear_normalization p hp hn hpair w₀ u hu0 hline
  have H := quartic_normal_form_deficit_bound (affineNormalizedPolynomial p a b) ζ k
    ((a ^ p.natDegree)⁻¹ * w₀) (normalizedTargetDirection p.natDegree a u) hq hζ
    (normalizedTargetDirection_norm _ a u ha hu)
    (criticalValues_normalized_line p a b w₀ u ha hline) (hall ζ ν hν heq)
  rw [affineLineDeficit_normalized p hp (by rw [hn]; norm_num) a b w₀ u ha hu] at H
  have hd := quartic_normal_form_diameter p a b ζ k ha hn hq ν hν heq
  rw [hd]
  exact quartic_scale_inequality ‖a‖ ‖ζ‖ (affineLineDeficit p w₀ u)
    (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hζ) H

theorem quartic_line_comparison_of_charts
    (hcharts : ∀ sheet : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      QuarticNormalizedComparison (quarticChartValue ⟨sheet.val, by omega⟩ t))
    (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 4)
    (hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y)
    (w₀ u : ℂ) (hu : ‖u‖ = 1)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    (29 / 20 : ℝ) * Real.sqrt (Real.sqrt (Metric.diam (criticalValues p) / 2)) <
      affineLineDeficit p w₀ u :=
  quartic_line_comparison_of_normalized (quarticComparison_of_three_charts hcharts)
    p hp hn hpair w₀ u hu hline

end EHP
