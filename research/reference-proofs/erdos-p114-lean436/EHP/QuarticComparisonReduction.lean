module

public import EHP.QuarticSymmetries
public import EHP.Certificates.ParameterRanges

@[expose] public section

noncomputable section

namespace EHP

/-- This property is a quantitative line comparison, not the EHP circle theorem. -/
def QuarticNormalizedComparison (ζ : ℂ) : Prop :=
  ∀ w₀ : ℂ, (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
    affineLineDeficit (quarticCentered ζ) w₀ (ζ / (‖ζ‖ : ℂ))

theorem QuarticNormalizedComparison.conjugate {ζ : ℂ}
    (h : QuarticNormalizedComparison ζ) : QuarticNormalizedComparison (star ζ) := by
  intro w₀
  have H := h (star w₀)
  have he := quarticCentered_deficit_conjugate ζ (star w₀)
  rw [star_star] at he
  rw [he, norm_star]
  exact H

theorem QuarticNormalizedComparison.neg {ζ : ℂ} (hζ : ζ ≠ 0)
    (h : QuarticNormalizedComparison ζ) : QuarticNormalizedComparison (-ζ) := by
  intro w₀
  have H := h (w₀ + 16 * ζ / 3)
  have he := quarticCentered_deficit_neg ζ (w₀ + 16 * ζ / 3) hζ
  rw [add_sub_cancel_right] at he
  rw [he, norm_neg]
  exact H

theorem quarticComparison_of_three_charts
    (hcharts : ∀ sheet : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      QuarticNormalizedComparison (quarticChartValue ⟨sheet.val, by omega⟩ t))
    (ζ : ℂ) (ν : ℝ) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (heq : ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0) :
    QuarticNormalizedComparison ζ := by
  have hζ := quartic_parameter_root_ne_zero ν ζ heq
  obtain ⟨s, hs, t, ht, hc⟩ := quartic_parameter_equation_cover_full ν hν ζ heq
  have H : QuarticNormalizedComparison (s * ζ) := by
    rcases hc with hc | hc | hc | hc
    · rw [hc]
      exact hcharts 0 t ht
    · rw [hc]
      exact hcharts 1 t ht
    · rw [hc]
      exact hcharts 2 t ht
    · have Hbase : QuarticNormalizedComparison (quarticChartValue 2 t) := hcharts 2 t ht
      have H := Hbase.conjugate
      rw [← quarticChartValue_conjugate] at H
      simpa only [hc, quarticChartValue] using H
  rcases hs with rfl | rfl
  · simpa only [one_mul] using H
  · have H' : QuarticNormalizedComparison (-ζ) := by simpa only [neg_one_mul] using H
    simpa only [neg_neg] using H'.neg (neg_ne_zero.mpr hζ)

end EHP
