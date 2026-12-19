module

public import EHP.QuarticCentered
public import EHP.CriticalValueAffine

@[expose] public section

noncomputable section

open Polynomial

namespace EHP

theorem quarticG_natDegree (ζ : ℂ) : (quarticG ζ).natDegree = 4 := by
  have H := (quarticCentered_normalization ζ).2.1
  simpa only [quarticCentered, natDegree_sub_C, natDegree_comp_translate] using H

theorem quarticG_critical_diameter (ζ : ℂ) (ν : ℝ)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (heq : ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0) :
    Metric.diam (criticalValues (quarticG ζ)) = 16 * ‖ζ‖ / 3 := by
  have hζ := quartic_parameter_root_ne_zero ν ζ heq
  have hd : (quarticG ζ).eval 1 - (quarticG ζ).eval (-1) ≠ 0 := by
    rw [quarticG_value_difference]
    exact div_ne_zero (mul_ne_zero (by norm_num) hζ) (by norm_num)
  have hr : ((quarticG ζ).eval ζ - (quarticG ζ).eval (-1)) /
      ((quarticG ζ).eval 1 - (quarticG ζ).eval (-1)) = (ν : ℂ) := by
    rw [quarticG_value_ratio ζ hζ]
    exact (quartic_ratio_equation ζ ν hζ).mpr heq
  have hv := (div_eq_iff hd).mp hr
  have h₀ : (quarticG ζ).eval (-1) ∈ criticalValues (quarticG ζ) :=
    ⟨-1, (quarticG_critical_points ζ (-1)).mpr (Or.inl rfl), rfl⟩
  have h₁ : (quarticG ζ).eval 1 ∈ criticalValues (quarticG ζ) :=
    ⟨1, (quarticG_critical_points ζ 1).mpr (Or.inr (Or.inl rfl)), rfl⟩
  have H := diameter_eq_of_segment_bounds (criticalValues (quarticG ζ))
    (criticalValues_finite _ (by rw [quarticG_natDegree]; norm_num)) _ _ h₀ h₁
    (by
      rintro v ⟨z, hz, rfl⟩
      rcases (quarticG_critical_points ζ z).mp hz with rfl | rfl | rfl
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
      · exact ⟨ν, hν, by linear_combination hv⟩)
  rw [H, dist_comm, dist_eq_norm, quarticG_value_difference, norm_div, norm_mul]
  norm_num

theorem quartic_normal_form_diameter (p : ℂ[X]) (a b ζ k : ℂ) (ha : a ≠ 0)
    (hn : p.natDegree = 4)
    (hq : affineNormalizedPolynomial p a b = quarticG ζ + C k)
    (ν : ℝ) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (heq : ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0) :
    Metric.diam (criticalValues p) = ‖a‖ ^ 4 * (16 * ‖ζ‖ / 3) := by
  have H := criticalValues_diam_affineNormalizedPolynomial p a b ha
  rw [hq, criticalValues_diam_add_C, quarticG_critical_diameter ζ ν hν heq, hn] at H
  have hpow : ‖a‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr ha)
  calc
    Metric.diam (criticalValues p) = ‖a‖ ^ 4 * ((‖a‖ ^ 4)⁻¹ * Metric.diam (criticalValues p)) :=
      (mul_inv_cancel_left₀ hpow _).symm
    _ = _ := by rw [← H]

end EHP
