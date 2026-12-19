module

public import EHP.QuarticCriticalDiameter
public import EHP.QuarticComparisonReduction

@[expose] public section

noncomputable section

open Polynomial

namespace EHP

theorem normalized_direction_of_real_multiple (ζ u : ℂ) (hζ : ζ ≠ 0) (hu : ‖u‖ = 1)
    (t : ℝ) (he : ζ = u * (t : ℂ)) :
    ζ / (‖ζ‖ : ℂ) = u ∨ ζ / (‖ζ‖ : ℂ) = -u := by
  have ht : t ≠ 0 := by
    intro h
    apply hζ
    simp only [he, h, Complex.ofReal_zero, mul_zero]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hnorm : ‖ζ‖ = |t| := by
    rw [he, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, he]
  by_cases hpos : 0 ≤ t
  · left
    rw [abs_of_nonneg hpos]
    exact mul_div_cancel_right₀ _ htc
  · right
    rw [abs_of_neg (lt_of_not_ge hpos), Complex.ofReal_neg]
    field_simp

theorem criticalValues_normalized_line (p : ℂ[X]) (a b w₀ u : ℂ) (ha : a ≠ 0)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    criticalValues (affineNormalizedPolynomial p a b) ⊆
      Set.range (fun t : ℝ => (a ^ p.natDegree)⁻¹ * w₀ +
        normalizedTargetDirection p.natDegree a u * (t : ℂ)) := by
  rintro w ⟨ζ, hζ, rfl⟩
  have hpζ := (affineNormalizedPolynomial_critical p a b ζ ha).mp hζ
  have hz : ζ ∈ (fun z : ℂ => a * z + b) ⁻¹' affineRealInverse p w₀ u :=
    hline ⟨a * ζ + b, hpζ, rfl⟩
  rw [← affineNormalizedPolynomial_real_inverse p a b w₀ u ha] at hz
  exact hz

theorem quartic_normal_form_direction (q : ℂ[X]) (ζ k w₀ u : ℂ) (hζ : ζ ≠ 0)
    (hu : ‖u‖ = 1) (hq : q = quarticG ζ + C k)
    (hline : criticalValues q ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    ζ / (‖ζ‖ : ℂ) = u ∨ ζ / (‖ζ‖ : ℂ) = -u := by
  have h₀ : IsCriticalPoint q (-1) := by
    rw [hq]
    simpa only [IsCriticalPoint, derivative_add, derivative_C, add_zero] using
      (quarticG_critical_points ζ (-1)).mpr (Or.inl rfl)
  have h₁ : IsCriticalPoint q 1 := by
    rw [hq]
    simpa only [IsCriticalPoint, derivative_add, derivative_C, add_zero] using
      (quarticG_critical_points ζ 1).mpr (Or.inr (Or.inl rfl))
  obtain ⟨t₀, he₀⟩ := hline ⟨-1, h₀, rfl⟩
  obtain ⟨t₁, he₁⟩ := hline ⟨1, h₁, rfl⟩
  have hd : q.eval 1 - q.eval (-1) = 16 * ζ / 3 := by
    rw [hq]
    simp only [eval_add, eval_C, add_sub_add_right_eq_sub, quarticG_value_difference]
  have he : ζ = u * (((3 / 16 : ℝ) * (t₁ - t₀) : ℝ) : ℂ) := by
    push_cast
    linear_combination -(3 / 16 : ℂ) * (he₁ - he₀ + hd)
  exact normalized_direction_of_real_multiple ζ u hζ hu _ he

theorem quarticCentered_from_normal_form (q : ℂ[X]) (ζ k : ℂ)
    (hq : q = quarticG ζ + C k) :
    quarticCentered ζ = q.comp (X + C (ζ / 3)) + C (-((quarticG ζ).eval (-1) + k)) := by
  rw [hq]
  simp only [add_comp, C_comp, quarticCentered]
  simp only [map_neg, map_add]
  ring

theorem quarticCentered_deficit_from_normal_form (q : ℂ[X]) (ζ k w₀ u : ℂ)
    (hq : q = quarticG ζ + C k) :
    affineLineDeficit (quarticCentered ζ) (w₀ - ((quarticG ζ).eval (-1) + k)) u =
      affineLineDeficit q w₀ u := by
  rw [quarticCentered_from_normal_form q ζ k hq, sub_eq_add_neg,
    affineLineDeficit_add_C, affineLineDeficit_comp_translate]

theorem quartic_normal_form_deficit_bound (q : ℂ[X]) (ζ k w₀ u : ℂ)
    (hq : q = quarticG ζ + C k) (hζ : ζ ≠ 0) (hu : ‖u‖ = 1)
    (hline : criticalValues q ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ)))
    (H : QuarticNormalizedComparison ζ) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) * affineLineDeficit q w₀ u := by
  have H' := H (w₀ - ((quarticG ζ).eval (-1) + k))
  have he := quartic_normal_form_direction q ζ k w₀ u hζ hu hq hline
  rcases he with he | he
  · rw [he, quarticCentered_deficit_from_normal_form q ζ k w₀ u hq] at H'
    exact H'
  · obtain ⟨hm, hd, _⟩ := quarticCentered_normalization ζ
    rw [he, affineLineDeficit_neg_direction _ hm (by rw [hd]; norm_num) _ u hu,
      quarticCentered_deficit_from_normal_form q ζ k w₀ u hq] at H'
    exact H'

end EHP
