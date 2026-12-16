module

public import EHP.Deformation.NormalizedBoundaryLimit
public import EHP.Deformation.BoundaryCritical

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate

namespace EHP

theorem tendsto_coefficients_of_toFn (n : ℕ) (F : ℂ → ℂ[X])
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (l : Filter ℂ)
    (hF : ∀ᶠ β in l, (F β).Monic ∧ (F β).natDegree = n)
    (hlim : Tendsto (fun β => Polynomial.toFn n (F β)) l (𝓝 (Polynomial.toFn n p)))
    (j : ℕ) : Tendsto (fun β => (F β).coeff j) l (𝓝 (p.coeff j)) := by
  have H := ((continuous_monicFromCoefficients_coeff n j).tendsto
    (Polynomial.toFn n p)).comp hlim
  rw [monicFromCoefficients_toFn_of_degree p n hp hd] at H
  apply H.congr'
  filter_upwards [hF] with β hβ
  simp only [Function.comp_apply,
    monicFromCoefficients_toFn_of_degree (F β) n hβ.1 hβ.2]

theorem unit_mul_conj (ξ : ℂ) (hξ : ‖ξ‖ = 1) : ξ * conj ξ = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hξ]
  norm_num

theorem mobius_antipodal_value (ξ : ℂ) (hξ : ‖ξ‖ = 1) :
    mobius ξ (-conj ξ) = -conj ξ / 2 := by
  have he : 1 - ξ * (-conj ξ) = 2 := by
    rw [mul_neg, unit_mul_conj ξ hξ]
    norm_num
  simp only [mobius, he]

/-- The affine line in the boundary limit is exactly the line appearing
in the manuscript, with a unit direction and its nearest point to zero. -/
theorem limiting_line_parametrization (ξ : ℂ) (hξ : ‖ξ‖ = 1) :
    range (fun t : ℝ => -conj ξ / 2 + conj (I * ξ) * (t : ℂ)) =
      {w : ℂ | (ξ * w).re = -(1 / 2 : ℝ)} := by
  have hmul := unit_mul_conj ξ hξ
  have hne : ξ ≠ 0 := by intro h; simp only [h, norm_zero] at hξ; norm_num at hξ
  have hu : ξ * conj (I * ξ) = -I := by
    rw [map_mul, conj_I]
    calc
      ξ * (-I * conj ξ) = -I * (ξ * conj ξ) := by ring
      _ = -I := by rw [hmul, mul_one]
  have hc : ξ * (-conj ξ / 2) = -(1 / 2 : ℂ) := by
    rw [← mul_div_assoc, mul_neg, hmul, neg_div]
  have he (t : ℝ) : ξ * (-conj ξ / 2 + conj (I * ξ) * (t : ℂ)) =
      -(1 / 2 : ℂ) - I * (t : ℂ) := by
    rw [mul_add, ← mul_assoc, hc, hu]
    ring
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    change (ξ * (-conj ξ / 2 + conj (I * ξ) * (t : ℂ))).re = _
    rw [he]
    norm_num
  · intro hw
    refine ⟨-(ξ * w).im, ?_⟩
    apply mul_left_cancel₀ hne
    rw [he]
    apply Complex.ext
    · simpa using hw.symm
    · simp

/-- The renormalized circle-to-line limit for the global Mobius family.
The limit is a genuine coefficient limit and the deficit is defined by
the actual Hausdorff lengths of affine-line truncations. -/
theorem exists_mobius_boundary_length_limit (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
        (𝓝 (Polynomial.toFn n p)) ∧
      (∀ ζ, IsCriticalPoint p ζ → (ξ * p.eval ζ).re = -(1 / 2 : ℝ)) ∧
      Tendsto (fun β => (1 - ‖β‖ ^ 2) ^ (-(n : ℝ)⁻¹) *
        ((length (model n)).toReal -
          (length (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β))).toReal))
        (𝓝[ball (0 : ℂ) 1] ξ)
        (𝓝 (affineLineDeficit p (-conj ξ / 2) (conj (I * ξ)))) := by
  obtain ⟨p, hp, hd, hcenter, hc, hline⟩ :=
    exists_mobius_boundary_polynomial_on_line n hn F hF hder hcv ξ hξ hpole
  refine ⟨p, hp, hd, hcenter, hc, hline, ?_⟩
  have hcoeff := tendsto_coefficients_of_toFn n F p hp hd (𝓝[ball (0 : ℂ) 1] ξ)
    (by filter_upwards [self_mem_nhdsWithin] with β hβ; exact ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hc
  have hv : ‖-conj ξ‖ = 1 := by simpa only [norm_neg, norm_conj] using hξ
  have hvpole : 1 - ξ * (-conj ξ) ≠ 0 := by
    rw [mul_neg, unit_mul_conj ξ hξ]
    norm_num
  have H := tendsto_normalized_mobius_length_difference F p hp (by rwa [hd])
    (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1.trans hd.symm, (hF β hβ).2.2⟩)
    ξ hξ hcoeff (-conj ξ) hv hvpole
  simpa only [hd, mobius_antipodal_value ξ hξ] using H

/-- Radial specialization of the full boundary limit. -/
theorem radial_normalized_mobius_length_limit (n : ℕ) (F : ℂ → ℂ[X])
    (ξ : ℂ) (hξ : ‖ξ‖ = 1) (D : ℝ)
    (hlim : Tendsto (fun β => (1 - ‖β‖ ^ 2) ^ (-(n : ℝ)⁻¹) *
      ((length (model n)).toReal -
        (length (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β))).toReal))
      (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 D)) :
    Tendsto (fun r : ℝ => (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) *
      ((length (model n)).toReal -
        (length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
          (circleNormalizationScale n ((r : ℂ) * ξ)))).toReal))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 D) := by
  have hcont : Tendsto (fun r : ℝ => (r : ℂ) * ξ) (𝓝 1) (𝓝 ξ) := by
    simpa only [ofReal_one, one_mul] using (Complex.continuous_ofReal.tendsto 1).mul_const ξ
  have ht : Tendsto (fun r : ℝ => (r : ℂ) * ξ) (𝓝[Ioo (0 : ℝ) 1] 1)
      (𝓝[ball (0 : ℂ) 1] ξ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [mem_ball, dist_zero_right, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1, hξ, mul_one] using hr.2
  apply (hlim.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hr.1, hξ, mul_one]

end EHP
