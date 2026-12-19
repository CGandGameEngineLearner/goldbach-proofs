module

public import EHP.Deformation.ShrinkingArcIntegral

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

namespace EHP

theorem exists_uniform_real_length_bound (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n → (length p).toReal ≤ C := by
  obtain ⟨q, hq, hdeg, _, hmax⟩ := exists_length_maximizer n hn
  refine ⟨(length q).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro p hp hd
  exact ENNReal.toReal_mono (length_lt_top q (by omega)).ne (hmax p hp hd)

/-- The negative part of the renormalized boundary deficit has vanishing
integral. The measure is arclength on the actual unit parameter circle. -/
theorem tendsto_negative_boundary_mass (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) :
    Tendsto (fun r : ℝ => ∫⁻ ξ in sphere (0 : ℂ) 1,
      ENNReal.ofReal ((1 - r ^ 2) ^ (-(n : ℝ)⁻¹) *
        ((length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
          (circleNormalizationScale n ((r : ℂ) * ξ)))).toReal - (length (model n)).toReal))
      ∂(μH[1] : Measure ℂ)) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
  classical
  obtain ⟨R, hR, hsupport⟩ := exists_exceptional_direction_support n hn
  obtain ⟨C, hC, hbound⟩ := exists_uniform_real_length_bound n (by omega)
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hfin := criticalValues_finite (F 0) (by rw [(hF 0 h0).2.1]; omega)
  let S := hfin.toFinset
  let q (r : ℝ) (ξ : ℂ) := circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
    (circleNormalizationScale n ((r : ℂ) * ξ))
  have hspec (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (ξ : ℂ) (hξ : ξ ∈ sphere (0 : ℂ) 1) :
      (q r ξ).Monic ∧ (q r ξ).natDegree = n := by
    have hu : ‖ξ‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hξ
    have hβ : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1, hu, mul_one] using hr.2
    have H := normalized_mobius_flow_spec n hn F hF hder hcv _ hβ
    exact ⟨H.1, H.2.1⟩
  apply tendsto_lintegral_shrinking_pole_support S R C ((n : ℝ)⁻¹) hR.le hC
    (by have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
        exact inv_lt_one_of_one_lt₀ hnreal)
  · intro r hr ξ hξ
    apply ENNReal.ofReal_le_ofReal
    have hb := hbound (q r ξ) (hspec r hr ξ hξ).1 (hspec r hr ξ hξ).2
    have ht : 0 ≤ (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) := Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _
    have H := mul_le_mul_of_nonneg_left
      (show (length (q r ξ)).toReal - (length (model n)).toReal ≤ C by
        linarith [ENNReal.toReal_nonneg (a := length (model n))]) ht
    simpa only [q, mul_comm] using! H
  · intro r hr ξ hξ hne
    have ht : 0 < (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _
    have hpos : 0 < (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) *
        ((length (q r ξ)).toReal - (length (model n)).toReal) :=
      ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)
    have hgt : length (model n) < length (q r ξ) := by
      by_contra hnot
      have H := ENNReal.toReal_mono (length_model_lt_top n (by omega)).ne (le_of_not_gt hnot)
      have := mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr H)
      exact (not_le_of_gt hpos) this
    obtain ⟨v, hv, hdist⟩ := hsupport F hF hder hcv r hr.1.le hr.2 ξ
      (by simpa only [mem_sphere, dist_zero_right] using hξ) hgt
    exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨by simpa only [S, Set.Finite.mem_toFinset] using hv,
      ⟨hξ, hdist⟩⟩⟩

end EHP
