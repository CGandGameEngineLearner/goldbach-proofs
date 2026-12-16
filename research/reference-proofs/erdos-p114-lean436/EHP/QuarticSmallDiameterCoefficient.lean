module

public import EHP.QuarticCoefficientDiameter

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set

namespace EHP

theorem three_unit_values_sum_lower (v₁ v₂ v₃ : ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδu : δ ≤ 1 / 15)
    (hv1 : ‖v₁‖ = 1) (hv2 : ‖v₂‖ = 1) (hv3 : ‖v₃‖ = 1)
    (h12 : ‖v₁ - v₂‖ ≤ 2 * δ) (h13 : ‖v₁ - v₃‖ ≤ 2 * δ)
    (h23 : ‖v₂ - v₃‖ ≤ 2 * δ) :
    (149 / 50 : ℝ) ≤ ‖v₁ + v₂ + v₃‖ := by
  have hi : ‖v₁ + v₂ + v₃‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 + ‖v₁ - v₃‖ ^ 2 + ‖v₂ - v₃‖ ^ 2 =
      3 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + ‖v₃‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im]
    ring
  rw [hv1, hv2, hv3] at hi
  have H12 := pow_le_pow_left₀ (norm_nonneg _) h12 2
  have H13 := pow_le_pow_left₀ (norm_nonneg _) h13 2
  have H23 := pow_le_pow_left₀ (norm_nonneg _) h23 2
  have Hδ := pow_le_pow_left₀ hδ hδu 2
  nlinarith [norm_nonneg (v₁ + v₂ + v₃)]

/-- Small critical-value diameter forces a nontrivial fourth exterior
coefficient. This proof uses the algebraic quartic invariant bound. -/
theorem quartic_small_diameter_coefficient_lower (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : Metric.diam (criticalValues p) / 2 ≤ (1 / 15 : ℝ)) :
    (73 / 200 : ℝ) ≤ ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ := by
  obtain ⟨s, t, hroots, _hA, _hB⟩ := centered_quartic_critical_parameters p hp hd hc
  have hne : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hcrit (ζ : ℂ) (hζ : ζ ∈ ({s, t, -s - t} : Multiset ℂ)) : IsCriticalPoint p ζ :=
    (mem_roots hne).mp (by simpa only [hroots] using hζ)
  have hs := hcrit s (by simp)
  have ht := hcrit t (by simp)
  have hu := hcrit (-s - t) (by simp)
  let δ := Metric.diam (criticalValues p) / 2
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have hbound (ζ η : ℂ) (hζ : IsCriticalPoint p ζ) (hη : IsCriticalPoint p η) :
      ‖p.eval ζ - p.eval η‖ ≤ 2 * δ := by
    have H := Metric.dist_le_diam_of_mem (criticalValues_finite p (by omega)).isBounded
      (show p.eval ζ ∈ criticalValues p from ⟨ζ, hζ, rfl⟩)
      (show p.eval η ∈ criticalValues p from ⟨η, hη, rfl⟩)
    rw [dist_eq_norm] at H
    dsimp only [δ]
    linarith
  have HS := three_unit_values_sum_lower (p.eval s) (p.eval t) (p.eval (-s - t)) δ hδ0 hδ
    (hcv s hs) (hcv t ht) (hcv (-s - t) hu)
    (hbound s t hs ht) (hbound s (-s - t) hs hu) (hbound t (-s - t) ht hu)
  have Hsum : (149 / 50 : ℝ) ≤ ‖(p.derivative.roots.map p.eval).sum‖ := by
    rw [hroots]
    simpa [add_assoc] using HS
  have Hcoeff := quartic_quadratic_coefficient_diameter p hp hd hc
  have he : (p.derivative.roots.map p.eval).sum / 8 =
      (3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128) - (p.coeff 2) ^ 2 / 128 := by
    rw [quartic_sum_critical_values p hp hd hc]
    ring
  have Hnorm := norm_sub_le (3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128)
    ((p.coeff 2) ^ 2 / 128)
  rw [← he] at Hnorm
  simp only [norm_div, norm_pow] at Hnorm
  norm_num only [norm_ofNat] at Hnorm
  linarith

end EHP
