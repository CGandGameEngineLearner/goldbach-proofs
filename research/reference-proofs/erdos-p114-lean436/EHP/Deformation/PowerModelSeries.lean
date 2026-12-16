module

public import EHP.Deformation.PowerFlowCoefficients
public import EHP.Deformation.NormalizedCoefficientParseval

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace EHP

set_option maxHeartbeats 1000000

theorem lemniscate_X_pow (n : ℕ) (hn : 0 < n) :
    lemniscate (X ^ n : ℂ[X]) = sphere (0 : ℂ) 1 := by
  ext z
  simp only [mem_lemniscate, eval_pow, eval_X, norm_pow, mem_sphere, dist_zero_right]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne'

theorem circleNormalizedPolynomial_power (n : ℕ) (β : ℂ) (a : ℝ) (ha : a ≠ 0) :
    circleNormalizedPolynomial (X ^ n) β a = X ^ n - C (star β) := by
  apply Polynomial.funext
  intro z
  rw [circleNormalizedPolynomial_eval, natDegree_X_pow]
  simp only [eval_pow, eval_X, eval_sub, eval_C, mul_pow, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (ofReal_ne_zero.mpr ha)), one_mul]

theorem length_power_sub_C_of_norm_eq (n : ℕ) (hn : 0 < n) (c : ℂ) (r : ℝ)
    (hr : 0 < r) (hc : ‖c‖ = r) :
    length (X ^ n - C c) = length (X ^ n - C (r : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hv : ‖c / (r : ℂ)‖ = 1 := by
    rw [norm_div, hc, norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']
  obtain ⟨v, hvpow⟩ := IsAlgClosed.exists_pow_nat_eq (c / (r : ℂ)) hn
  have hv1 : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hvpow, hv])
  have he : (X ^ n - C c).comp (C v * X + C 0) =
      C (c / (r : ℂ)) * (X ^ n - C (r : ℂ)) := by
    simp only [sub_comp, pow_comp, X_comp, C_comp, C_0, add_zero, mul_pow,
      ← map_pow, hvpow, mul_sub, ← C_mul, div_mul_cancel₀ _ hrC]
  calc
    _ = length ((X ^ n - C c).comp (C v * X + C 0)) := (length_comp_affine _ hv1 0).symm
    _ = _ := by rw [he, length_mul_unit _ hv]

theorem power_source_coefficient_energy (n k : ℕ) (hn : 0 < n) :
    (∫⁻ z in lemniscate (X ^ n : ℂ[X]), ENNReal.ofReal
      (‖(sourceSqrtCoefficient n (fun _ => deformationQuotient (X ^ n)) k).eval z‖ ^ 2)
      ∂(μH[1] : Measure ℂ)) = ENNReal.ofReal (2 * Real.pi * modelSourceCoefficient n k ^ 2) := by
  rw [lemniscate_X_pow n hn]
  have he : (∫⁻ z in sphere (0 : ℂ) 1, ENNReal.ofReal
      (‖(sourceSqrtCoefficient n (fun _ => deformationQuotient (X ^ n)) k).eval z‖ ^ 2)
      ∂(μH[1] : Measure ℂ)) =
      ∫⁻ _z in sphere (0 : ℂ) 1, ENNReal.ofReal (modelSourceCoefficient n k ^ 2)
        ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun isClosed_sphere.measurableSet
    intro z hz
    rw [sourceSqrtCoefficient_power n k hn]
    simp only [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, norm_real,
      Real.norm_eq_abs, abs_of_pos (modelSourceCoefficient_pos n k hn),
      show ‖z‖ = 1 from by simpa only [mem_sphere, dist_zero_right] using hz,
      one_pow, mul_one]
  rw [he, lintegral_const, Measure.restrict_apply_univ, unitCircle_measure,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

theorem power_model_length_series (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    length (X ^ n - C (r : ℂ)) = ENNReal.ofReal ((1 - r ^ 2) ^ ((n : ℝ)⁻¹)) *
      ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
        ENNReal.ofReal (2 * Real.pi * modelSourceCoefficient n k ^ 2) := by
  have hn0 : 0 < n := by omega
  let F : ℂ → ℂ[X] := fun _ => X ^ n
  have hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) := by
    intro β hβ
    refine ⟨monic_X_pow n, natDegree_X_pow n, ?_⟩
    simp only [IsCentered, F, natDegree_X_pow, coeff_X_pow, ite_eq_right (by omega : n - 1 ≠ n)]
  have hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β := by
    intro j β hβ
    simpa only [F, power_deformation_remainder n hn0, coeff_zero] using hasDerivAt_const β ((X ^ n : ℂ[X]).coeff j)
  have hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1 := by
    intro ζ hζ
    have hmul : (n : ℂ) * ζ ^ (n - 1) = 0 := by
      simpa only [IsCriticalPoint, F, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X] using hζ
    have hz : ζ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hn0.ne'))
    simp only [F, eval_pow, eval_X, hz, zero_pow hn0.ne', norm_zero, zero_le_one]
  obtain ⟨R, hrR, hR1⟩ := exists_between hr1
  have hR : 0 < R := hr.trans hrR
  obtain ⟨Φ, hΦ0, hΦ, hcomp, han, hinj⟩ :=
    exists_univalent_source_flow_on_ball n hn F hF hder hcv R hR hR1
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hP := source_polynomial_coefficient_parseval n hn F R hR hR1 Φ
    (fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩)
    (fun j β hβ => hder j β (hsub hβ)) hΦ0 hΦ hcomp han hinj r hr hrR
  simp only [F, power_source_coefficient_energy n _ hn0] at hP
  have hN := normalized_angular_average n hn0 F r hr.le hr1 (fun _ => natDegree_X_pow n)
  have hnorm (θ : ℝ) : ‖circleMap (0 : ℂ) r θ‖ = r := by
    simpa only [mem_sphere, dist_zero_right, abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  have hlen (θ : ℝ) : length (circleNormalizedPolynomial (F (circleMap 0 r θ)) (circleMap 0 r θ)
      (circleNormalizationScale n (circleMap 0 r θ))) = length (X ^ n - C (r : ℂ)) := by
    have ha := (circleNormalizationScale_spec n hn0 (circleMap 0 r θ) (by rw [hnorm]; exact hr1)).1
    rw [show F (circleMap 0 r θ) = X ^ n from rfl, circleNormalizedPolynomial_power n _ _ ha.ne']
    exact length_power_sub_C_of_norm_eq n hn0 _ r hr (by simpa only [norm_star] using hnorm θ)
  simp_rw [hlen] at hN
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    mul_comm (length _), ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity : ENNReal.ofReal (2 * Real.pi) ≠ 0) ENNReal.ofReal_ne_top,
    one_mul, hP] at hN
  exact hN

end EHP
