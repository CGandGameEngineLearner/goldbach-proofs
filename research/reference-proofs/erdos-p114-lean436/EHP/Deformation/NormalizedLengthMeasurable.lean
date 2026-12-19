module

public import EHP.PolynomialFamilyLength
public import EHP.Deformation.NormalizedFlow

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory
open scoped ENNReal NNReal

namespace EHP

theorem circleNormalizedPolynomial_coeff (p : ℂ[X]) (β : ℂ) (a : ℝ) (j : ℕ) :
    (circleNormalizedPolynomial p β a).coeff j =
      (a : ℂ) ^ p.natDegree * ((a : ℂ)⁻¹ ^ j * p.coeff j) -
        if j = 0 then star β else 0 := by
  simp only [circleNormalizedPolynomial, affineNormalizedPolynomial, map_zero, add_zero,
    coeff_sub, coeff_C_mul, comp_C_mul_X_coeff, inv_pow, inv_inv, coeff_C]
  ring

theorem continuousOn_normalized_mobius_length (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (fun ξ : ℂ => length
      (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ)))) (sphere (0 : ℂ) 1) := by
  let a : ℝ := (1 - r ^ 2) ^ ((n : ℝ)⁻¹)
  have hnorm (ξ : ℂ) (hξ : ξ ∈ sphere (0 : ℂ) 1) : ‖(r : ℂ) * ξ‖ = r := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
      show ‖ξ‖ = 1 from by simpa only [mem_sphere, dist_zero_right] using hξ, mul_one]
  have hβ (ξ : ℂ) (hξ : ξ ∈ sphere (0 : ℂ) 1) : (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, hnorm ξ hξ] using hr1
  have hscale (ξ : ℂ) (hξ : ξ ∈ sphere (0 : ℂ) 1) :
      circleNormalizationScale n ((r : ℂ) * ξ) = a := by
    simp only [circleNormalizationScale, hnorm ξ hξ, a]
  have hspec (ξ : ℂ) (hξ : ξ ∈ sphere (0 : ℂ) 1) :=
    normalized_mobius_flow_spec n hn F hF hder hcv _ (hβ ξ hξ)
  apply continuousOn_length_of_coefficients _ _ n (by omega)
    (fun ξ hξ => (hspec ξ hξ).1) (fun ξ hξ => (hspec ξ hξ).2.1)
  intro j
  have hcF : ContinuousOn (fun ξ : ℂ => (F ((r : ℂ) * ξ)).coeff j) (sphere (0 : ℂ) 1) :=
    (show ContinuousOn (fun β => (F β).coeff j) (ball (0 : ℂ) 1) from
      fun β h => (hder j β h).continuousAt.continuousWithinAt).comp
      (continuous_const.mul continuous_id).continuousOn hβ
  have hc : ContinuousOn (fun ξ : ℂ =>
      (a : ℂ) ^ n * ((a : ℂ)⁻¹ ^ j * (F ((r : ℂ) * ξ)).coeff j) -
        if j = 0 then star ((r : ℂ) * ξ) else 0) (sphere (0 : ℂ) 1) := by
    split_ifs <;> fun_prop
  apply hc.congr
  intro ξ hξ
  dsimp only
  rw [circleNormalizedPolynomial_coeff, hscale ξ hξ, (hF _ (hβ ξ hξ)).2.1]

theorem aemeasurable_normalized_mobius_length (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    AEMeasurable (fun ξ : ℂ => length
      (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ))))
      ((μH[1] : Measure ℂ).restrict (sphere (0 : ℂ) 1)) :=
  (continuousOn_normalized_mobius_length n hn F hF hder hcv r hr hr1).aemeasurable
    isClosed_sphere.measurableSet

end EHP
