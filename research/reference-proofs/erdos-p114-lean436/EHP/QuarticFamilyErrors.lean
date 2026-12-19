module

public import EHP.QuarticErrorConstants
public import EHP.Deformation.BoundedIntervalComparison
public import EHP.Deformation.StraightTailComparison

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal

namespace EHP

theorem quartic_universal_energy_nonneg :
    0 ≤ mobiusUniversalBound 4/(2*Real.pi)-1 := by
  have hp := Real.pi_pos
  have hbeta := realBetaIntegral_pos (3/8) (3/8) (by norm_num) (by norm_num)
  have he : mobiusUniversalBound 4/(2*Real.pi)-1 = 4/realBetaIntegral (3/8) (3/8) := by
    rw [mobiusUniversalBound_beta 4 (by norm_num)]
    norm_num only [Nat.cast_ofNat, show (1-(4:ℝ)⁻¹)/2 = 3/8 by norm_num]
    field_simp
    ring
  rw [he]
  positivity

theorem quartic_bounded_interval_comparison (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (τ : ℝ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/72) :
    ((μH[1] ((F ((τ : ℂ)*I)).eval ⁻¹'
        (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Icc (-5/2) (5/2))))).toReal -
      (μH[1] ((fun z : ℂ => z^4) ⁻¹'
        (mobius ((τ : ℂ)*I) '' (Complex.ofReal '' Icc (-5/2) (5/2))))).toReal) -
    ((μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-5/2) (5/2)))).toReal -
      (μH[1] ((fun z : ℂ => z^4) ⁻¹' (Complex.ofReal '' Icc (-5/2) (5/2)))).toReal) ≤ 3/5 := by
  have hb := bounded_interval_relative_length_comparison 4 (by norm_num) F hF hder hcv
    (5/2) τ (by norm_num) hτ (by linarith)
  have he := quartic_bounded_error_endpoint τ hτ hsmall
  norm_num at hb he ⊢
  linarith only [hb, he]

theorem quartic_straight_tail_comparison (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (τ : ℝ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/72) :
    (∫ r in Ioi (5/2:ℝ), twoRayRelativeDensity (F ((τ:ℂ)*I)) r) -
      (∫ r in Ioi (5/2:ℝ), twoRayRelativeDensity (F 0) r) ≤ 9/40 := by
  have hsub : ball (0:ℂ) (2/5:ℝ) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hnorm : ‖(τ:ℂ)*I‖ = τ := by simp [abs_of_nonneg hτ]
  have hb := mobius_straight_tail_comparison 4 (by norm_num) F (2/5) (5/2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun β hβ => ⟨(hF β (hsub hβ)).1, (hF β (hsub hβ)).2.1⟩)
    (hF 0 (mem_ball_self zero_lt_one)).2.2
    (fun j β hβ => hder j β (hsub hβ)) hcv ((τ:ℂ)*I) (by rw [hnorm]; linarith)
  dsimp only at hb
  rw [hnorm] at hb
  have he := quartic_real_tail_error_endpoint τ (mobiusUniversalBound 4/(2*Real.pi)-1)
    hτ hsmall quartic_universal_energy_nonneg quartic_universal_energy_bound
  norm_num at hb he ⊢
  linarith only [hb, he]

end EHP

