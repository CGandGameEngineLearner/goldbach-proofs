module

public import EHP.NonicMaximizerDiameter

@[expose] public section
noncomputable section

open Polynomial Metric

namespace EHP

/-- The power of the exterior radius and the beta factor at degree nine
suffice to control the error up to the lower endpoint of the coefficient cover. -/
theorem nonic_short_arc_length_error (τ : ℝ) (hτ : 0 < τ) (ht : τ ≤ 1/3390) :
    shortArcLengthError 9 τ ≤ 41/50 := by
  obtain ⟨hs₀,hs₁⟩ := large_curved_start_bounds τ hτ (by linarith : τ ≤ 1/1000)
  have hs : (curvedRayStart τ 3)^(10/9:ℝ) ≤ 7/2 := by
    apply (Real.rpow_le_rpow (by linarith only [hs₀]) hs₁ (by norm_num : (0:ℝ)≤10/9)).trans
    apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (by norm_num)
    rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num
  have hb : realBetaIntegral (1/18) (1/2) ≤ 20 := by
    have h := short_arc_beta_bound (1/18) (by norm_num)
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [h,hlog]
  have hh : Real.sqrt 3 ≤ 7/4 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have hr : τ^(8/9:ℝ) ≤ 1/1300 := by
    apply (Real.rpow_le_rpow hτ.le ht (by norm_num : (0:ℝ)≤8/9)).trans
    apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (by norm_num)
    rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (by norm_num : (0:ℝ)≤1/3390)]
    norm_num
  have hcoef : 90*(Real.sqrt 3)^2+2*Real.sqrt 3*(8/5) ≤ 1378/5 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    linarith only [hh]
  have hlin := mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)) hb
    (realBetaIntegral_pos (1/18) (1/2) (by norm_num) (by norm_num)).le (by norm_num))
    hr (Real.rpow_nonneg hτ.le _) (by norm_num)
  have hquad := mul_le_mul
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*τ by positivity))
    hcoef (by positivity) (by positivity)
  unfold shortArcLengthError curvedTailEnergyError
  norm_num only [Nat.cast_ofNat, show (9:ℝ)/3=3 by norm_num,
    show (9:ℝ)⁻¹/2=1/18 by norm_num, show 1-(9:ℝ)⁻¹=8/9 by norm_num,
    show 1+(9:ℝ)⁻¹=10/9 by norm_num]
  linarith only [ht,hlin,hquad]

/-- Strict comparison for every nonic with unit critical values on an arc
of positive half-diameter at most 1/1700. -/
theorem nonic_short_arc_strict_to_middle (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hpos : 0 < diam (criticalValues p)) (hs : diam (criticalValues p)/2 ≤ 1/1700) :
    length p < length (model 9) := by
  refine short_arc_strict_of_chord_energy_error 9 (by decide) (1/1700) (41/50)
    (by norm_num) ?_ (collinear_real_normalized_bound 9 (by decide) _ collinear_line_bound_nine)
    p hp hd hc hu hpos hs
  intro τ hτ hangle hch
  have hsq := pow_le_pow_left₀ hτ.le hangle 2
  have hch' := (div_le_iff₀ (by positivity : 0 < 1+τ^2)).mp hch
  have ht : τ ≤ 1/3390 := by linarith only [hsq,hch']
  exact ⟨by linarith only [ht],nonic_short_arc_length_error τ hτ ht⟩

/-- Thus the only half-diameters still possible for a centered nonic
maximizer with distinct critical values lie in this one open interval. -/
theorem nonic_maximizer_diameter_interval (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (hm : ∀ q : ℂ[X], q.Monic → q.natDegree = 9 → length q ≤ length p)
    (hpos : 0 < diam (criticalValues p)) :
    1/6 < diam (criticalValues p)/2 ∧ diam (criticalValues p)/2 < (89/100:ℝ)^9 := by
  rcases nonic_maximizer_diameter_alternatives p hp hd hc hm hpos with hs | hl
  · have hu := critical_values_on_unit_circle_of_maximal 9 (by decide) p hp hd hm
    have h := nonic_short_arc_strict_to_middle p hp hd hc
      (fun ζ hζ => hu _ ⟨ζ,hζ,rfl⟩) hpos hs.2.le
    exact False.elim ((not_lt_of_ge (hm (model 9)
      (monic_X_pow_sub_C 1 (by decide : 9 ≠ 0)) (natDegree_X_pow_sub_C (1 : ℂ)))) h)
  · exact hl

end EHP
