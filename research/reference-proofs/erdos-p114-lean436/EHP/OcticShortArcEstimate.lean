module

public import EHP.OcticCircleDiameter

@[expose] public section
noncomputable section
open Polynomial Metric

namespace EHP

theorem octic_short_arc_length_error (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/2889) :
    shortArcLengthError 8 τ ≤ 77/100 := by
  obtain ⟨hs₀,hs₁⟩ := large_curved_start_bounds τ hτ (by linarith)
  have hs : (curvedRayStart τ 3)^(9/8:ℝ) ≤ 69/20 := by
    apply (Real.rpow_le_rpow (by linarith only [hs₀]) hs₁ (by norm_num : (0:ℝ)≤9/8)).trans
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8,←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num
  have hb : realBetaIntegral (1/16) (1/2) ≤ 18 := by
    have h := short_arc_beta_bound (1/16) (by norm_num)
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : Real.sqrt (8/3) ≤ 49/30 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤8/3)]
  have hr : τ^(7/8:ℝ) ≤ 15/16000 := by
    apply (Real.rpow_le_rpow hτ.le ht (by norm_num : (0:ℝ)≤7/8)).trans
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8,←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2889)]
    norm_num
  have hcoef : 80*(Real.sqrt (8/3))^2+2*Real.sqrt (8/3)*(8/5) ≤ 219 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤8/3)]
    linarith only [hh]
  have hlin := mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)) hb
    (realBetaIntegral_pos (1/16) (1/2) (by norm_num) (by norm_num)).le (by norm_num))
    hr (Real.rpow_nonneg hτ.le _) (by norm_num)
  have hquad := mul_le_mul
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*τ by positivity))
    hcoef (by positivity) (by positivity)
  unfold shortArcLengthError curvedTailEnergyError
  norm_num only [Nat.cast_ofNat,show (8:ℝ)⁻¹/2=1/16 by norm_num,
    show 1-(8:ℝ)⁻¹=7/8 by norm_num,show 1+(8:ℝ)⁻¹=9/8 by norm_num]
  linarith only [ht,hlin,hquad]

theorem octic_short_arc_strict_to_1445 (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hs : diam (criticalValues p)/2 ≤ 1/1445) :
    length p < length (model 8) := by
  refine short_arc_strict_of_chord_energy_error 8 (by decide) (1/1445) (77/100)
    (by norm_num) ?_ (collinear_real_normalized_bound 8 (by decide) _ collinear_line_bound_eight)
    p hp hd hc hu hpos hs
  intro τ hτ hangle hch
  have hsq := pow_le_pow_left₀ hτ.le hangle 2
  have hch' := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp hch
  have ht : τ≤1/2889 := by linarith only [hsq,hch']
  exact ⟨by linarith only [ht],octic_short_arc_length_error τ hτ ht⟩

end EHP
