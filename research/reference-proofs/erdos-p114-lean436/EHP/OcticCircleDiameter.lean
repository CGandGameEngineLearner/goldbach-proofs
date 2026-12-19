module

public import EHP.OcticBetaBounds
public import EHP.OcticLineComparison
public import EHP.NonicCircleDiameter

@[expose] public section
noncomputable section
open Polynomial Metric
namespace EHP

theorem octic_short_arc_cutoff : ShortArcCutoff 8 (1/3201) (77/100) := by
  apply shortArcCutoff_of_parameter_bound 8 (by decide) (1/3201) (77/100) (1/6400)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr : (1/6400:ℝ)^(7/8:ℝ) ≤ 1/2000 := by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 8, ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/6400)]
    norm_num [Real.rpow_natCast]
  have hs : Real.sqrt 8 ≤ 3 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  have hprod := mul_le_mul hs hr (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/6400) _) (by norm_num : (0:ℝ) ≤ 3)
  norm_num only [Nat.cast_ofNat,show 1-(8:ℝ)⁻¹=7/8 by norm_num]
  linarith only [hprod]

theorem octic_short_arc_strict (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0 < diam (criticalValues p)) (hs : diam (criticalValues p)/2 ≤ 1/3201) :
    length p < length (model 8) :=
  short_arc_strict_of_chord_cutoff 8 (by decide) _ _ octic_short_arc_cutoff
    (collinear_real_normalized_bound 8 (by decide) _ collinear_line_bound_eight)
    p hp hd hc hu hpos hs

theorem octic_large_diameter_strict (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hδ : (189/200:ℝ)^8 ≤ diam (criticalValues p)/2) :
    length p < length (model 8) := by
  apply strict_circle_length_of_line_contribution 8 (by decide) (77/100) (by norm_num)
    collinear_line_bound_eight p hp hd hc hu
  have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (189/200:ℝ)^8) hδ
    (show 0 ≤ (8:ℝ)⁻¹ by norm_num)
  rw [show ((189/200:ℝ)^8)^(8:ℝ)⁻¹ = 189/200 from
    Real.pow_rpow_inv_natCast (by norm_num) (by decide : 8 ≠ 0)] at h
  norm_num only [Nat.cast_ofNat]
  linarith only [octic_universal_gap,h]

end EHP
