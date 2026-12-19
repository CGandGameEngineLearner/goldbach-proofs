module

public import EHP.NonicLineComparison
public import EHP.NonicBetaBounds
public import EHP.DegreeTenShortArc
public import EHP.ShortArcDiameterTransfer

@[expose] public section
noncomputable section

open Polynomial Metric
open scoped ENNReal

namespace EHP

/-- The mean line deficit alone proves strict comparison whenever it
exceeds the difference between the universal bound and the model length. -/
theorem strict_circle_length_of_line_contribution (n : ℕ) (hn : 2 ≤ n)
    (L : ℝ) (hL : 0 ≤ L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hgap : mobiusUniversalBound n <
      (length (model n)).toReal + L * (diam (criticalValues p)/2)^(n:ℝ)⁻¹) :
    length p < length (model n) := by
  have upper := collinear_circle_mass n hn L hL hline p hp hd hc hu
  have hdrop : length p + ENNReal.ofReal (L * (diam (criticalValues p)/2)^(n:ℝ)⁻¹) ≤
      ENNReal.ofReal (mobiusUniversalBound n) :=
    (add_le_add (le_add_right le_rfl) le_rfl).trans upper
  have hfin := (length_lt_top p (by omega)).ne
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdrop
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hL (Real.rpow_nonneg (div_nonneg diam_nonneg (by norm_num)) _)),
    ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n hn)] at h
  by_contra! hbad
  linarith only [h, hgap, ENNReal.toReal_mono hfin hbad]

theorem nonic_short_arc_cutoff : ShortArcCutoff 9 (1/3601) (41/50) := by
  apply shortArcCutoff_of_parameter_bound 9 (by decide) (1/3601) (41/50) (1/7200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : ((1/7200:ℝ)^(8/9:ℝ))^9 = (1/7200:ℝ)^8 := by
    rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/7200)]
    norm_num [Real.rpow_natCast]
  have hr : (1/7200:ℝ)^(8/9:ℝ) ≤ 1/2500 := by
    apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (by norm_num)
    rw [hp]
    norm_num
  norm_num only [Nat.cast_ofNat, show 1-(9:ℝ)⁻¹=8/9 by norm_num,
    show Real.sqrt 9 = 3 by norm_num]
  linarith only [hr]

theorem nonic_short_arc_strict (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hpos : 0 < diam (criticalValues p)) (hsmall : diam (criticalValues p)/2 ≤ 1/3601) :
    length p < length (model 9) :=
  short_arc_strict_of_chord_cutoff 9 (by decide) _ _ nonic_short_arc_cutoff
    (collinear_real_normalized_bound 9 (by decide) _ collinear_line_bound_nine)
    p hp hd hc hu hpos hsmall

theorem nonic_large_diameter_strict (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : (89/100:ℝ)^9 ≤ diam (criticalValues p)/2) :
    length p < length (model 9) := by
  apply strict_circle_length_of_line_contribution 9 (by decide) (41/50) (by norm_num)
    collinear_line_bound_nine p hp hd hc hu
  have h := Real.rpow_le_rpow (by norm_num : 0 ≤ (89/100:ℝ)^9) hδ
    (show 0 ≤ (9:ℝ)⁻¹ by norm_num)
  rw [show ((89/100:ℝ)^9)^(9:ℝ)⁻¹ = 89/100 from
    Real.pow_rpow_inv_natCast (by norm_num) (by decide : 9 ≠ 0)] at h
  norm_num only [Nat.cast_ofNat]
  linarith only [nonic_universal_gap, h]

end EHP
