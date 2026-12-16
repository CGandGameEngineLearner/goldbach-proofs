module

public import EHP.ChordBoundaryMass
public import EHP.OcticShortArcEstimate

@[expose] public section
noncomputable section
open Polynomial Metric
open scoped ENNReal

namespace EHP

/-- Beyond half-diameter 7/12 the mean line deficit alone exceeds the model gap. -/
theorem octic_large_diameter_strict_from_seven_twelfths (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=8) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hδ : 7/12 ≤ diam (criticalValues p)/2) : length p < length (model 8) := by
  let δ := diam (criticalValues p)/2
  have hpos : 0 < diam (criticalValues p) := by linarith only [hδ]
  have hmono := chord_mean_contribution_mono 8 (by decide)
    (show (7/12:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    ⟨(half_pos hpos).le,half_diam_unit_criticalValues_le_one p hu⟩ hδ
  have hroot : (93484/100000:ℝ) ≤ (7/12:ℝ)^(8:ℝ)⁻¹ := by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (Real.rpow_nonneg (by norm_num) _)
    rw [← Real.rpow_natCast ((7/12:ℝ) ^ (8:ℝ)⁻¹) 8,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 7/12)]
    norm_num
  have hlower : (72713/100000:ℝ) ≤ (77/100)*(δ^(8:ℝ)⁻¹*chordMeanFactor 8 δ) := by
    calc
      _ ≤ (77/100)*((93484/100000)*chordMeanFactor 8 (7/12)) := by norm_num [chordMeanFactor]
      _ ≤ (77/100)*((7/12:ℝ)^(8:ℝ)⁻¹*chordMeanFactor 8 (7/12)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot
          (by norm_num [chordMeanFactor])) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by norm_num)
  have upper := length_add_chord_mean_le 8 (by decide) (77/100) (by norm_num)
    collinear_line_bound_eight p hp hd hc hu hpos
  change (length p).toReal + (77/100)*δ^(8:ℝ)⁻¹*chordMeanFactor 8 δ ≤ _ at upper
  by_contra! bad
  have hmodel := ENNReal.toReal_mono (length_lt_top p (by omega)).ne bad
  linarith only [hlower,upper,octic_universal_gap,hmodel]

end EHP
