module

public import EHP.QuarticSmallDiameterCoefficient
public import EHP.QuarticCoefficientMass
public import EHP.QuarticLargeDiameter

@[expose] public section

noncomputable section

open Polynomial Complex Metric
open scoped ENNReal

namespace EHP

theorem quartic_middle_diameter_gap (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδl : (128 / 4097 : ℝ) ≤ Metric.diam (criticalValues p) / 2)
    (hδu : Metric.diam (criticalValues p) / 2 ≤ (1 / 15 : ℝ)) :
    (3 / 40 : ℝ) * (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) <
      (length (model 4)).toReal - (length p).toReal := by
  have Hcoeff := quartic_small_diameter_coefficient_lower p hp hd hc hcv hδu
  have hpi : (314 / 100 : ℝ) ≤ Real.pi := by
    convert! Real.pi_gt_d2.le using 1; norm_num
  have HE : (47 / 400 : ℝ) < (9 * Real.pi / 32) *
      ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ ^ 2 := by
    calc
      (47 / 400 : ℝ) < (9 * (314 / 100) / 32) * (73 / 200) ^ 2 := by norm_num
      _ ≤ _ := by
        gcongr
  let δ := Metric.diam (criticalValues p) / 2
  let t : ℝ := δ ^ ((4 : ℝ)⁻¹)
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have ht : 0 ≤ t := Real.rpow_nonneg hδ0 _
  have ht4 : t ^ 4 = δ := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0]
    norm_num
  have hsmall : (21 / 50 : ℝ) < t := by
    apply lt_of_pow_lt_pow_left₀ 4 ht
    rw [ht4]
    exact lt_of_lt_of_le (by norm_num) hδl
  have Hmass := quartic_coefficient_mass_bound_real p hp hd hc hcv
  have Hgap := quartic_universal_model_gap
  change (length p).toReal + _ + (29 / 20 : ℝ) * t ≤ mobiusUniversalBound 4 at Hmass
  change (3 / 40 : ℝ) * t < _
  linarith

/-- The complete quartic comparison above the short-arc cutoff. The
remaining positive diameters below this cutoff require a separate proof. -/
theorem quartic_diameter_ge_cutoff_gap (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : (128 / 4097 : ℝ) ≤ Metric.diam (criticalValues p) / 2) :
    (3 / 40 : ℝ) * (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) <
      (length (model 4)).toReal - (length p).toReal := by
  by_cases hlarge : (1 / 15 : ℝ) ≤ Metric.diam (criticalValues p) / 2
  · exact quartic_large_diameter_gap p hp hd hc hcv hlarge
  · exact quartic_middle_diameter_gap p hp hd hc hcv hδ (le_of_not_ge hlarge)

theorem quartic_diameter_ge_cutoff_strict (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : (128 / 4097 : ℝ) ≤ Metric.diam (criticalValues p) / 2) :
    length p < length (model 4) := by
  have H := quartic_diameter_ge_cutoff_gap p hp hd hc hcv hδ
  have hnonneg : 0 ≤ (3 / 40 : ℝ) *
      (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) := by positivity
  have Hreal : (length p).toReal < (length (model 4)).toReal := by linarith
  exact (ENNReal.toReal_lt_toReal (length_lt_top p (by omega)).ne
    (length_lt_top (model 4) (by
      change 0 < (X ^ 4 - C (1 : ℂ)).natDegree
      rw [natDegree_X_pow_sub_C]
      norm_num)).ne).mp Hreal

end EHP
