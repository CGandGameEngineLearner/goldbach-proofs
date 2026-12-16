module

public import EHP.QuarticMiddleDiameter

@[expose] public section

noncomputable section

open Polynomial Complex Metric
open scoped ENNReal

namespace EHP

/-- A smaller cutoff is available when only strictness, rather than the
larger scale-dependent gap, is needed in the adjoining short-arc proof. -/
theorem quartic_middle_fixed_gap (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδl : (16 / 625 : ℝ) ≤ Metric.diam (criticalValues p) / 2)
    (hδu : Metric.diam (criticalValues p) / 2 ≤ (1 / 15 : ℝ)) :
    (1 / 400 : ℝ) < (length (model 4)).toReal - (length p).toReal := by
  have Hcoeff := quartic_small_diameter_coefficient_lower p hp hd hc hcv hδu
  have hpi : (314 / 100 : ℝ) ≤ Real.pi := by
    convert! Real.pi_gt_d2.le using 1; norm_num
  have HE : (47 / 400 : ℝ) < (9 * Real.pi / 32) *
      ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ ^ 2 := by
    calc
      (47 / 400 : ℝ) < (9 * (314 / 100) / 32) * (73 / 200) ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  let δ := Metric.diam (criticalValues p) / 2
  let t : ℝ := δ ^ ((4 : ℝ)⁻¹)
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
  have ht : 0 ≤ t := Real.rpow_nonneg hδ0 _
  have ht4 : t ^ 4 = δ := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0]
    norm_num
  have htmin : (2 / 5 : ℝ) ≤ t := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) ht
    rw [ht4]
    convert! hδl using 1; norm_num
  have Hmass := quartic_coefficient_mass_bound_real p hp hd hc hcv
  have Hgap := quartic_universal_model_gap
  change (length p).toReal + _ + (29 / 20 : ℝ) * t ≤ mobiusUniversalBound 4 at Hmass
  linarith

theorem quartic_diameter_ge_improved_cutoff_strict (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1)
    (hδ : (16 / 625 : ℝ) ≤ Metric.diam (criticalValues p) / 2) :
    length p < length (model 4) := by
  by_cases hlarge : (1 / 15 : ℝ) ≤ Metric.diam (criticalValues p) / 2
  · exact quartic_large_diameter_strict p hp hd hc hcv hlarge
  · have H := quartic_middle_fixed_gap p hp hd hc hcv hδ (le_of_not_ge hlarge)
    have Hreal : (length p).toReal < (length (model 4)).toReal := by linarith
    exact (ENNReal.toReal_lt_toReal (length_lt_top p (by omega)).ne
      (length_lt_top (model 4) (by
        change 0 < (X ^ 4 - C (1 : ℂ)).natDegree
        rw [natDegree_X_pow_sub_C]
        norm_num)).ne).mp Hreal

end EHP
