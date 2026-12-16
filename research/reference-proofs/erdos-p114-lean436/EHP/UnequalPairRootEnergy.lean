module

public import EHP.EllipticIntegralBound
public import EHP.UpperHalfPlaneEnergy

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

theorem unequal_unit_pair_root_energy_lower (t : ℝ) (ht : 0 < t) :
    ENNReal.ofReal (2*t/(1+t+Real.sqrt t)) ≤
      weightedRootEnergy (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) := by
  have hpoint :
      (∫⁻ y in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (t*(Real.sin θ)^2 /
          ((1+t)*Real.cosh y+(1-t)*Real.cos θ))) ≤
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (‖Complex.sinh ((y : ℂ)+(θ : ℂ)*Complex.I)/2‖^2 *
          weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ)
            (ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I))) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact ENNReal.ofReal_le_ofReal (elliptic_weighted_density_lower t y θ ht hy hθ)
  have h := (elliptic_double_integral_lower t ht).trans hpoint
  have hs : 2 * ENNReal.ofReal (t*Real.pi/(1+t+Real.sqrt t)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect
        (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z) := by
    apply le_trans _ (elliptic_pair_energy_integral_lower t)
    simpa only [mul_comm] using mul_le_mul_left h 2
  have htgt : ENNReal.ofReal (2*t/(1+t+Real.sqrt t)) =
      (ENNReal.ofReal Real.pi)⁻¹ * (2*ENNReal.ofReal (t*Real.pi/(1+t+Real.sqrt t))) := by
    rw [← ENNReal.ofReal_inv_of_pos Real.pi_pos,
      show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
    congr 1
    field_simp
  rw [htgt]
  unfold weightedRootEnergy
  simpa only [mul_comm] using mul_le_mul_left hs (ENNReal.ofReal Real.pi)⁻¹

theorem unequal_pair_root_energy_lower (t : ℝ) (ht : 0 < t) (a b : ℂ) :
    ENNReal.ofReal ((2*t/(1+t+Real.sqrt t))*‖a-b‖) ≤
      weightedRootEnergy (![a,b] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) := by
  by_cases hab : a = b
  · subst b
    simp
  · have hd : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have he : (![a,b] : Fin 2 → ℂ) =
        fun j => (b-a)*(![0,1] : Fin 2 → ℂ) j+a := by
      funext j
      fin_cases j <;> simp
    rw [he, weightedRootEnergy_affine _ _ _ _ hd, norm_sub_rev,
      mul_comm (2*t/(1+t+Real.sqrt t)), ENNReal.ofReal_mul (norm_nonneg _)]
    simpa only [mul_comm] using
      mul_le_mul_left (unequal_unit_pair_root_energy_lower t ht) (ENNReal.ofReal ‖b-a‖)

end EHP
