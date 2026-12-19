module

public import EHP.QuarticInverseCoefficients
public import EHP.FirstExteriorEnergy
public import EHP.Deformation.FirstExcessMass
public import EHP.QuarticCircleMass
public import EHP.QuarticBetaCertificate

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal

namespace EHP

/-- A lower bound for the first source-deformation energy in terms of
the ordinary coefficients of an arbitrary centered monic quartic. -/
theorem quartic_first_exterior_energy (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    (9 * Real.pi / 32) * ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ ^ 2 ≤
      sourceCoefficientExcess p 4 (fun _ => deformationQuotient p) 1 := by
  have hn : 0 < p.natDegree := by omega
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn hcv
  have hge (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) := (hg t ht).1
  obtain ⟨H, hH0, _hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn g hg0 hga hge
  have hHe (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) := (hH t ht).1
  have Henergy := first_exterior_coefficient_energy p hp (by omega) hcv
    g H hg0 hga hge hH0 hHa hHe
  rw [hd, quartic_exterior_sqrt_coefficient p hp hd hc g H hg0 hga hge hH0 hHa hHe] at Henergy
  norm_num only [Nat.cast_ofNat] at Henergy
  convert! Henergy using 2; ring

/-- Both the actual critical-value diameter and the first exterior
coefficient are retained in the quartic circle comparison. -/
theorem quartic_coefficient_mass_bound (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    length p + ENNReal.ofReal ((9 * Real.pi / 32) *
      ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ ^ 2) +
      ENNReal.ofReal ((29 / 20 : ℝ) *
        (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹)) ≤
      ENNReal.ofReal (mobiusUniversalBound 4) := by
  have Hmass := length_add_first_excess_diameter_le_of_line_bound 4 (by norm_num)
    (29 / 20) (by norm_num) (by
      intro q hq hdq _hc hpair w₀ u hu hline
      have H := (quartic_line_comparison q hq hdq hpair w₀ u hu hline).le
      rw [sqrt_sqrt_eq_rpow_quarter _ (div_nonneg Metric.diam_nonneg (by norm_num))] at H
      exact H) p hp hd hc hcv
  norm_num only [Nat.cast_ofNat] at Hmass ⊢
  apply le_trans _ Hmass
  gcongr
  exact quartic_first_exterior_energy p hp hd hc (fun ζ hζ => (hcv ζ hζ).le)

theorem quartic_coefficient_mass_bound_real (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    (length p).toReal + (9 * Real.pi / 32) *
      ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ ^ 2 +
      (29 / 20 : ℝ) * (Metric.diam (criticalValues p) / 2) ^ ((4 : ℝ)⁻¹) ≤
      mobiusUniversalBound 4 := by
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (quartic_coefficient_mass_bound p hp hd hc hcv)
  have hU : 0 ≤ mobiusUniversalBound 4 := by
    have H0 := quartic_circle_mass_bound_real p hp hd hc hcv
    exact le_trans (by positivity) H0
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨(length_lt_top p (by omega)).ne, ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (length_lt_top p (by omega)).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hU] at H
  exact H

end EHP
