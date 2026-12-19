module

public import EHP.AntipodalMeanSeries
public import EHP.ChordBoundaryMass

@[expose] public section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace EHP

/-- Truncating after J terms gives a guaranteed contribution to the
circle mean, independently of the locations of the two endpoints. -/
def antipodalPartialMean (n J : ℕ) : ℝ :=
  ∑ j∈range J, pochhammerCoefficient (((n:ℝ)⁻¹)/2) j^2

theorem antipodalPartialMean_nonneg (n J : ℕ) : 0≤antipodalPartialMean n J :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem length_add_antipodal_mean_le (n : ℕ) (hn : 2≤n) (J : ℕ) (L : ℝ)
    (hL : 0≤L) (hline : CollinearLineBound n L)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hc : IsCentered p) (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) :
    (length p).toReal + L * (diam (criticalValues p)/2)^(n:ℝ)⁻¹ * antipodalPartialMean n J ≤
      mobiusUniversalBound n := by
  obtain ⟨F,h0,hF,hder⟩ := exists_global_mobius_polynomial_flow n hn p hp hd hc
    (fun ζ hζ => (hu ζ hζ).le)
  have hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖=1 := by simpa only [h0] using hu
  have hd0 : 2≤(F 0).natDegree := by rw [h0,hd]; exact hn
  obtain ⟨a,ha,b,hb,hD⟩ := compact_diameter_pair _
    (criticalValues_finite (F 0) (by omega)).isCompact (criticalValues_nonempty_of_two_le _ hd0)
  have hne : a≠b := by
    rintro rfl
    rw [sub_self,norm_zero,h0] at hD
    exact hpos.ne hD
  have h := mean_boundary_deficit_with_pair_kernel n hn L hL (by
    rintro q hq hdq hcq ⟨v,hv,w,hw,hvw⟩ w₀ u hdir hcol
    exact (collinear_line_deficit_of_diameter n (by omega) L hline q hq hdq hcq
      ((dist_pos.mpr hvw).trans_le (dist_le_diam_of_mem
        (criticalValues_finite q (by omega)).isCompact.isBounded hv hw)) w₀ u hdir hcol).le)
    F hF hder hcv a b ha hb hne
  have hunit (v : ℂ) (hv : v∈criticalValues (F 0)) : ‖v‖=1 := by
    obtain ⟨ζ,hζ,rfl⟩ := hv
    exact hcv ζ hζ
  have hk := mobius_pair_mean_series_lower a b (hunit _ ha) (hunit _ hb) (n:ℝ)⁻¹ (by positivity) J
  have hm := (mul_le_mul' (le_refl _) hk).trans h
  have hmass := mobius_boundary_mass_bound n hn F hF hder hcv
  rw [hD,h0] at hm
  rw [h0] at hmass
  let m := L*(diam (criticalValues p)/2)^(n:ℝ)⁻¹
  have hm0 : 0≤m := mul_nonneg hL (Real.rpow_nonneg (half_pos hpos).le _)
  change ENNReal.ofReal m * ENNReal.ofReal (antipodalPartialMean n J) ≤ _ at hm
  rw [←ENNReal.ofReal_mul hm0] at hm
  have htotal := (add_le_add (le_add_right (le_refl (length p))) hm).trans hmass
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
  rw [ENNReal.toReal_add (length_lt_top p (by omega)).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg hm0 (antipodalPartialMean_nonneg n J)),
    ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n hn)] at hreal
  exact hreal

end EHP
