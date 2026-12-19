module

public import EHP.PolynomialAngularCount
public import EHP.RootEnumeration

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

set_option maxHeartbeats 1000000 in
/-- Averaging the missing intersections over target directions produces
exactly the projected triangle defect of all roots, counted with multiplicity. -/
theorem ae_linewise_root_defect (P : ℂ[X]) (hn : 0 < P.natDegree)
    (ξ : Fin P.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) :
    ∀ᵐ θ : ℝ, ∀ᵐ h : ℝ,
      (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        (P.natDegree : ℝ≥0∞) - polynomialAngularCount P φ θ h) =
      ∫⁻ x : ℝ, ENNReal.ofReal
        (directionalRootDefect ξ (Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) := by
  filter_upwards [polynomialAngularCount_ae_le_reordered P hn,
    ae_polynomial_sourceLine_angle_integral P hn] with θ hN harg
  filter_upwards [hN, harg, ae_source_lines_miss_roots P (ne_zero_of_natDegree_gt hn) θ]
    with h hNh harg hmiss
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  let J := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hNm : Measurable (fun φ => polynomialAngularCount P φ θ h) := by
    simpa only [Function.comp_def] using!
      (measurable_polynomialAngularCount P).comp
        (show Measurable (fun φ : ℝ => (φ, (θ, h))) by fun_prop)
  have hc : (∫⁻ _φ in J, (P.natDegree : ℝ≥0∞)) =
      (P.natDegree : ℝ≥0∞) * ENNReal.ofReal Real.pi := by
    simp only [lintegral_const, Measure.restrict_apply_univ, J, Real.volume_Ioo]
    congr 2
    ring
  have hfin : (∫⁻ φ in J, polynomialAngularCount P φ θ h) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (lintegral_mono_ae (ae_restrict_of_ae hNh))
    rw [hc]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  have harg' : (∫⁻ φ in J, polynomialAngularCount P φ θ h) =
      ∫⁻ x : ℝ, ENNReal.ofReal
        |(∑ j, u / (u * ((x : ℂ) + (h : ℂ) * Complex.I) - ξ j)).im| := by
    change (∫⁻ φ in J, targetAngleCount _ φ) = _
    rw [harg]
    apply lintegral_congr
    intro x
    rw [root_enumeration_directional_logarithmic_derivative P ξ hξ u _ (hmiss x)]
  change (∫⁻ φ in J, (P.natDegree : ℝ≥0∞) - polynomialAngularCount P φ θ h) = _
  rw [lintegral_sub hNm hfin (ae_restrict_of_ae hNh), hc, harg']
  exact (lintegral_directionalRootDefect ξ u h hu
    (root_enumeration_line_offset_ne P ξ hξ u h hu hmiss)).symm

end EHP
