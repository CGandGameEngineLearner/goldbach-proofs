module

public import EHP.LinewiseRootDefect
public import EHP.PlaneLineCoordinates
public import EHP.RootProjectionAverage

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

set_option maxHeartbeats 1200000 in
/-- The angular mean of the actual target-truncated line deficit is
the integral triangle defect of the complete root multiset. -/
theorem angular_line_deficit_root_integral (P : ℂ[X]) (hp : P.Monic)
    (hn : 0 < P.natDegree) (ξ : Fin P.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ENNReal.ofReal (affineLineDeficit P 0
        (Complex.exp ((φ : ℂ) * Complex.I)))) =
      ∫⁻ z : ℂ, ENNReal.ofReal (rootTriangleDefect ξ z) := by
  let J := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let I := Icc (0 : ℝ) Real.pi
  let M : ℝ → ℝ → ℝ → ℝ≥0∞ := fun φ θ h =>
    (P.natDegree : ℝ≥0∞) - polynomialAngularCount P φ θ h
  let D : ℝ → ℂ → ℝ≥0∞ := fun θ z =>
    ENNReal.ofReal (directionalRootDefect ξ
      (Complex.exp ((θ : ℂ) * Complex.I)) z)
  have hM : Measurable (fun v : ℝ × (ℝ × ℝ) => M v.1 v.2.1 v.2.2) :=
    measurable_const.sub (measurable_polynomialAngularCount P)
  have hM' : Measurable (fun v : (ℝ × ℝ) × ℝ => M v.1.1 v.1.2 v.2) := by
    simpa only [Function.comp_def] using! hM.comp (show Measurable
      (fun v : (ℝ × ℝ) × ℝ => (v.1.1, (v.1.2, v.2))) by fun_prop)
  have hMi : Measurable (fun v : ℝ × ℝ => ∫⁻ h : ℝ, M v.1 v.2 h) :=
    hM'.lintegral_prod_right
  have hD : Measurable (Function.uncurry D) := by
    simpa only [Function.comp_def, Function.uncurry, D] using!
      ENNReal.measurable_ofReal.comp ((measurable_directionalRootDefect ξ).comp
      (show Measurable (fun v : ℝ × ℂ =>
        (Complex.exp ((v.1 : ℂ) * Complex.I), v.2)) by fun_prop))
  have hdouble :
      (∫⁻ φ in J, ENNReal.ofReal (2 * affineLineDeficit P 0
        (Complex.exp ((φ : ℂ) * Complex.I)))) =
      ∫⁻ z : ℂ, ENNReal.ofReal (2 * rootTriangleDefect ξ z) := by
    calc
      _ = ∫⁻ φ in J, ∫⁻ θ in I, ∫⁻ h : ℝ, M φ θ h := by
        apply lintegral_congr
        intro φ
        rw [affineLineDeficit_crofton P hp hn _ _
          (by simp [Complex.norm_exp])]
        simp only [polynomialAngularCount_eq_intersections, M, I]
      _ = ∫⁻ θ in I, ∫⁻ φ in J, ∫⁻ h : ℝ, M φ θ h :=
        lintegral_lintegral_swap hMi.aemeasurable
      _ = ∫⁻ θ in I, ∫⁻ h : ℝ, ∫⁻ φ in J, M φ θ h := by
        apply lintegral_congr
        intro θ
        apply lintegral_lintegral_swap
        apply Measurable.aemeasurable
        simpa only [Function.comp_def, Function.uncurry] using! hM.comp (show Measurable
          (fun v : ℝ × ℝ => (v.1, (θ, v.2))) by fun_prop)
      _ = ∫⁻ θ in I, ∫⁻ h : ℝ, ∫⁻ x : ℝ,
          D θ (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae (ae_linewise_root_defect P hn ξ hξ)]
          with θ hθ
        exact lintegral_congr_ae hθ
      _ = ∫⁻ θ in I, ∫⁻ z : ℂ, D θ z := by
        apply lintegral_congr
        intro θ
        exact lintegral_source_lines_eq_plane _ (hD.comp
          (show Measurable (fun z : ℂ => (θ, z)) by fun_prop)) θ
      _ = ∫⁻ z : ℂ, ∫⁻ θ in I, D θ z :=
        lintegral_lintegral_swap hD.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro z
        exact lintegral_directionalRootDefect_angles ξ z
  have h2 :
      (2 : ℝ≥0∞) * (∫⁻ φ in J, ENNReal.ofReal (affineLineDeficit P 0
        (Complex.exp ((φ : ℂ) * Complex.I)))) =
        2 * ∫⁻ z : ℂ, ENNReal.ofReal (rootTriangleDefect ξ z) := by
    simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat] at hdouble
    rw [lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ (by norm_num)] at hdouble
    exact hdouble
  exact (ENNReal.mul_left_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp (by simpa only [mul_comm] using h2)

end EHP

