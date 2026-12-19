module

public import EHP.CubicConstantIntervals

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace EHP

/-- The width of a quintic slice as a function of the magnitude of its
constant coefficient. The two terms count opposite heights. -/
def quinticMagnitudeWidth (α f θ r : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0 : ℝ),
    let E := cubicEvenSlice 5 α f θ h
    let y := Real.sin (5*θ+α)
    let b := |cubicOddFactor 5 α f θ h|
    (if 0 < E + r^2*y^2 + r*b then (1:ℝ≥0∞) else 0) +
    (if 0 < E + r^2*y^2 - r*b then (1:ℝ≥0∞) else 0)

theorem quintic_slice_eq_magnitude_width_scaled (α β f g θ : ℝ) :
    (∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0) =
      quinticMagnitudeWidth α f θ |g*Real.sin (2*θ+(α+β))| := by
  let F (h : ℝ) : ℝ≥0∞ := if 0 < cubicPhaseTest 5 α β f g θ h then 1 else 0
  have hc : Continuous (fun h => cubicPhaseTest 5 α β f g θ h) := by unfold cubicPhaseTest; fun_prop
  have hm : Measurable F :=
    Measurable.ite (isOpen_lt continuous_const hc).measurableSet measurable_const measurable_const
  change (∫⁻ h, F h) = _
  rw [← lintegral_Ioi_add_comp_neg F, ← lintegral_add_left hm]
  apply lintegral_congr
  intro h
  simpa only [F,show (5:ℝ)-3=2 by norm_num, add_assoc] using
    cubic_opposite_sign_counts 5 α β f g θ h

theorem quintic_slice_eq_magnitude_width (α β f θ : ℝ) :
    (∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0) =
      quinticMagnitudeWidth α f θ |Real.sin (2*θ+(α+β))| := by
  simpa only [one_mul] using quintic_slice_eq_magnitude_width_scaled α β f 1 θ

/-- Directions separated by a right angle have the same absolute constant
coefficient. A single radial variable therefore controls both widths. -/
def quinticPairedWidth (α f θ r : ℝ) : ℝ≥0∞ :=
  quinticMagnitudeWidth α f θ r + quinticMagnitudeWidth α f (θ+Real.pi/2) r

theorem quintic_phase_area_eq_paired_width (α β f : ℝ) :
    quinticPhaseArea α β f 1 =
      ∫⁻ θ in Icc (0:ℝ) (Real.pi/2),
        quinticPairedWidth α f θ |Real.sin (2*θ+(α+β))| := by
  let W (θ : ℝ) := ∫⁻ h : ℝ, if 0 < cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0
  have hc : Continuous (fun t : ℝ × ℝ => cubicPhaseTest 5 α β f 1 t.1 t.2) := by
    unfold cubicPhaseTest; fun_prop
  have hm : Measurable W := (Measurable.ite (isOpen_lt continuous_const hc).measurableSet
    (measurable_const (a := (1:ℝ≥0∞))) (measurable_const (a := (0:ℝ≥0∞)))).lintegral_prod_right
  change (∫⁻ θ in Icc (0:ℝ) Real.pi, W θ) = _
  conv_lhs => rw [show Real.pi=2*(Real.pi/2) by ring, lintegral_Icc_double _ _ (by positivity),
    ← lintegral_add_left hm]
  apply lintegral_congr
  intro θ
  simp only [W,quinticPairedWidth,quintic_slice_eq_magnitude_width,
    show 2*(θ+Real.pi/2)+(α+β)=(2*θ+(α+β))+Real.pi by ring,Real.sin_add_pi,abs_neg]

end EHP
