module

public import EHP.QuinticTrimmedSlice

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

private theorem integral_two_half_periods (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ θ in (0:ℝ)..Real.pi, F θ) =
      ∫ θ in (0:ℝ)..(Real.pi/2), F θ + F (θ+Real.pi/2) := by
  have hshift : Continuous (fun θ : ℝ => F (θ+Real.pi/2)) := hF.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hshift.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,zero_add,show Real.pi/2+Real.pi/2=Real.pi by ring,
    intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]

/-- Shifting θ by π/2 leaves the cube-root weight fixed and interchanges
the sine and cosine squares. The resulting gain is independent of both phases. -/
theorem quintic_weighted_width_integral (α δ : ℝ) :
    (∫ θ in (0:ℝ)..Real.pi, absSinCubeRoot (2*θ+δ)*(1+7/12*Real.sin (5*θ+α)^2)) =
      (31/24)*(∫ θ in (0:ℝ)..Real.pi, absSinCubeRoot (2*θ+δ)) := by
  let W := fun θ : ℝ => absSinCubeRoot (2*θ+δ)
  let F := fun θ : ℝ => W θ*(1+7/12*Real.sin (5*θ+α)^2)
  have hW : Continuous W := continuous_absSinCubeRoot.comp (by fun_prop)
  have hF : Continuous F := hW.mul (by fun_prop)
  have hw (θ : ℝ) : W (θ+Real.pi/2)=W θ := by
    simp only [W,absSinCubeRoot,show 2*(θ+Real.pi/2)+δ=(2*θ+δ)+Real.pi by ring,Real.sin_add_pi,abs_neg]
  have hs (θ : ℝ) : F θ+F (θ+Real.pi/2)=(31/12)*W θ := by
    dsimp only [F]
    rw [hw,show 5*(θ+Real.pi/2)+α=(5*θ+α+Real.pi/2)+2*Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_pi_div_two]
    linear_combination (7/12)*W θ*Real.sin_sq_add_cos_sq (5*θ+α)
  have hf := integral_two_half_periods F hF
  simp_rw [hs] at hf
  rw [intervalIntegral.integral_const_mul] at hf
  have hw' := integral_two_half_periods W hW
  simp_rw [hw, ←two_mul] at hw'
  rw [intervalIntegral.integral_const_mul] at hw'
  change (∫ θ in (0:ℝ)..Real.pi, F θ) = (31/24)*(∫ θ in (0:ℝ)..Real.pi, W θ)
  linarith only [hf,hw']

/-- An integrated perturbation bound for both phases and any nonnegative
first coefficient. The strictly positive trim parameter may be chosen
as small as three times its square root whenever the coefficient is positive. -/
theorem quintic_phase_area_trim_lower (α β f η : ℝ) (hf : 0 ≤ f) (hη : 0 < η)
    (hsmall : 9*f ≤ η^2) :
    ENNReal.ofReal ((31/24)*(∫ θ in (0:ℝ)..Real.pi, absSinCubeRoot (2*θ+(α+β))) -
      2*η*Real.pi) ≤ quinticPhaseArea α β f 1 := by
  let W := fun θ : ℝ => absSinCubeRoot (2*θ+(α+β))*(1+7/12*Real.sin (5*θ+α)^2)
  let F := fun θ : ℝ => W θ-2*η
  have hW : Continuous W := (continuous_absSinCubeRoot.comp
    (by fun_prop : Continuous (fun θ : ℝ => 2*θ+(α+β)))).mul (by fun_prop)
  have hF : Continuous F := hW.sub continuous_const
  have hpos : Continuous (fun θ => max (F θ) 0) := hF.max continuous_const
  have harea : (∫⁻ θ in Icc (0:ℝ) Real.pi, ENNReal.ofReal (max (F θ) 0)) ≤
      quinticPhaseArea α β f 1 := by
    unfold quinticPhaseArea
    apply lintegral_mono
    intro θ
    change ENNReal.ofReal (max (F θ) 0) ≤ _
    rcases le_total 0 (F θ) with h|h
    · rw [max_eq_left h]
      simpa only [F,W,add_assoc] using quintic_height_width_trimmed α β f θ η hf hη hsmall
    · rw [max_eq_right h,ENNReal.ofReal_zero]
      exact bot_le
  rw [←ofReal_integral_eq_lintegral_ofReal hpos.integrableOn_Icc
    (Filter.Eventually.of_forall (fun θ => le_max_right (F θ) 0)),
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le] at harea
  have hmono := intervalIntegral.integral_mono_on (μ:=volume) Real.pi_pos.le
    (hF.intervalIntegrable _ _) (hpos.intervalIntegrable _ _) (fun θ _ => le_max_left (F θ) 0)
  have he : (∫ θ in (0:ℝ)..Real.pi, F θ) =
      (31/24)*(∫ θ in (0:ℝ)..Real.pi, absSinCubeRoot (2*θ+(α+β)))-2*η*Real.pi := by
    dsimp only [F]
    rw [intervalIntegral.integral_sub (hW.intervalIntegrable _ _) (g:=fun _ : ℝ=>2*η) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [W]
    rw [quintic_weighted_width_integral]
    ring
  rw [←he]
  exact (ENNReal.ofReal_le_ofReal hmono).trans harea

/-- Uniform small-coefficient part of the second quintic area estimate. -/
theorem quintic_phase_area_to_one_over_676 (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/676)) :
    ENNReal.ofReal (5/2) < quinticPhaseArea α β f 1 := by
  have hsmall : 9*f ≤ (3/26:ℝ)^2 := by linarith only [hf.2]
  have h := quintic_phase_area_trim_lower α β f (3/26) hf.1 (by norm_num) hsmall
  apply lt_of_lt_of_le _ h
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
  linarith only [quintic_sine_width_integral (α+β),Real.pi_lt_d2]

end EHP
