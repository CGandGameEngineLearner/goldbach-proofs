module

public import EHP.CurvedRayPhase
public import EHP.CurvedRayEndpoints

@[expose] public section

noncomputable section

open Real Complex Set MeasureTheory Filter
open scoped Topology

namespace EHP

def curvedRayKernelBound (v m : ℝ) : ℝ :=
  1+1/v+(1+Real.pi*m/2)/min (v-1) 1

/-- The full one-arm comparison, including both cutoff changes and the
integrable endpoint singularity. This is the scalar kernel estimate
used before summing the inverse coefficients. -/
theorem curvedRay_one_arm_bound (R τ v m : ℝ)
    (hR : 0 < R) (hτ : 0 < τ) (hv : 1 < v) (hsmall : τ*R ≤ 1/2) :
    let s := curvedRayStart τ R
    IntervalIntegrable (curvedRayIntegrand τ v m) volume s (1/τ) ∧
      ‖(∫ r in s..(1/τ), curvedRayIntegrand τ v m r) -
        ((∫ r in Ioi R, r^(-1-v) : ℝ) : ℂ)‖ ≤
          τ*s^(1-v)*curvedRayKernelBound v |m| := by
  dsimp only
  let s := curvedRayStart τ R
  obtain ⟨hs, hsR, hRT, _⟩ := curvedRayStart_bounds τ R hτ hR hsmall
  have hst : s < 1/τ := hsR.trans_lt hRT
  obtain ⟨hiE, hE⟩ := curvedRayIntegrand_error_integral τ v m s hτ hv hs hst
  have hcP : ContinuousOn (fun r : ℝ => ((r^(-1-v) : ℝ) : ℂ)) (uIcc s (1/τ)) := by
    rw [uIcc_of_le hst.le]
    intro r hr
    exact (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const r (-1-v) (Or.inl (hs.trans_le hr.1).ne'))).continuousWithinAt
  have hiP := hcP.intervalIntegrable (μ := volume)
  have hiC : IntervalIntegrable (curvedRayIntegrand τ v m) volume s (1/τ) := by
    have hh := hiE.add hiP
    simpa only [sub_add_cancel] using hh
  refine ⟨hiC, ?_⟩
  rw [intervalIntegral.integral_sub hiC hiP, intervalIntegral.integral_ofReal] at hE
  have hiS : IntegrableOn (fun r : ℝ => r^(-1-v)) (Ioi s) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hs
  have heST := intervalIntegral.integral_Ioi_sub_Ioi hiS hst.le
  have heSR := intervalIntegral.integral_Ioi_sub_Ioi hiS hsR
  have he : (∫ r in s..(1/τ), r^(-1-v)) - (∫ r in Ioi R, r^(-1-v)) =
      (∫ r in s..R, r^(-1-v)) - (∫ r in Ioi (1/τ), r^(-1-v)) := by linarith
  have hdecomp : (∫ r in s..(1/τ), curvedRayIntegrand τ v m r) -
      ((∫ r in Ioi R, r^(-1-v) : ℝ) : ℂ) =
      ((∫ r in s..(1/τ), curvedRayIntegrand τ v m r) -
        ((∫ r in s..(1/τ), r^(-1-v) : ℝ) : ℂ)) +
        ((∫ r in s..R, r^(-1-v) : ℝ) : ℂ) -
        ((∫ r in Ioi (1/τ), r^(-1-v) : ℝ) : ℂ) := by
    have hh := congrArg Complex.ofReal he
    push_cast at hh
    linear_combination hh
  obtain ⟨_, hsmallEnd⟩ := curvedRay_endpoint_integral_bound τ R v hτ hR hv hsmall
  obtain ⟨_, hlargeEnd⟩ := curvedRay_infinite_tail_bound τ s v hτ hs hv hst.le
  have hsmallNonneg : 0 ≤ ∫ r in s..R, r^(-1-v) :=
    intervalIntegral.integral_nonneg hsR (fun r hr => Real.rpow_nonneg (hs.trans_le hr.1).le _)
  have hlargeNonneg : 0 ≤ ∫ r in Ioi (1/τ), r^(-1-v) :=
    setIntegral_nonneg measurableSet_Ioi
      (fun r hr => Real.rpow_nonneg ((one_div_pos.mpr hτ).trans hr).le _)
  rw [hdecomp]
  calc
    _ ≤ ‖(∫ r in s..(1/τ), curvedRayIntegrand τ v m r) -
        ((∫ r in s..(1/τ), r^(-1-v) : ℝ) : ℂ)‖ +
        ‖((∫ r in s..R, r^(-1-v) : ℝ) : ℂ)‖ +
        ‖((∫ r in Ioi (1/τ), r^(-1-v) : ℝ) : ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖(∫ r in s..(1/τ), curvedRayIntegrand τ v m r) -
        ((∫ r in s..(1/τ), r^(-1-v) : ℝ) : ℂ)‖ +
        (∫ r in s..R, r^(-1-v)) + (∫ r in Ioi (1/τ), r^(-1-v)) := by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hsmallNonneg, abs_of_nonneg hlargeNonneg]
    _ ≤ (1+Real.pi*|m|/2)*τ*s^(1-v)/min (v-1) 1 +
        τ*s^(1-v) + τ*s^(1-v)/v := by gcongr
    _ = _ := by unfold curvedRayKernelBound; ring

end EHP
