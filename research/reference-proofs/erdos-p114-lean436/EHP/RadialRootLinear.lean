module

public import EHP.ExteriorLinearTail
public import EHP.RadialLinearSeries

@[expose] public section

noncomputable section

open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators

namespace EHP

def radialRootLinear (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x r : ℝ) : ℂ :=
  (r^(x-1) : ℝ) *
    ((∑ ν : ZMod m, H (((c/r)^x : ℝ) * ZMod.stdAddChar ν))/(m : ℂ)-1)

theorem radialRootLinear_hasSum (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (c x r : ℝ) (hc : 0 < c) (hx : 0 < x) (hmx : (m : ℝ)*x = 2) (hrc : c < r) :
    HasSum (fun k : ℕ => (radialLinearKernel c x k r : ℂ) *
      (iteratedDeriv (m*(k+1)) H 0 / ((m*(k+1)).factorial : ℂ)))
      (radialRootLinear m H c x r) := by
  have hr : 0 < r := hc.trans hrc
  have hcr : 0 < c/r := div_pos hc hr
  have hq : 0 < (c/r)^x := Real.rpow_pos_of_pos hcr _
  have hq1 : (c/r)^x < 1 := Real.rpow_lt_one hcr.le ((div_lt_one hr).mpr hrc) hx
  have hqc : ‖((c/r)^x : ℝ)‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hq] using hq1
  have hs := (analytic_root_average_sub_one_hasSum m H hHa hH0 (((c/r)^x : ℝ) : ℂ)
    (by simpa only [Complex.norm_real] using hqc)).mul_left ((r^(x-1) : ℝ) : ℂ)
  have he (k : ℕ) : ((c/r)^x : ℝ)^(m*(k+1)) = (c/r)^(2*(k+1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcr.le, ← Real.rpow_natCast (c/r)]
    congr 1
    push_cast
    nlinarith [hmx]
  convert! hs using 1
  ext k
  simp only [radialLinearKernel, Complex.ofReal_mul, Complex.ofReal_pow, ← mul_assoc]
  simp only [← Complex.ofReal_pow, he]

theorem radialRootLinear_continuousOn (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R) :
    ContinuousOn (radialRootLinear m H c x) (Ioi R) := by
  intro r hr
  have hr0 : 0 < r := hc.trans (hRc.trans hr)
  have hcr : 0 < c/r := div_pos hc hr0
  have hq : 0 < (c/r)^x := Real.rpow_pos_of_pos hcr _
  have hq1 : (c/r)^x < 1 :=
    Real.rpow_lt_one hcr.le ((div_lt_one hr0).mpr (hRc.trans hr)) hx
  have hqc : ContinuousAt (fun t : ℝ => (c/t)^x) r :=
    (continuousAt_const.div continuousAt_id hr0.ne').rpow_const (Or.inl hcr.ne')
  have hs (ν : ZMod m) : ContinuousAt
      (fun t : ℝ => H (((c/t)^x : ℝ) * ZMod.stdAddChar ν)) r := by
    have hz : (((c/r)^x : ℝ) : ℂ) * ZMod.stdAddChar ν ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hq, AddChar.norm_apply, mul_one] using hq1
    exact (hHa _ hz).continuousAt.comp
      (f := fun t : ℝ => (((c/t)^x : ℝ) : ℂ) * ZMod.stdAddChar ν)
      ((Complex.continuous_ofReal.continuousAt.comp hqc).mul continuousAt_const)
  exact ((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_id.rpow_const (Or.inl hr0.ne'))).mul
    (((tendsto_finsetSum _ (fun ν _ => hs ν)).div_const (m : ℂ)).sub
      continuousAt_const)).continuousWithinAt

/-- The selected-coefficient series is exactly the integral of the
linear root average on the two exterior rays. -/
theorem radialRootLinear_integral (m : ℕ) (hm : 2 ≤ m) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (c x R E : ℝ) (hc : 0 < c) (hx : 0 < x) (hx2 : x < 2)
    (hmx : (m : ℝ)*x = 2) (hRc : c < R)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) H 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k+2) H 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    IntegrableOn (radialRootLinear m H c x) (Ioi R) ∧
      (∫ r in Ioi R, radialRootLinear m H c x r) = exteriorLinearTail m H c x R := by
  obtain ⟨hs, hsub⟩ := positive_multiple_coefficient_energy m hm
    (fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)) hu
  have hE0 : 0 ≤ E := (tsum_nonneg (fun k => sq_nonneg _)).trans hE
  apply radialLinearSeries_integral _ _ c x R (Real.sqrt E) hc hRc hx2
  · intro k
    exact (Real.le_sqrt (norm_nonneg _) hE0).mpr
      (((hs.le_tsum k (fun j _ => sq_nonneg _)).trans hsub).trans hE)
  · exact radialRootLinear_continuousOn m H hHa c x R hc hx hRc
  · intro r hr
    exact radialRootLinear_hasSum m H hHa hH0 c x r hc hx hmx (hRc.trans hr)

end EHP
