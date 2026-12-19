module

public import EHP.RadialRootEnergy
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open Complex Metric Set MeasureTheory Filter
open scoped Topology BigOperators ENNReal

namespace EHP

/-- Clipping the radial variable at R gives a globally defined family
without changing its values on the exterior ray. -/
def radialRootVector (m : ℕ) [NeZero m] (H : ℂ → ℂ) (c x R : ℝ)
    (z : ℝ × ZMod m) : ℂ :=
  (Real.sqrt (2*(max z.1 R)^(x-1)/(m : ℝ)) : ℝ) *
    (H ((((c/max z.1 R)^x : ℝ) : ℂ)*ZMod.stdAddChar z.2)-1)

theorem radialRootVector_continuous (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R) (ν : ZMod m) :
    Continuous (fun r : ℝ => radialRootVector m H c x R (r,ν)) := by
  have hR : 0 < R := hc.trans hRc
  have hmax (r : ℝ) : 0 < max r R := hR.trans_le (le_max_right r R)
  have hcm : Continuous (fun r : ℝ => max r R) := continuous_id.max continuous_const
  have hdiv : Continuous (fun r : ℝ => c/max r R) :=
    continuous_const.div hcm (fun r => (hmax r).ne')
  have hq : Continuous (fun r : ℝ => (c/max r R)^x) :=
    hdiv.rpow_const (fun r => Or.inl (div_pos hc (hmax r)).ne')
  have hpoint : ∀ r : ℝ, ((((c/max r R)^x : ℝ) : ℂ)*ZMod.stdAddChar ν) ∈ ball (0 : ℂ) 1 := by
    intro r
    have hpos : 0 < c/max r R := div_pos hc (hmax r)
    have hlt : c/max r R < 1 := (div_lt_one (hmax r)).mpr (hRc.trans_le (le_max_right r R))
    simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos x), AddChar.norm_apply, mul_one]
      using Real.rpow_lt_one hpos.le hlt hx
  have hval : Continuous (fun r : ℝ => H ((((c/max r R)^x : ℝ) : ℂ)*ZMod.stdAddChar ν)) :=
    hHa.continuousOn.comp_continuous ((Complex.continuous_ofReal.comp hq).mul continuous_const) hpoint
  have hweight : Continuous (fun r : ℝ => Real.sqrt (2*(max r R)^(x-1)/(m : ℝ))) :=
    ((continuous_const.mul (hcm.rpow_const (fun r => Or.inl (hmax r).ne'))).div_const _).sqrt
  exact (Complex.continuous_ofReal.comp hweight).mul (hval.sub continuous_const)

theorem measurable_finite_second_variable {X ι Y : Type*}
    [MeasurableSpace X] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [AddCommMonoid Y] [MeasurableSpace Y] [MeasurableAdd₂ Y]
    (f : X × ι → Y) (hf : ∀ i, Measurable (fun x => f (x,i))) : Measurable f := by
  classical
  have he : f = fun z => ∑ i : ι, if z.2 = i then f (z.1,i) else 0 := by
    funext z
    simp
  rw [he]
  exact Finset.measurable_sum _ (fun i _ =>
    ((hf i).comp measurable_fst).piecewise
      (measurable_snd (measurableSet_singleton i)) measurable_const)

theorem radialRootVector_measurable (m : ℕ) [NeZero m]
    [MeasurableSpace (ZMod m)] [MeasurableSingletonClass (ZMod m)]
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R) :
    Measurable (radialRootVector m H c x R) := by
  apply measurable_finite_second_variable
  intro ν
  exact (radialRootVector_continuous m H hHa c x R hc hx hRc ν).measurable

theorem radialRootVector_norm_sq (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (c x R r : ℝ) (hR : 0 < R) (hr : R ≤ r) (ν : ZMod m) :
    ‖radialRootVector m H c x R (r,ν)‖^2 =
      (2*r^(x-1)/(m : ℝ)) * ‖H ((((c/r)^x : ℝ) : ℂ)*ZMod.stdAddChar ν)-1‖^2 := by
  have hr0 : 0 < r := hR.trans_le hr
  unfold radialRootVector
  rw [max_eq_left hr, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

theorem radialRootVector_integral (m : ℕ) [NeZero m]
    [MeasurableSpace (ZMod m)] [MeasurableSingletonClass (ZMod m)]
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (c x R : ℝ) (hc : 0 < c) (hx : 0 < x) (hRc : c < R)
    (hi : IntegrableOn (radialRootEnergy m H c x) (Ioi R)) :
    (∫⁻ z, ENNReal.ofReal (‖radialRootVector m H c x R z‖^2)
      ∂((volume.restrict (Ioi R)).prod Measure.count)) =
        ENNReal.ofReal (∫ r in Ioi R, radialRootEnergy m H c x r) := by
  have hm := radialRootVector_measurable m H hHa c x R hc hx hRc
  have hR : 0 < R := hc.trans hRc
  rw [lintegral_prod _ ((hm.norm.pow_const 2).ennreal_ofReal.aemeasurable)]
  simp only [lintegral_count, tsum_fintype]
  rw [ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact radialRootEnergy_nonneg m H c x r (hR.trans hr).le)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  congr 1
  simp only [radialRootVector_norm_sq m H c x R r hR hr.le]
  unfold radialRootEnergy
  rw [← Finset.mul_sum]
  ring

end EHP
