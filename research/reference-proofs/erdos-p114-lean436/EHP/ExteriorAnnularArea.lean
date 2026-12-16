module

public import EHP.ExteriorAreaModes

@[expose] public section
noncomputable section
open Complex Real Metric Set Finset Filter MeasureTheory
open scoped Topology BigOperators

namespace EHP

private theorem integral_exterior_modes_sum (c : ℕ → ℝ) (N : ℕ) (a b : ℝ)
    (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b, 2*x*(1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)))) =
      b^2-a^2+∑ j∈range N, (j+1:ℝ)*c j*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1))) := by
  let f (j : ℕ) (x : ℝ) := (2*x*(j+1:ℝ)^2*x⁻¹^(2*(j+2)))*c j
  have hcont (j : ℕ) : ContinuousOn (f j) (Icc a b) := by
    intro x hx
    have hx0 : x≠0 := (ha.trans_le hx.1).ne'
    dsimp only [f]
    fun_prop
  have he : (fun x : ℝ => 2*x*(1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)))) =
      fun x => 2*x+∑ j∈range N, f j x := by
    funext x
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]; ring
  rw [he,intervalIntegral.integral_add
    (f:=(fun x : ℝ => 2*x)) (g:=(fun x : ℝ => ∑ j∈range N, f j x))
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((continuousOn_finsetSum _ (fun j _ => hcont j)).intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_finsetSum (fun j _ => (hcont j).intervalIntegrable_of_Icc hab)]
  congr 1
  · rw [intervalIntegral.integral_const_mul,integral_id]; ring
  · apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    rw [intervalIntegral.integral_mul_const,integral_exterior_area_mode j a b ha hab]; ring

/-- Integrating the finite Fourier lower bound across a source annulus
bounds the area of its image. The inverse is assumed univalent there. -/
theorem exterior_annular_area_lower (g : ℂ → ℂ) (hg0 : g 0=1)
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hinj : InjOn (inverseFromMultiplier g) {w : ℂ | 1<‖w‖})
    (N : ℕ) (a b : ℝ) (ha : 1<a) (hab : a≤b) :
    Real.pi*(b^2-a^2+∑ j∈range N, (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2*
      (a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1)))) ≤
      (volume (inverseFromMultiplier g '' ((fun z : ℂ => ‖z‖) ⁻¹' Ioo a b))).toReal := by
  classical
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  let V := (fun z : ℂ => ‖z‖) ⁻¹' Icc a b
  let d := fun z : ℂ => exteriorJacobian g z⁻¹
  let f := fun z : ℂ => ‖d z‖^2
  let c := fun j : ℕ => ‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2
  let F := V.piecewise f (fun _ => 0)
  have ha0 := zero_lt_one.trans ha
  have hclosed : IsClosed V := isClosed_Icc.preimage continuous_norm
  have hcomp := (isCompact_closedBall (0:ℂ) b).of_isClosed_subset hclosed
    (show V⊆closedBall 0 b from fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hSm : MeasurableSet S := measurableSet_Ioo.preimage continuous_norm.measurable
  have hSV : S ⊆ V := fun _ h => ⟨h.1.le,h.2.le⟩
  have hfc : ContinuousOn f V := by
    intro z hz
    have hzn : 1<‖z‖ := ha.trans_le hz.1
    have hz0 := norm_pos_iff.mp (zero_lt_one.trans hzn)
    have him : z⁻¹∈ball (0:ℂ) 1 := by
      rw [mem_ball,dist_zero_right,norm_inv]; exact (inv_lt_one₀ (zero_lt_one.trans hzn)).mpr hzn
    exact (((exteriorJacobian_analytic g hg _ him).continuousAt.comp
      (continuousAt_inv₀ hz0)).norm.pow 2).continuousWithinAt
  have hFeq : EqOn F f V := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hFc : ContinuousOn F V := hfc.congr hFeq
  have hFm : Measurable F := hfc.measurable_piecewise continuous_const.continuousOn hclosed.measurableSet
  have hFi := hFc.integrableOn_of_subset_isCompact (μ:=volume) hcomp hSm hSV
    ((measure_mono hSV).trans_lt hcomp.measure_lt_top).ne
  have hrad := integral_annulus_circleAverage F hFm a b ha0.le hFi
  have harea : (volume (inverseFromMultiplier g '' S)).toReal=∫ z in S, F z := by
    let D (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (d z)).restrictScalars ℝ
    have hd (z : ℂ) (hz : z∈S) : HasFDerivWithinAt (inverseFromMultiplier g) (D z) S z :=
      ((inverseFromMultiplier_hasDerivAt g hg z (ha.trans hz.1)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hD := integral_image_eq_integral_abs_det_fderiv_smul volume hSm hd
      (hinj.mono (fun z hz => ha.trans hz.1)) (fun _ : ℂ => (1:ℝ))
    simp only [D,complex_real_derivative_det,abs_sq,smul_eq_mul,mul_one,setIntegral_const,Measure.real] at hD
    rw [hD]
    exact setIntegral_congr_fun hSm (fun z hz => (hFeq (hSV hz)).symm)
  have hs : {z : ℂ | ‖z - 0‖ ∈ Icc a b} = V := by
    ext z
    simp [V]
  have hav : ContinuousOn (circleAverage F 0) (Icc a b) :=
    ContinuousOn.circleAverage (hs.symm ▸ hFc) (fun t ht => ha0.le.trans ht.1)
  have hmajor : ContinuousOn (fun x : ℝ => 2*Real.pi*x*circleAverage F 0 x) (Icc a b) :=
    (continuous_const.mul continuous_id).continuousOn.mul hav
  have hlower : ContinuousOn (fun x : ℝ => Real.pi*(2*x*(1+
      ∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2))))) (Icc a b) := by
    intro x hx
    have hx0 : x≠0 := (ha0.trans_le hx.1).ne'
    fun_prop
  rw [harea,hrad,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]
  change Real.pi*(b^2-a^2+∑ j∈range N, (j+1:ℝ)*c j*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1)))) ≤ _
  rw [←integral_exterior_modes_sum c N a b ha0 hab,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (hlower.intervalIntegrable_of_Icc hab)
    (hmajor.intervalIntegrable_of_Icc hab)
  intro x hx
  have hx' : 1<x := ha.trans_le hx.1
  have hav' : circleAverage F 0 x=circleAverage f 0 x := by
    apply circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖=x := by simpa only [mem_sphere,dist_zero_right,abs_of_pos (zero_lt_one.trans hx')] using hz
    exact hFeq (by change ‖z‖∈Icc a b; rwa [hz'])
  rw [hav']
  have hmode := exterior_area_circle_lower g hg0 hg x hx' N
  change 1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)) ≤ circleAverage f 0 x at hmode
  have hmul := mul_le_mul_of_nonneg_left hmode
    (show 0≤2*Real.pi*x by positivity)
  linarith only [hmul]

end EHP
