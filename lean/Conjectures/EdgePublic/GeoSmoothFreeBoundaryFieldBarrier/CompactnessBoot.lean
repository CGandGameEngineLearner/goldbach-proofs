import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusSobolev
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusFourier
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusElliptic
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorReg
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.InteriorRegLinear
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1Aux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CompactnessBootAux

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace Compact

open EL IntProj TorusH IntReg StrictPos

/-! ### Part 2: Complete `H¹ → C^∞` elliptic bootstrap for weak GL solutions -/

private lemma hasWeakGrad_subset {O₁ O₂ : Set ℂ} (h1 : IsOpen O₁) (h2 : IsOpen O₂)
    (hsub : O₁ ⊆ O₂) {u ux uy : ℂ → ℂ} (hw : HasWeakGrad O₂ u ux uy) : HasWeakGrad O₁ u ux uy :=
  ⟨fun φ hφ hcs hts => by
    have h := hw.1 φ hφ hcs (hts.trans hsub)
    have h0 : ∀ z, z ∉ O₁ → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)
    have hx0 : ∀ z, z ∉ O₁ → dx φ z = 0 := fun z hz =>
      dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm))
        fun _ hw => image_eq_zero_of_notMem_tsupport hw)
    rw [setIntegral_subset_of_zero h2.measurableSet h1.measurableSet hsub (fun z _ hn => by rw [hx0 z hn, Complex.ofReal_zero, mul_zero]),
        setIntegral_subset_of_zero h2.measurableSet h1.measurableSet hsub (fun z _ hn => by rw [h0 z hn, Complex.ofReal_zero, mul_zero])] at h
    exact h,
   fun φ hφ hcs hts => by
    have h := hw.2 φ hφ hcs (hts.trans hsub)
    have h0 : ∀ z, z ∉ O₁ → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)
    have hy0 : ∀ z, z ∉ O₁ → dy φ z = 0 := fun z hz =>
      dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm))
        fun _ hw => image_eq_zero_of_notMem_tsupport hw)
    rw [setIntegral_subset_of_zero h2.measurableSet h1.measurableSet hsub (fun z _ hn => by rw [hy0 z hn, Complex.ofReal_zero, mul_zero]),
        setIntegral_subset_of_zero h2.measurableSet h1.measurableSet hsub (fun z _ hn => by rw [h0 z hn, Complex.ofReal_zero, mul_zero])] at h
    exact h⟩

private lemma hwg_div_ball {z₀ : ℂ} {r_s : ℝ} {c : ℂ → ℝ} (hcc : ContDiff ℝ smTop c)
    (hcne : ∀ z ∈ Metric.ball z₀ r_s, c z ≠ 0)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ smTop φ) (hcs : HasCompactSupport φ)
    (hts : tsupport φ ⊆ Metric.ball z₀ r_s) :
    ContDiff ℝ smTop (fun z => if z ∈ Metric.ball z₀ r_s then φ z / c z else 0) ∧
    HasCompactSupport (fun z => if z ∈ Metric.ball z₀ r_s then φ z / c z else 0) ∧
    tsupport (fun z => if z ∈ Metric.ball z₀ r_s then φ z / c z else 0) ⊆ Metric.ball z₀ r_s ∧
    (∀ z ∈ Metric.ball z₀ r_s, dx (fun w => if w ∈ Metric.ball z₀ r_s then φ w / c w else 0) z =
      dx φ z / c z - φ z * dx c z / c z ^ 2) ∧
    (∀ z ∈ Metric.ball z₀ r_s, dy (fun w => if w ∈ Metric.ball z₀ r_s then φ w / c w else 0) z =
      dy φ z / c z - φ z * dy c z / c z ^ 2) := by
  let Os := Metric.ball z₀ r_s
  let ψ : ℂ → ℝ := fun z => if z ∈ Os then φ z / c z else 0
  have hψ_out : ∀ z, z ∉ tsupport φ → ψ z = 0 := fun z hz => by
    dsimp [ψ]; split_ifs; rw [image_eq_zero_of_notMem_tsupport hz, zero_div]; rfl
  have hψ_cd : ContDiff ℝ smTop ψ := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ Os
    · have hev : ψ =ᶠ[nhds z] fun w => φ w / c w :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => ite_eq_left hw
      exact (hφ.contDiffAt.div hcc.contDiffAt (hcne z hz)).congr_of_eventuallyEq hev
    · have hnt : z ∉ tsupport φ := fun hm => hz (hts hm)
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnt) fun w hw => hψ_out w hw)
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun z hz =>
      by by_contra hnt; exact hz (hψ_out z hnt)
  have hψ_ts : tsupport ψ ⊆ Os :=
    (closure_minimal (fun z hz => by by_contra hnt; exact hz (hψ_out z hnt)) (isClosed_tsupport φ)).trans hts
  have hdx_ψ : ∀ z ∈ Os, dx ψ z = dx φ z / c z - φ z * dx c z / c z ^ 2 := fun z hz => by
    have hev : ψ =ᶠ[nhds z] fun w => φ w * (c w)⁻¹ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => by
        dsimp [ψ]; rw [ite_eq_left hw, div_eq_mul_inv]
    have hd := (hφ.differentiable smTop_ne_zero z).hasFDerivAt.mul
      ((hasFDerivAt_inv (hcne z hz)).comp z (hcc.differentiable smTop_ne_zero z).hasFDerivAt)
    rw [dx_eq_fderiv (hψ_cd.differentiable smTop_ne_zero z), hev.fderiv_eq,
        show (fun w => φ w * (c w)⁻¹) = φ * ((fun x => x⁻¹) ∘ c) from rfl, hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul,
      ← dx_eq_fderiv (hφ.differentiable smTop_ne_zero z),
      ← dx_eq_fderiv (hcc.differentiable smTop_ne_zero z)]
    field_simp [hcne z hz]; ring
  have hdy_ψ : ∀ z ∈ Os, dy ψ z = dy φ z / c z - φ z * dy c z / c z ^ 2 := fun z hz => by
    have hev : ψ =ᶠ[nhds z] fun w => φ w * (c w)⁻¹ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => by
        dsimp [ψ]; rw [ite_eq_left hw, div_eq_mul_inv]
    have hd := (hφ.differentiable smTop_ne_zero z).hasFDerivAt.mul
      ((hasFDerivAt_inv (hcne z hz)).comp z (hcc.differentiable smTop_ne_zero z).hasFDerivAt)
    rw [dy_eq_fderiv (hψ_cd.differentiable smTop_ne_zero z), hev.fderiv_eq,
        show (fun w => φ w * (c w)⁻¹) = φ * ((fun x => x⁻¹) ∘ c) from rfl, hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul,
      ← dy_eq_fderiv (hφ.differentiable smTop_ne_zero z),
      ← dy_eq_fderiv (hcc.differentiable smTop_ne_zero z)]
    field_simp [hcne z hz]; ring
  exact ⟨hψ_cd, hψ_cs, hψ_ts, hdx_ψ, hdy_ψ⟩

private lemma gl_fp_re_alg' {k s q φ dxφ dyφ dκx dκy : ℝ} (hk : k ≠ 0)
    (P Px Py : ℂ) (A1 A2 : ℝ) :
    (Px * (dxφ : ℂ) + Py * (dyφ : ℂ)).re +
      (((-(dκx / k : ℝ) : ℂ) * Px - (dκy / k : ℝ) * Py +
        2 * Complex.I * ((A1 : ℂ) * Px + (A2 : ℂ) * Py) +
        Complex.I * ((dκx / k : ℝ) * (A1 : ℂ) + (dκy / k : ℝ) * (A2 : ℂ)) * P +
        ((A1 : ℂ) ^ 2 + (A2 : ℂ) ^ 2 - ((s / (2 * k) * (q - ‖P‖ ^ 2) : ℝ) : ℂ)) * P) * (φ : ℂ)).re +
      (-Complex.I * (((A1 : ℂ) * P * (dxφ : ℂ) + (A2 : ℂ) * P * (dyφ : ℂ)) +
        ((A1 : ℂ) * Px + (A2 : ℂ) * Py) * (φ : ℂ))).re =
    k * (((Px - Complex.I * (A1 : ℂ) * P) * starRingEnd ℂ (((dxφ / k - φ * dκx / k ^ 2 : ℝ) : ℂ) - Complex.I * (A1 : ℂ) * ((φ / k : ℝ) : ℂ))).re +
      ((Py - Complex.I * (A2 : ℂ) * P) * starRingEnd ℂ (((dyφ / k - φ * dκy / k ^ 2 : ℝ) : ℂ) - Complex.I * (A2 : ℂ) * ((φ / k : ℝ) : ℂ))).re) -
    s / 2 * (q - ‖P‖ ^ 2) * (P * starRingEnd ℂ ((φ / k : ℝ) : ℂ)).re := by
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, sq]
  field_simp [hk]; ring

private lemma gl_fp_im_alg' {k s q φ dxφ dyφ dκx dκy : ℝ} (hk : k ≠ 0)
    (P Px Py : ℂ) (A1 A2 : ℝ) :
    (Px * (dxφ : ℂ) + Py * (dyφ : ℂ)).im +
      (((-(dκx / k : ℝ) : ℂ) * Px - (dκy / k : ℝ) * Py +
        2 * Complex.I * ((A1 : ℂ) * Px + (A2 : ℂ) * Py) +
        Complex.I * ((dκx / k : ℝ) * (A1 : ℂ) + (dκy / k : ℝ) * (A2 : ℂ)) * P +
        ((A1 : ℂ) ^ 2 + (A2 : ℂ) ^ 2 - ((s / (2 * k) * (q - ‖P‖ ^ 2) : ℝ) : ℂ)) * P) * (φ : ℂ)).im +
      (-Complex.I * (((A1 : ℂ) * P * (dxφ : ℂ) + (A2 : ℂ) * P * (dyφ : ℂ)) +
        ((A1 : ℂ) * Px + (A2 : ℂ) * Py) * (φ : ℂ))).im =
    k * (((Px - Complex.I * (A1 : ℂ) * P) * starRingEnd ℂ (Complex.I * ((dxφ / k - φ * dκx / k ^ 2 : ℝ) : ℂ) - Complex.I * (A1 : ℂ) * (Complex.I * ((φ / k : ℝ) : ℂ)))).re +
      ((Py - Complex.I * (A2 : ℂ) * P) * starRingEnd ℂ (Complex.I * ((dyφ / k - φ * dκy / k ^ 2 : ℝ) : ℂ) - Complex.I * (A2 : ℂ) * (Complex.I * ((φ / k : ℝ) : ℂ)))).re) -
    s / 2 * (q - ‖P‖ ^ 2) * (P * starRingEnd ℂ (Complex.I * ((φ / k : ℝ) : ℂ))).re := by
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, sq]
  field_simp [hk]; ring

private lemma gl_boot_deriv_match {z₀ : ℂ} {r r₀ : ℝ} (hr : 0 < r) (hr_le : r ≤ r₀)
    {f fsm fx fy : ℂ → ℂ}
    (hcd : ContDiff ℝ smTop fsm) (hae : fsm =ᵐ[volume.restrict (Metric.ball z₀ r)] f)
    (hfx : MemLp fx 2 (volume.restrict (Metric.ball z₀ r)))
    (hfy : MemLp fy 2 (volume.restrict (Metric.ball z₀ r)))
    (hwg : HasWeakGrad (Metric.ball z₀ r₀) f fx fy) :
    (fun z => deriv (fun t : ℝ => fsm (z + (t : ℂ))) 0) =ᵐ[volume.restrict (Metric.ball z₀ r)] fx ∧
    (fun z => deriv (fun t : ℝ => fsm (z + Complex.I * (t : ℂ))) 0) =ᵐ[volume.restrict (Metric.ball z₀ r)] fy := by
  let Oh := Metric.ball z₀ r
  have hsub : Oh ⊆ Metric.ball z₀ r₀ := Metric.ball_subset_ball hr_le
  have hfin : IsFiniteMeasure (volume.restrict Oh) := ⟨by
    rw [Measure.restrict_apply_univ]; change volume (Metric.ball z₀ r) < ⊤; exact measure_ball_lt_top⟩
  have hdx_cd : Continuous (fun z => deriv (fun t : ℝ => fsm (z + (t : ℂ))) 0) :=
    ((hcd.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr
      fun z => (deriv_x_eq_fderiv (hcd.differentiable smTop_ne_zero z)).symm
  have hdy_cd : Continuous (fun z => deriv (fun t : ℝ => fsm (z + Complex.I * (t : ℂ))) 0) :=
    ((hcd.continuous_fderiv smTop_ne_zero).clm_apply continuous_const).congr
      fun z => (deriv_y_eq_fderiv (hcd.differentiable smTop_ne_zero z)).symm
  have hdx_l2 : MemLp (fun z => deriv (fun t : ℝ => fsm (z + (t : ℂ))) 0) 2 (volume.restrict Oh) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hdx_cd.continuousOn
    exact MemLp.of_bound hdx_cd.aestronglyMeasurable M
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => hM z (Metric.ball_subset_closedBall hz))
  have hdy_l2 : MemLp (fun z => deriv (fun t : ℝ => fsm (z + Complex.I * (t : ℂ))) 0) 2 (volume.restrict Oh) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hdy_cd.continuousOn
    exact MemLp.of_bound hdy_cd.aestronglyMeasurable M
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => hM z (Metric.ball_subset_closedBall hz))
  have hwg_h := hasWeakGrad_subset Metric.isOpen_ball Metric.isOpen_ball hsub hwg
  constructor
  · refine (ae_eq_of_integral_mul_eq_zero_ball hr (hdx_l2.sub hfx) ?_).mono fun _ h => sub_eq_zero.mp h
    intro φ hφ hcs hts
    have hibp : ∫ z, fsm z * (dx φ z : ℂ) = -∫ z, deriv (fun t : ℝ => fsm (z + (t : ℂ))) 0 * (φ z : ℂ) :=
      integral_mul_dx_univ_c hcd hφ hcs
    have h0 : ∀ z, z ∉ Oh → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)
    have hx0 : ∀ z, z ∉ Oh → dx φ z = 0 := fun z hz =>
      dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm))
        fun _ hw => image_eq_zero_of_notMem_tsupport hw)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Oh) (f := fun z => fsm z * (dx φ z : ℂ)) fun z hz => by rw [hx0 z hz, Complex.ofReal_zero, mul_zero],
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Oh) (f := fun z => deriv (fun t : ℝ => fsm (z + (t : ℂ))) 0 * (φ z : ℂ)) fun z hz => by rw [h0 z hz, Complex.ofReal_zero, mul_zero]] at hibp
    have hcongr : ∫ z in Oh, fsm z * (dx φ z : ℂ) = ∫ z in Oh, f z * (dx φ z : ℂ) :=
      integral_congr_ae (hae.mono fun z hz => by dsimp only; rw [hz])
    have h2 : ∫ z in Oh, f z * (dx φ z : ℂ) = -∫ z in Oh, fx z * (φ z : ℂ) := hwg_h.1 φ hφ hcs hts
    have hsub_i := integral_sub (integrableOn_mul_ofReal_cont hdx_l2 hφ.continuous) (integrableOn_mul_ofReal_cont hfx hφ.continuous)
    have hgoal_eq : ∫ z in Oh, (deriv (fun t : ℝ => fsm (z + (t : ℂ))) 0 - fx z) * (φ z : ℂ) =
        (∫ z in Oh, deriv (fun t : ℝ => fsm (z + (t : ℂ))) 0 * (φ z : ℂ)) - ∫ z in Oh, fx z * (φ z : ℂ) := by
      rw [← hsub_i]; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by ring
    change ∫ z in Oh, (deriv (fun t : ℝ => fsm (z + (t : ℂ))) 0 - fx z) * (φ z : ℂ) = 0
    rw [hgoal_eq]; linear_combination hibp - hcongr - h2
  · refine (ae_eq_of_integral_mul_eq_zero_ball hr (hdy_l2.sub hfy) ?_).mono fun _ h => sub_eq_zero.mp h
    intro φ hφ hcs hts
    have hibp : ∫ z, fsm z * (dy φ z : ℂ) = -∫ z, deriv (fun t : ℝ => fsm (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ) :=
      integral_mul_dy_univ_c hcd hφ hcs
    have h0 : ∀ z, z ∉ Oh → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)
    have hy0 : ∀ z, z ∉ Oh → dy φ z = 0 := fun z hz =>
      dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm))
        fun _ hw => image_eq_zero_of_notMem_tsupport hw)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Oh) (f := fun z => fsm z * (dy φ z : ℂ)) fun z hz => by rw [hy0 z hz, Complex.ofReal_zero, mul_zero],
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Oh) (f := fun z => deriv (fun t : ℝ => fsm (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ)) fun z hz => by rw [h0 z hz, Complex.ofReal_zero, mul_zero]] at hibp
    have hcongr : ∫ z in Oh, fsm z * (dy φ z : ℂ) = ∫ z in Oh, f z * (dy φ z : ℂ) :=
      integral_congr_ae (hae.mono fun z hz => by dsimp only; rw [hz])
    have h2 : ∫ z in Oh, f z * (dy φ z : ℂ) = -∫ z in Oh, fy z * (φ z : ℂ) := hwg_h.2 φ hφ hcs hts
    have hsub_i := integral_sub (integrableOn_mul_ofReal_cont hdy_l2 hφ.continuous) (integrableOn_mul_ofReal_cont hfy hφ.continuous)
    have hgoal_eq : ∫ z in Oh, (deriv (fun t : ℝ => fsm (z + Complex.I * (t : ℂ))) 0 - fy z) * (φ z : ℂ) =
        (∫ z in Oh, deriv (fun t : ℝ => fsm (z + Complex.I * (t : ℂ))) 0 * (φ z : ℂ)) - ∫ z in Oh, fy z * (φ z : ℂ) := by
      rw [← hsub_i]; exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by ring
    change ∫ z in Oh, (deriv (fun t : ℝ => fsm (z + Complex.I * (t : ℂ))) 0 - fy z) * (φ z : ℂ) = 0
    rw [hgoal_eq]; linear_combination hibp - hcongr - h2

private lemma deriv_ofReal_x {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z : ℂ) :
    deriv (fun t : ℝ => (f (z + (t : ℂ)) : ℂ)) 0 = (dx f z : ℂ) := by
  have hd : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_zero, add_zero] using (hf.differentiable smTop_ne_zero z).hasFDerivAt
  have hc := (Complex.ofRealCLM.hasFDerivAt (x := f (z + ((0 : ℝ) : ℂ)))).comp_hasDerivAt 0
    (hd.comp_hasDerivAt 0 ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z))
  exact hc.deriv.trans (by
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_inj]
    exact (dx_eq_fderiv (hf.differentiable smTop_ne_zero z)).symm)

private lemma deriv_ofReal_y {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z : ℂ) :
    deriv (fun t : ℝ => (f (z + Complex.I * (t : ℂ)) : ℂ)) 0 = (dy f z : ℂ) := by
  have hd : HasFDerivAt f (fderiv ℝ f z) (z + Complex.I * ((0 : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hf.differentiable smTop_ne_zero z).hasFDerivAt
  have hc := (Complex.ofRealCLM.hasFDerivAt (x := f (z + Complex.I * ((0 : ℝ) : ℂ)))).comp_hasDerivAt 0
    (hd.comp_hasDerivAt 0 (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z))
  exact hc.deriv.trans (by
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, Complex.ofReal_inj]
    exact (dy_eq_fderiv (hf.differentiable smTop_ne_zero z)).symm)

private lemma gl_boot_FP_weak {z₀ : ℂ} {r_s r_0 r₀ : ℝ}
    (hr_0_le_s : r_0 ≤ r_s) (hr_s_le : r_s ≤ r₀)
    {k s q : ℂ → ℝ} (hk : ContDiff ℝ smTop k) (hk_ne : ∀ z ∈ Metric.ball z₀ r_s, k z ≠ 0)
    {P Px Py A₁ A₂ : ℂ → ℂ}
    (hA_re : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₀)), (A₁ z).im = 0 ∧ (A₂ z).im = 0)
    (hPx_l2 : MemLp Px 2 (volume.restrict (Metric.ball z₀ r_0)))
    (hPy_l2 : MemLp Py 2 (volume.restrict (Metric.ball z₀ r_0)))
    (hA_ibp : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r₀ →
      ∫ z in Metric.ball z₀ r₀, (A₁ z * P z * (dx φ z : ℂ) + A₂ z * P z * (dy φ z : ℂ)) =
      -∫ z in Metric.ball z₀ r₀, (A₁ z * Px z + A₂ z * Py z) * (φ z : ℂ))
    (hAP_int : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r_0 →
      IntegrableOn (fun z => A₁ z * P z * (dx φ z : ℂ) + A₂ z * P z * (dy φ z : ℂ)) (Metric.ball z₀ r_0) ∧
      IntegrableOn (fun z => (A₁ z * Px z + A₂ z * Py z) * (φ z : ℂ)) (Metric.ball z₀ r_0))
    (hFP_l2 : MemLp (fun z =>
      -((dx k z / k z : ℝ) : ℂ) * Px z - ((dy k z / k z : ℝ) : ℂ) * Py z +
      2 * Complex.I * (A₁ z * Px z + A₂ z * Py z) +
      Complex.I * (((dx k z / k z : ℝ) : ℂ) * A₁ z + ((dy k z / k z : ℝ) : ℂ) * A₂ z) * P z +
      (A₁ z ^ 2 + A₂ z ^ 2 - ((s z / (2 * k z) * (q z - ‖P z‖ ^ 2) : ℝ) : ℂ)) * P z) 2 (volume.restrict (Metric.ball z₀ r_0)))
    (helP : ∀ Q : ℂ → ℂ, ContDiff ℝ smTop Q → HasCompactSupport Q → tsupport Q ⊆ Metric.ball z₀ r₀ →
      ∫ z in Metric.ball z₀ r₀,
        (k z * (((Px z - Complex.I * A₁ z * P z) *
            starRingEnd ℂ (deriv (fun t : ℝ => Q (z + (t : ℂ))) 0 - Complex.I * A₁ z * Q z)).re +
          ((Py z - Complex.I * A₂ z * P z) *
            starRingEnd ℂ (deriv (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) 0 - Complex.I * A₂ z * Q z)).re) -
        s z / 2 * (q z - ‖P z‖ ^ 2) * (P z * starRingEnd ℂ (Q z)).re) = 0)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ smTop φ) (hcs : HasCompactSupport φ)
    (hts : tsupport φ ⊆ Metric.ball z₀ r_0) :
    ∫ z in Metric.ball z₀ r_0, (Px z * (dx φ z : ℂ) + Py z * (dy φ z : ℂ)) =
    -∫ z in Metric.ball z₀ r_0,
      (-((dx k z / k z : ℝ) : ℂ) * Px z - ((dy k z / k z : ℝ) : ℂ) * Py z +
       2 * Complex.I * (A₁ z * Px z + A₂ z * Py z) +
       Complex.I * (((dx k z / k z : ℝ) : ℂ) * A₁ z + ((dy k z / k z : ℝ) : ℂ) * A₂ z) * P z +
       (A₁ z ^ 2 + A₂ z ^ 2 - ((s z / (2 * k z) * (q z - ‖P z‖ ^ 2) : ℝ) : ℂ)) * P z) * (φ z : ℂ) := by
  let Os := Metric.ball z₀ r_s; let O0 := Metric.ball z₀ r_0; let O := Metric.ball z₀ r₀
  let FP : ℂ → ℂ := fun z =>
    -((dx k z / k z : ℝ) : ℂ) * Px z - ((dy k z / k z : ℝ) : ℂ) * Py z +
    2 * Complex.I * (A₁ z * Px z + A₂ z * Py z) +
    Complex.I * (((dx k z / k z : ℝ) : ℂ) * A₁ z + ((dy k z / k z : ℝ) : ℂ) * A₂ z) * P z +
    (A₁ z ^ 2 + A₂ z ^ 2 - ((s z / (2 * k z) * (q z - ‖P z‖ ^ 2) : ℝ) : ℂ)) * P z
  have hO0_sub_s : O0 ⊆ Os := Metric.ball_subset_ball hr_0_le_s
  have hO0_sub : O0 ⊆ O := Metric.ball_subset_ball (hr_0_le_s.trans hr_s_le)
  let ψ : ℂ → ℝ := fun z => if z ∈ Os then φ z / k z else 0
  obtain ⟨hψ_cd, hψ_cs, _, hdx_ψ, hdy_ψ⟩ := hwg_div_ball hk hk_ne φ hφ hcs (hts.trans hO0_sub_s)
  have hψ_ts0 : tsupport ψ ⊆ O0 :=
    (closure_minimal (fun z hz => by
      by_contra hnt; exact hz (by dsimp [ψ]; split_ifs; rw [image_eq_zero_of_notMem_tsupport hnt, zero_div]; rfl))
      (isClosed_tsupport φ)).trans hts
  have hψ_ts_r : tsupport (fun z => (ψ z : ℂ)) ⊆ O :=
    (tsupport_comp_subset Complex.ofReal_zero ψ).trans (hψ_ts0.trans hO0_sub)
  have hψ_ts_i : tsupport (fun z => Complex.I * (ψ z : ℂ)) ⊆ O := fun z hz =>
    hψ_ts_r (closure_mono (Function.support_mul_subset_right (fun _ : ℂ => Complex.I) (fun w => (ψ w : ℂ))) hz)
  have hψ_re := helP (fun z => (ψ z : ℂ)) (Complex.ofRealCLM.contDiff.comp hψ_cd)
    (hψ_cs.comp_left Complex.ofReal_zero) hψ_ts_r
  have hψ_im := helP (fun z => Complex.I * (ψ z : ℂ)) (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hψ_cd))
    ((hψ_cs.comp_left Complex.ofReal_zero).mul_left) hψ_ts_i
  have hdxQ_r : ∀ z, deriv (fun t : ℝ => ((ψ (z + (t : ℂ)) : ℝ) : ℂ)) 0 = (dx ψ z : ℂ) := deriv_ofReal_x hψ_cd
  have hdyQ_r : ∀ z, deriv (fun t : ℝ => ((ψ (z + Complex.I * (t : ℂ)) : ℝ) : ℂ)) 0 = (dy ψ z : ℂ) := deriv_ofReal_y hψ_cd
  have hdxQ_i : ∀ z, deriv (fun t : ℝ => Complex.I * ((ψ (z + (t : ℂ)) : ℝ) : ℂ)) 0 = Complex.I * (dx ψ z : ℂ) := fun z => by
    have hdψ : DifferentiableAt ℝ (fun t : ℝ => ψ (z + (t : ℂ))) 0 :=
      DifferentiableAt.comp (g := ψ) (f := fun t : ℝ => z + (t : ℂ)) 0
        (by simpa only [Complex.ofReal_zero, add_zero] using hψ_cd.differentiable smTop_ne_zero z)
        ((Complex.ofRealCLM.differentiableAt (x := (0 : ℝ))).const_add z)
    rw [deriv_const_mul Complex.I hdψ.hasDerivAt.ofReal_comp.differentiableAt, hdxQ_r z]
  have hdyQ_i : ∀ z, deriv (fun t : ℝ => Complex.I * ((ψ (z + Complex.I * (t : ℂ)) : ℝ) : ℂ)) 0 = Complex.I * (dy ψ z : ℂ) := fun z => by
    have hdψ : DifferentiableAt ℝ (fun t : ℝ => ψ (z + Complex.I * (t : ℂ))) 0 :=
      DifferentiableAt.comp (g := ψ) (f := fun t : ℝ => z + Complex.I * (t : ℂ)) 0
        (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hψ_cd.differentiable smTop_ne_zero z)
        (((Complex.ofRealCLM.differentiableAt (x := (0 : ℝ))).const_mul Complex.I).const_add z)
    rw [deriv_const_mul Complex.I hdψ.hasDerivAt.ofReal_comp.differentiableAt, hdyQ_r z]
  rw [setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hO0_sub
        (fun z _ hn => by
          have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hn (hψ_ts0 hm)
          have hdx0 := dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun hm => hn (hψ_ts0 hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
          have hdy0 := dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun hm => hn (hψ_ts0 hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
          rw [hdxQ_r, hdyQ_r, h0, hdx0, hdy0]; simp)] at hψ_re
  rw [setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hO0_sub
        (fun z _ hn => by
          have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hn (hψ_ts0 hm)
          have hdx0 := dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun hm => hn (hψ_ts0 hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
          have hdy0 := dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun hm => hn (hψ_ts0 hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
          rw [hdxQ_i, hdyQ_i, h0, hdx0, hdy0]; simp)] at hψ_im
  have hiL : IntegrableOn (fun z => Px z * (dx φ z : ℂ) + Py z * (dy φ z : ℂ)) O0 :=
    (integrableOn_mul_ofReal_cont hPx_l2 (contDiff_dx hφ).continuous).add
    (integrableOn_mul_ofReal_cont hPy_l2 (contDiff_dy hφ).continuous)
  have hiR : IntegrableOn (fun z => FP z * (φ z : ℂ)) O0 :=
    integrableOn_mul_ofReal_cont hFP_l2 hφ.continuous
  obtain ⟨hiAP1, hiAP2⟩ := hAP_int φ hφ hcs hts
  have hiE : IntegrableOn (fun z => -Complex.I * ((A₁ z * P z * (dx φ z : ℂ) + A₂ z * P z * (dy φ z : ℂ)) +
      (A₁ z * Px z + A₂ z * Py z) * (φ z : ℂ))) O0 := (hiAP1.add hiAP2).const_mul (-Complex.I)
  have hE_0 : ∫ z in O0, -Complex.I * ((A₁ z * P z * (dx φ z : ℂ) + A₂ z * P z * (dy φ z : ℂ)) +
      (A₁ z * Px z + A₂ z * Py z) * (φ z : ℂ)) = 0 := by
    have h1 := hA_ibp φ hφ hcs (hts.trans hO0_sub)
    rw [setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hO0_sub
          (fun z _ hn => by
            rw [dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hn (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw),
                dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hn (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)]; simp),
        setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hO0_sub
          (fun z _ hn => by rw [image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm)]; simp)] at h1
    rw [integral_const_mul, integral_add hiAP1 hiAP2, show (∫ z in O0, (A₁ z * P z * (dx φ z : ℂ) + A₂ z * P z * (dy φ z : ℂ))) +
        ∫ z in O0, (A₁ z * Px z + A₂ z * Py z) * (φ z : ℂ) = 0 by linear_combination h1, mul_zero]
  have hre_pt : ∀ᵐ z ∂(volume.restrict O0),
      ((Px z * (dx φ z : ℂ) + Py z * (dy φ z : ℂ)).re + (FP z * (φ z : ℂ)).re) +
        (-Complex.I * ((A₁ z * P z * (dx φ z : ℂ) + A₂ z * P z * (dy φ z : ℂ)) + (A₁ z * Px z + A₂ z * Py z) * (φ z : ℂ))).re =
      k z * (((Px z - Complex.I * A₁ z * P z) * starRingEnd ℂ (deriv (fun t : ℝ => ((ψ (z + (t : ℂ)) : ℝ) : ℂ)) 0 - Complex.I * A₁ z * (ψ z : ℂ))).re +
        ((Py z - Complex.I * A₂ z * P z) * starRingEnd ℂ (deriv (fun t : ℝ => ((ψ (z + Complex.I * (t : ℂ)) : ℝ) : ℂ)) 0 - Complex.I * A₂ z * (ψ z : ℂ))).re) -
      s z / 2 * (q z - ‖P z‖ ^ 2) * (P z * starRingEnd ℂ (ψ z : ℂ)).re := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_mono (Measure.restrict_mono hO0_sub le_rfl) hA_re] with z hz hAr
    have hzs := hO0_sub_s hz; have hkz := hk_ne z hzs
    have hA1e : A₁ z = ((A₁ z).re : ℂ) := Complex.ext rfl hAr.1
    have hA2e : A₂ z = ((A₂ z).re : ℂ) := Complex.ext rfl hAr.2
    rw [hdxQ_r z, hdyQ_r z, hdx_ψ z hzs, hdy_ψ z hzs]
    dsimp [FP, ψ]; rw [ite_eq_left hzs, hA1e, hA2e]
    exact gl_fp_re_alg' hkz (P z) (Px z) (Py z) (A₁ z).re (A₂ z).re
  have him_pt : ∀ᵐ z ∂(volume.restrict O0),
      ((Px z * (dx φ z : ℂ) + Py z * (dy φ z : ℂ)).im + (FP z * (φ z : ℂ)).im) +
        (-Complex.I * ((A₁ z * P z * (dx φ z : ℂ) + A₂ z * P z * (dy φ z : ℂ)) + (A₁ z * Px z + A₂ z * Py z) * (φ z : ℂ))).im =
      k z * (((Px z - Complex.I * A₁ z * P z) * starRingEnd ℂ (deriv (fun t : ℝ => Complex.I * ((ψ (z + (t : ℂ)) : ℝ) : ℂ)) 0 - Complex.I * A₁ z * (Complex.I * (ψ z : ℂ)))).re +
        ((Py z - Complex.I * A₂ z * P z) * starRingEnd ℂ (deriv (fun t : ℝ => Complex.I * ((ψ (z + Complex.I * (t : ℂ)) : ℝ) : ℂ)) 0 - Complex.I * A₂ z * (Complex.I * (ψ z : ℂ)))).re) -
      s z / 2 * (q z - ‖P z‖ ^ 2) * (P z * starRingEnd ℂ (Complex.I * (ψ z : ℂ))).re := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_mono (Measure.restrict_mono hO0_sub le_rfl) hA_re] with z hz hAr
    have hzs := hO0_sub_s hz; have hkz := hk_ne z hzs
    have hA1e : A₁ z = ((A₁ z).re : ℂ) := Complex.ext rfl hAr.1
    have hA2e : A₂ z = ((A₂ z).re : ℂ) := Complex.ext rfl hAr.2
    rw [hdxQ_i z, hdyQ_i z, hdx_ψ z hzs, hdy_ψ z hzs]
    dsimp [FP, ψ]; rw [ite_eq_left hzs, hA1e, hA2e]
    exact gl_fp_im_alg' hkz (P z) (Px z) (Py z) (A₁ z).re (A₂ z).re
  have hre_0 : ∫ z in O0, (((Px z * (dx φ z : ℂ) + Py z * (dy φ z : ℂ)).re + (FP z * (φ z : ℂ)).re) +
      (-Complex.I * ((A₁ z * P z * (dx φ z : ℂ) + A₂ z * P z * (dy φ z : ℂ)) + (A₁ z * Px z + A₂ z * Py z) * (φ z : ℂ))).re) = 0 := by
    rw [integral_congr_ae hre_pt]; exact hψ_re
  have him_0 : ∫ z in O0, (((Px z * (dx φ z : ℂ) + Py z * (dy φ z : ℂ)).im + (FP z * (φ z : ℂ)).im) +
      (-Complex.I * ((A₁ z * P z * (dx φ z : ℂ) + A₂ z * P z * (dy φ z : ℂ)) + (A₁ z * Px z + A₂ z * Py z) * (φ z : ℂ))).im) = 0 := by
    rw [integral_congr_ae him_pt]; exact hψ_im
  have hadd_re1 := integral_add (Complex.reCLM.integrable_comp hiL) (Complex.reCLM.integrable_comp hiR)
  have hadd_re2 := integral_add ((Complex.reCLM.integrable_comp hiL).add (Complex.reCLM.integrable_comp hiR)) (Complex.reCLM.integrable_comp hiE)
  have hadd_im1 := integral_add (Complex.imCLM.integrable_comp hiL) (Complex.imCLM.integrable_comp hiR)
  have hadd_im2 := integral_add ((Complex.imCLM.integrable_comp hiL).add (Complex.imCLM.integrable_comp hiR)) (Complex.imCLM.integrable_comp hiE)
  have hLr : ∫ z in O0, (Px z * (dx φ z : ℂ) + Py z * (dy φ z : ℂ)).re = (∫ z in O0, (Px z * (dx φ z : ℂ) + Py z * (dy φ z : ℂ))).re :=
    Complex.reCLM.integral_comp_comm hiL
  have hRr : ∫ z in O0, (FP z * (φ z : ℂ)).re = (∫ z in O0, FP z * (φ z : ℂ)).re :=
    Complex.reCLM.integral_comp_comm hiR
  let Efun : ℂ → ℂ := fun z => -Complex.I * ((A₁ z * P z * (dx φ z : ℂ) + A₂ z * P z * (dy φ z : ℂ)) + (A₁ z * Px z + A₂ z * Py z) * (φ z : ℂ))
  let Lfun : ℂ → ℂ := fun z => Px z * (dx φ z : ℂ) + Py z * (dy φ z : ℂ)
  let Rfun : ℂ → ℂ := fun z => FP z * (φ z : ℂ)
  have hEr : ∫ z in O0, (Efun z).re = 0 := by
    have h := Complex.reCLM.integral_comp_comm hiE
    have h' : ∫ z in O0, (Efun z).re = (∫ z in O0, Efun z).re := h
    rw [h', hE_0]; rfl
  have hLi : ∫ z in O0, (Lfun z).im = (∫ z in O0, Lfun z).im := Complex.imCLM.integral_comp_comm hiL
  have hRi : ∫ z in O0, (Rfun z).im = (∫ z in O0, Rfun z).im := Complex.imCLM.integral_comp_comm hiR
  have hEi : ∫ z in O0, (Efun z).im = 0 := by
    have h := Complex.imCLM.integral_comp_comm hiE
    have h' : ∫ z in O0, (Efun z).im = (∫ z in O0, Efun z).im := h
    rw [h', hE_0]; rfl
  apply Complex.ext
  · change (∫ z in O0, Lfun z).re = -(∫ z in O0, Rfun z).re
    have h1 : ∫ z in O0, ((Lfun z).re + (Rfun z).re) = (∫ z in O0, (Lfun z).re) + ∫ z in O0, (Rfun z).re := hadd_re1
    have h2 : ∫ z in O0, (((Lfun z).re + (Rfun z).re) + (Efun z).re) = (∫ z in O0, ((Lfun z).re + (Rfun z).re)) + ∫ z in O0, (Efun z).re := hadd_re2
    linarith only [hre_0, h1, h2, hLr, hRr, hEr]
  · change (∫ z in O0, Lfun z).im = -(∫ z in O0, Rfun z).im
    have h1 : ∫ z in O0, ((Lfun z).im + (Rfun z).im) = (∫ z in O0, (Lfun z).im) + ∫ z in O0, (Rfun z).im := hadd_im1
    have h2 : ∫ z in O0, (((Lfun z).im + (Rfun z).im) + (Efun z).im) = (∫ z in O0, ((Lfun z).im + (Rfun z).im)) + ∫ z in O0, (Efun z).im := hadd_im2
    linarith only [him_0, h1, h2, hLi, hRi, hEi]

/-- Any bounded `H¹` weak solution `(P, A₁, A₂)` of the Ginzburg–Landau Euler–Lagrange
    system on `ball z₀ r₀` (with `div A = 0`, `curl A = B`, `Y = a B - H ∈ H¹`, and
    `‖P‖ ≤ M_P` a.e.) agrees a.e. on `ball z₀ (r₀ / 2)` with a `C^∞` field `U_sm`
    satisfying `LocalEL (ball z₀ (r₀ / 2)) k a s q H U_sm`. -/
theorem gl_weak_solution_smooth {Ω : Set ℂ} {k a s q H : ℂ → ℝ}
    (hc : CoeffsOk Ω k a s q H) {z₀ : ℂ} {r₀ M_P : ℝ}
    (hr₀ : 0 < r₀) (hball_Ω : Metric.ball z₀ r₀ ⊆ Ω) (_hMP : 0 ≤ M_P)
    {P Px Py A₁ A₂ A₁x A₁y A₂x A₂y : ℂ → ℂ} {Bf Y Yx Yy : ℂ → ℝ}
    (hA_re : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₀)),
      (A₁ z).im = 0 ∧ (A₂ z).im = 0 ∧ (A₁x z).im = 0 ∧ (A₁y z).im = 0 ∧
      (A₂x z).im = 0 ∧ (A₂y z).im = 0)
    (hP_bdd : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₀)), ‖P z‖ ≤ M_P)
    (hP_l2 : MemLp P 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hPx_l2 : MemLp Px 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hPy_l2 : MemLp Py 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hA1_l2 : MemLp A₁ 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hA2_l2 : MemLp A₂ 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hA1x_l2 : MemLp A₁x 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hA1y_l2 : MemLp A₁y 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hA2x_l2 : MemLp A₂x 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hA2y_l2 : MemLp A₂y 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hY_l2 : MemLp (fun z => (Y z : ℂ)) 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hYx_l2 : MemLp (fun z => (Yx z : ℂ)) 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hYy_l2 : MemLp (fun z => (Yy z : ℂ)) 2 (volume.restrict (Metric.ball z₀ r₀)))
    (hB_def : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₀)), A₂x z - A₁y z = (Bf z : ℂ))
    (hdiv : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₀)), A₁x z + A₂y z = 0)
    (hY_def : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₀)), Y z = a z * Bf z - H z)
    (hYx_def : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₀)),
      Yx z = -k z * (starRingEnd ℂ (P z) * (Py z - Complex.I * A₂ z * P z)).im)
    (hYy_def : ∀ᵐ z ∂(volume.restrict (Metric.ball z₀ r₀)),
      Yy z = k z * (starRingEnd ℂ (P z) * (Px z - Complex.I * A₁ z * P z)).im)
    (hwgP : HasWeakGrad (Metric.ball z₀ r₀) P Px Py)
    (hwgA1 : HasWeakGrad (Metric.ball z₀ r₀) A₁ A₁x A₁y)
    (hwgA2 : HasWeakGrad (Metric.ball z₀ r₀) A₂ A₂x A₂y)
    (hwgY : HasWeakGrad (Metric.ball z₀ r₀) (fun z => (Y z : ℂ)) (fun z => (Yx z : ℂ)) (fun z => (Yy z : ℂ)))
    (hA_ibp : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z₀ r₀ →
      ∫ z in Metric.ball z₀ r₀, (A₁ z * P z * (dx φ z : ℂ) + A₂ z * P z * (dy φ z : ℂ)) =
      -∫ z in Metric.ball z₀ r₀, (A₁ z * Px z + A₂ z * Py z) * (φ z : ℂ))
    (helP : ∀ Q : ℂ → ℂ, ContDiff ℝ smTop Q → HasCompactSupport Q → tsupport Q ⊆ Metric.ball z₀ r₀ →
      ∫ z in Metric.ball z₀ r₀,
        (k z * (((Px z - Complex.I * A₁ z * P z) *
            starRingEnd ℂ (deriv (fun t : ℝ => Q (z + (t : ℂ))) 0 - Complex.I * A₁ z * Q z)).re +
          ((Py z - Complex.I * A₂ z * P z) *
            starRingEnd ℂ (deriv (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) 0 - Complex.I * A₂ z * Q z)).re) -
        s z / 2 * (q z - ‖P z‖ ^ 2) * (P z * starRingEnd ℂ (Q z)).re) = 0) :
    ∃ U_sm : Field, okS U_sm ∧
      U_sm.1 =ᵐ[volume.restrict (Metric.ball z₀ (r₀ / 2))] P ∧
      (fun z => (U_sm.2.1 z : ℂ)) =ᵐ[volume.restrict (Metric.ball z₀ (r₀ / 2))] A₁ ∧
      (fun z => (U_sm.2.2 z : ℂ)) =ᵐ[volume.restrict (Metric.ball z₀ (r₀ / 2))] A₂ ∧
      B U_sm =ᵐ[volume.restrict (Metric.ball z₀ (r₀ / 2))] Bf ∧
      LocalEL (Metric.ball z₀ (r₀ / 2)) k a s q H U_sm := by
  let O := Metric.ball z₀ r₀
  have hO_sub : ∀ z ∈ O, z ∈ closure Ω := fun z hz => subset_closure (hball_Ω hz)
  have hk_ne_O : ∀ z ∈ O, k z ≠ 0 := fun z hz => (hc.2.2.2.2.2 z (hO_sub z hz)).1.ne'
  have ha_ne_O : ∀ z ∈ O, a z ≠ 0 := fun z hz => (hc.2.2.2.2.2 z (hO_sub z hz)).2.1.ne'
  have hB_l2 : MemLp (fun z => (Bf z : ℂ)) 2 (volume.restrict O) :=
    (hA2x_l2.sub hA1y_l2).ae_eq hB_def
  -- Weak derivatives of `B = (Y + H) / a`
  let Bx : ℂ → ℝ := fun z => (Yx z + dx H z) / a z - (Y z + H z) * dx a z / a z ^ 2
  let By : ℂ → ℝ := fun z => (Yy z + dy H z) / a z - (Y z + H z) * dy a z / a z ^ 2
  -- Shrink slightly so `1/a`, `1/k` are bounded on `closedBall z₀ r_start`
  let r_s : ℝ := 7 * r₀ / 8
  have hr_s_pos : 0 < r_s := by dsimp [r_s]; positivity
  have hr_s_lt : r_s < r₀ := by dsimp [r_s]; linarith
  let Os := Metric.ball z₀ r_s
  have hOs_sub : Os ⊆ O := Metric.ball_subset_ball hr_s_lt.le
  have hOs_cl : Metric.closedBall z₀ r_s ⊆ O := Metric.closedBall_subset_ball hr_s_lt
  have hinv_a_cd : ContDiffOn ℝ smTop (fun z => ((a z)⁻¹ : ℂ)) Os :=
    (Complex.ofRealCLM.contDiff.comp hc.2.1).contDiffOn.inv fun z hz =>
      Complex.ofReal_ne_zero.mpr (ha_ne_O z (hOs_sub hz))
  have hinv_k_cd : ContDiffOn ℝ smTop (fun z => ((k z)⁻¹ : ℂ)) Os :=
    (Complex.ofRealCLM.contDiff.comp hc.1).contDiffOn.inv fun z hz =>
      Complex.ofReal_ne_zero.mpr (hk_ne_O z (hOs_sub hz))
  have hbd_cl : ∀ {f : ℂ → ℝ}, Continuous f → ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall z₀ r_s, |f z| ≤ M :=
    fun {f} hf => by
      obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r_s).exists_bound_of_continuousOn hf.continuousOn
      exact ⟨max M 0, le_max_right _ _, fun z hz => (by simpa [Real.norm_eq_abs] using hM z hz : |f z| ≤ M).trans (le_max_left _ _)⟩
  have hbd_cl_div : ∀ {f g : ℂ → ℝ}, Continuous f → Continuous g → (∀ z ∈ O, g z ≠ 0) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall z₀ r_s, |f z / g z| ≤ M :=
    fun {f g} hf hg hne => by
      obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r_s).exists_bound_of_continuousOn
        (hf.continuousOn.div hg.continuousOn fun z hz => hne z (hOs_cl hz))
      exact ⟨max M 0, le_max_right _ _, fun z hz => (by simpa [Real.norm_eq_abs, abs_div] using hM z hz : |f z / g z| ≤ M).trans (le_max_left _ _)⟩
  have hmemLp_Os : ∀ {g : ℂ → ℂ}, MemLp g 2 (volume.restrict O) → MemLp g 2 (volume.restrict Os) :=
    fun hg => hg.mono_measure (Measure.restrict_mono hOs_sub le_rfl)
  have hwg_Os : ∀ {u ux uy : ℂ → ℂ}, HasWeakGrad O u ux uy → HasWeakGrad Os u ux uy :=
    fun hw => hasWeakGrad_subset Metric.isOpen_ball Metric.isOpen_ball hOs_sub hw
  have hfin_Os : IsFiniteMeasure (volume.restrict Os) := ⟨by
    rw [Measure.restrict_apply_univ]; change volume (Metric.ball z₀ r_s) < ⊤; exact measure_ball_lt_top⟩
  have hmul_contOn : ∀ {f : ℂ → ℝ} {g : ℂ → ℂ}, ContinuousOn f (Metric.closedBall z₀ r_s) →
      MemLp g 2 (volume.restrict Os) → MemLp (fun z => (f z : ℂ) * g z) 2 (volume.restrict Os) := by
    intro f g hf hg
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r_s).exists_bound_of_continuousOn hf
    exact memLp_bdd_mul hg
      ((Complex.continuous_ofReal.comp_continuousOn (hf.mono Metric.ball_subset_closedBall)).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
        rw [Complex.norm_real]; exact hM z (Metric.ball_subset_closedBall hz))
  have hconst_contOn : ∀ {f : ℂ → ℝ}, ContinuousOn f (Metric.closedBall z₀ r_s) →
      MemLp (fun z => (f z : ℂ)) 2 (volume.restrict Os) := by
    intro f hf
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r_s).exists_bound_of_continuousOn hf
    exact MemLp.of_bound
      ((Complex.continuous_ofReal.comp_continuousOn (hf.mono Metric.ball_subset_closedBall)).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
      M
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
        rw [Complex.norm_real]; exact hM z (Metric.ball_subset_closedBall hz))
  have ha_ne_cl : ∀ z ∈ Metric.closedBall z₀ r_s, a z ≠ 0 := fun z hz => ha_ne_O z (hOs_cl hz)
  have hk_ne_cl : ∀ z ∈ Metric.closedBall z₀ r_s, k z ≠ 0 := fun z hz => hk_ne_O z (hOs_cl hz)
  have hia_c : ContinuousOn (fun z => (a z)⁻¹) (Metric.closedBall z₀ r_s) := hc.2.1.continuous.continuousOn.inv₀ ha_ne_cl
  have hBx_l2 : MemLp (fun z => (Bx z : ℂ)) 2 (volume.restrict Os) := by
    have heq : (fun z => (Bx z : ℂ)) = fun z =>
        (((a z)⁻¹ : ℝ) : ℂ) * (Yx z : ℂ) +
        ((dx H z / a z - H z * dx a z / a z ^ 2 : ℝ) : ℂ) -
        ((dx a z / a z ^ 2 : ℝ) : ℂ) * (Y z : ℂ) := by
      ext z; dsimp [Bx]; push_cast; ring
    have h1 : MemLp (fun z => (((a z)⁻¹ : ℝ) : ℂ) * (Yx z : ℂ)) 2 (volume.restrict Os) :=
      hmul_contOn hia_c (hmemLp_Os hYx_l2)
    have h2 : MemLp (fun z => ((dx H z / a z - H z * dx a z / a z ^ 2 : ℝ) : ℂ)) 2 (volume.restrict Os) :=
      hconst_contOn (((contDiff_dx hc.2.2.2.2.1).continuous.continuousOn.div hc.2.1.continuous.continuousOn ha_ne_cl).sub
        ((hc.2.2.2.2.1.continuous.continuousOn.mul (contDiff_dx hc.2.1).continuous.continuousOn).div
          (hc.2.1.continuous.continuousOn.pow 2) fun z hz => pow_ne_zero 2 (ha_ne_cl z hz)))
    have h3 : MemLp (fun z => ((dx a z / a z ^ 2 : ℝ) : ℂ) * (Y z : ℂ)) 2 (volume.restrict Os) :=
      hmul_contOn ((contDiff_dx hc.2.1).continuous.continuousOn.div (hc.2.1.continuous.continuousOn.pow 2)
        fun z hz => pow_ne_zero 2 (ha_ne_cl z hz)) (hmemLp_Os hY_l2)
    rw [heq]; exact (h1.add h2).sub h3
  have hBy_l2 : MemLp (fun z => (By z : ℂ)) 2 (volume.restrict Os) := by
    have heq : (fun z => (By z : ℂ)) = fun z =>
        (((a z)⁻¹ : ℝ) : ℂ) * (Yy z : ℂ) +
        ((dy H z / a z - H z * dy a z / a z ^ 2 : ℝ) : ℂ) -
        ((dy a z / a z ^ 2 : ℝ) : ℂ) * (Y z : ℂ) := by
      ext z; dsimp [By]; push_cast; ring
    have h1 : MemLp (fun z => (((a z)⁻¹ : ℝ) : ℂ) * (Yy z : ℂ)) 2 (volume.restrict Os) :=
      hmul_contOn hia_c (hmemLp_Os hYy_l2)
    have h2 : MemLp (fun z => ((dy H z / a z - H z * dy a z / a z ^ 2 : ℝ) : ℂ)) 2 (volume.restrict Os) :=
      hconst_contOn (((contDiff_dy hc.2.2.2.2.1).continuous.continuousOn.div hc.2.1.continuous.continuousOn ha_ne_cl).sub
        ((hc.2.2.2.2.1.continuous.continuousOn.mul (contDiff_dy hc.2.1).continuous.continuousOn).div
          (hc.2.1.continuous.continuousOn.pow 2) fun z hz => pow_ne_zero 2 (ha_ne_cl z hz)))
    have h3 : MemLp (fun z => ((dy a z / a z ^ 2 : ℝ) : ℂ) * (Y z : ℂ)) 2 (volume.restrict Os) :=
      hmul_contOn ((contDiff_dy hc.2.1).continuous.continuousOn.div (hc.2.1.continuous.continuousOn.pow 2)
        fun z hz => pow_ne_zero 2 (ha_ne_cl z hz)) (hmemLp_Os hY_l2)
    rw [heq]; exact (h1.add h2).sub h3
  have hwgY_s := hwg_Os hwgY
  have hY_def_s : ∀ᵐ z ∂(volume.restrict Os), Y z = a z * Bf z - H z :=
    ae_mono (Measure.restrict_mono hOs_sub le_rfl) hY_def
  have hB_def_s : ∀ᵐ z ∂(volume.restrict Os), A₂x z - A₁y z = (Bf z : ℂ) :=
    ae_mono (Measure.restrict_mono hOs_sub le_rfl) hB_def
  have hdiv_s : ∀ᵐ z ∂(volume.restrict Os), A₁x z + A₂y z = 0 :=
    ae_mono (Measure.restrict_mono hOs_sub le_rfl) hdiv
  have hwgB_s : HasWeakGrad Os (fun z => (Bf z : ℂ)) (fun z => (Bx z : ℂ)) (fun z => (By z : ℂ)) := by
    constructor <;> intro φ hφ hcs hts
    · let ψ : ℂ → ℝ := fun z => if z ∈ Os then φ z / a z else 0
      obtain ⟨hψ_cd, hψ_cs, hψ_ts, hdx_ψ, _⟩ := hwg_div_ball hc.2.1 (fun z hz => ha_ne_O z (hOs_sub hz)) φ hφ hcs hts
      have h1 : ∫ z in Os, (Y z : ℂ) * (dx ψ z : ℂ) = -∫ z in Os, (Yx z : ℂ) * (ψ z : ℂ) :=
        hwgY_s.1 ψ hψ_cd hψ_cs hψ_ts
      have hH_ibp : ∫ z in Os, (H z : ℂ) * (dx ψ z : ℂ) = -∫ z in Os, (dx H z : ℂ) * (ψ z : ℂ) := by
        have hr : ∫ z, H z * dx ψ z = -∫ z, dx H z * ψ z := integral_mul_dx_univ hc.2.2.2.2.1 hψ_cd hψ_cs
        have hψ0 : ∀ z, z ∉ Os → ψ z = 0 := fun z hz =>
          image_eq_zero_of_notMem_tsupport (f := ψ) fun hm => hz (hψ_ts hm)
        have hdxψ0 : ∀ z, z ∉ Os → dx ψ z = 0 := fun z hz =>
          dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun hm => hz (hψ_ts hm))
            fun _ hw => image_eq_zero_of_notMem_tsupport hw)
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Os) (f := fun z => H z * dx ψ z) fun z hz => by rw [hdxψ0 z hz, mul_zero],
            ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Os) (f := fun z => dx H z * ψ z) fun z hz => by rw [hψ0 z hz, mul_zero]] at hr
        have hL_c : (∫ z in Os, (H z : ℂ) * (dx ψ z : ℂ)) = ((∫ z in Os, H z * dx ψ z : ℝ) : ℂ) := by
          rw [show (fun z => (H z : ℂ) * (dx ψ z : ℂ)) = fun z => ((H z * dx ψ z : ℝ) : ℂ) from funext fun _ => by push_cast; rfl]
          exact integral_ofReal
        have hR_c : (∫ z in Os, (dx H z : ℂ) * (ψ z : ℂ)) = ((∫ z in Os, dx H z * ψ z : ℝ) : ℂ) := by
          rw [show (fun z => (dx H z : ℂ) * (ψ z : ℂ)) = fun z => ((dx H z * ψ z : ℝ) : ℂ) from funext fun _ => by push_cast; rfl]
          exact integral_ofReal
        rw [hL_c, hR_c, ← Complex.ofReal_neg, hr]
      have hiYdx := integrableOn_mul_ofReal_cont (hmemLp_Os hY_l2) (contDiff_dx hψ_cd).continuous
      have hiHdx := integrableOn_mul_ofReal_cont (hconst_contOn hc.2.2.2.2.1.continuous.continuousOn) (contDiff_dx hψ_cd).continuous
      have hiYa : IntegrableOn (fun z => (Y z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) Os := by
        have hc_t : ContinuousOn (fun z => φ z * dx a z / a z ^ 2) (Metric.closedBall z₀ r_s) :=
          (hφ.continuous.continuousOn.mul (contDiff_dx hc.2.1).continuous.continuousOn).div
            (hc.2.1.continuous.continuousOn.pow 2) fun z hz => pow_ne_zero 2 (ha_ne_cl z hz)
        exact ((hmul_contOn hc_t (hmemLp_Os hY_l2)).integrable one_le_two).congr
          (Filter.Eventually.of_forall fun _ => by ring)
      have hiHa : IntegrableOn (fun z => (H z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) Os := by
        have hc_t : ContinuousOn (fun z => H z * (φ z * dx a z / a z ^ 2)) (Metric.closedBall z₀ r_s) :=
          hc.2.2.2.2.1.continuous.continuousOn.mul
            ((hφ.continuous.continuousOn.mul (contDiff_dx hc.2.1).continuous.continuousOn).div
              (hc.2.1.continuous.continuousOn.pow 2) fun z hz => pow_ne_zero 2 (ha_ne_cl z hz))
        exact ((hconst_contOn hc_t).integrable one_le_two).congr
          (Filter.Eventually.of_forall fun _ => by push_cast; rfl)
      have hiYx := integrableOn_mul_ofReal_cont (hmemLp_Os hYx_l2) hψ_cd.continuous
      have hidxH := integrableOn_mul_ofReal_cont (hconst_contOn (contDiff_dx hc.2.2.2.2.1).continuous.continuousOn) hψ_cd.continuous
      have hL : ∫ z in Os, (Bf z : ℂ) * (dx φ z : ℂ) =
          (∫ z in Os, (Y z : ℂ) * (dx ψ z : ℂ)) + (∫ z in Os, (H z : ℂ) * (dx ψ z : ℂ)) +
          (∫ z in Os, (Y z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) +
          (∫ z in Os, (H z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) := by
        rw [← integral_add (f := fun z => (Y z : ℂ) * (dx ψ z : ℂ)) (g := fun z => (H z : ℂ) * (dx ψ z : ℂ)) hiYdx hiHdx,
            ← integral_add (f := fun z => (Y z : ℂ) * (dx ψ z : ℂ) + (H z : ℂ) * (dx ψ z : ℂ)) (g := fun z => (Y z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) (hiYdx.add hiHdx) hiYa,
            ← integral_add (f := fun z => (Y z : ℂ) * (dx ψ z : ℂ) + (H z : ℂ) * (dx ψ z : ℂ) + (Y z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) (g := fun z => (H z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) ((hiYdx.add hiHdx).add hiYa) hiHa]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hY_def_s] with z hz hYz
        have haz := ha_ne_O z (hOs_sub hz)
        have hBz : Bf z = (Y z + H z) / a z := by rw [hYz]; field_simp [haz]; ring
        rw [hBz, hdx_ψ z hz]; push_cast; field_simp [haz]; ring
      have hR : -∫ z in Os, (Bx z : ℂ) * (φ z : ℂ) =
          -(∫ z in Os, (Yx z : ℂ) * (ψ z : ℂ)) + -(∫ z in Os, (dx H z : ℂ) * (ψ z : ℂ)) +
          (∫ z in Os, (Y z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) +
          (∫ z in Os, (H z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) := by
        have hneg : -(∫ z in Os, (Yx z : ℂ) * (ψ z : ℂ)) + -(∫ z in Os, (dx H z : ℂ) * (ψ z : ℂ)) +
            (∫ z in Os, (Y z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) +
            (∫ z in Os, (H z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) =
            -((((∫ z in Os, (Yx z : ℂ) * (ψ z : ℂ)) + ∫ z in Os, (dx H z : ℂ) * (ψ z : ℂ)) -
              ∫ z in Os, (Y z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) -
              ∫ z in Os, (H z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) := by ring
        rw [hneg,
            ← integral_add (f := fun z => (Yx z : ℂ) * (ψ z : ℂ)) (g := fun z => (dx H z : ℂ) * (ψ z : ℂ)) hiYx hidxH,
            ← integral_sub (f := fun z => (Yx z : ℂ) * (ψ z : ℂ) + (dx H z : ℂ) * (ψ z : ℂ)) (g := fun z => (Y z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) (hiYx.add hidxH) hiYa,
            ← integral_sub (f := fun z => (Yx z : ℂ) * (ψ z : ℂ) + (dx H z : ℂ) * (ψ z : ℂ) - (Y z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) (g := fun z => (H z : ℂ) * ((φ z * dx a z / a z ^ 2 : ℝ) : ℂ)) ((hiYx.add hidxH).sub hiYa) hiHa]
        congr 1; refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
        have haz := ha_ne_O z (hOs_sub hz)
        dsimp [Bx, ψ]; rw [ite_eq_left hz]; push_cast; field_simp [haz]; ring
      rw [hL, hR, h1, hH_ibp]
    · let ψ : ℂ → ℝ := fun z => if z ∈ Os then φ z / a z else 0
      obtain ⟨hψ_cd, hψ_cs, hψ_ts, _, hdy_ψ⟩ := hwg_div_ball hc.2.1 (fun z hz => ha_ne_O z (hOs_sub hz)) φ hφ hcs hts
      have h1 : ∫ z in Os, (Y z : ℂ) * (dy ψ z : ℂ) = -∫ z in Os, (Yy z : ℂ) * (ψ z : ℂ) :=
        hwgY_s.2 ψ hψ_cd hψ_cs hψ_ts
      have hH_ibp : ∫ z in Os, (H z : ℂ) * (dy ψ z : ℂ) = -∫ z in Os, (dy H z : ℂ) * (ψ z : ℂ) := by
        have hr : ∫ z, H z * dy ψ z = -∫ z, dy H z * ψ z := integral_mul_dy_univ hc.2.2.2.2.1 hψ_cd hψ_cs
        have hψ0 : ∀ z, z ∉ Os → ψ z = 0 := fun z hz =>
          image_eq_zero_of_notMem_tsupport (f := ψ) fun hm => hz (hψ_ts hm)
        have hdyψ0 : ∀ z, z ∉ Os → dy ψ z = 0 := fun z hz =>
          dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds fun hm => hz (hψ_ts hm))
            fun _ hw => image_eq_zero_of_notMem_tsupport hw)
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Os) (f := fun z => H z * dy ψ z) fun z hz => by rw [hdyψ0 z hz, mul_zero],
            ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Os) (f := fun z => dy H z * ψ z) fun z hz => by rw [hψ0 z hz, mul_zero]] at hr
        have hL_c : (∫ z in Os, (H z : ℂ) * (dy ψ z : ℂ)) = ((∫ z in Os, H z * dy ψ z : ℝ) : ℂ) := by
          rw [show (fun z => (H z : ℂ) * (dy ψ z : ℂ)) = fun z => ((H z * dy ψ z : ℝ) : ℂ) from funext fun _ => by push_cast; rfl]
          exact integral_ofReal
        have hR_c : (∫ z in Os, (dy H z : ℂ) * (ψ z : ℂ)) = ((∫ z in Os, dy H z * ψ z : ℝ) : ℂ) := by
          rw [show (fun z => (dy H z : ℂ) * (ψ z : ℂ)) = fun z => ((dy H z * ψ z : ℝ) : ℂ) from funext fun _ => by push_cast; rfl]
          exact integral_ofReal
        rw [hL_c, hR_c, ← Complex.ofReal_neg, hr]
      have hiYdy := integrableOn_mul_ofReal_cont (hmemLp_Os hY_l2) (contDiff_dy hψ_cd).continuous
      have hiHdy := integrableOn_mul_ofReal_cont (hconst_contOn hc.2.2.2.2.1.continuous.continuousOn) (contDiff_dy hψ_cd).continuous
      have hiYa : IntegrableOn (fun z => (Y z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) Os := by
        have hc_t : ContinuousOn (fun z => φ z * dy a z / a z ^ 2) (Metric.closedBall z₀ r_s) :=
          (hφ.continuous.continuousOn.mul (contDiff_dy hc.2.1).continuous.continuousOn).div
            (hc.2.1.continuous.continuousOn.pow 2) fun z hz => pow_ne_zero 2 (ha_ne_cl z hz)
        exact ((hmul_contOn hc_t (hmemLp_Os hY_l2)).integrable one_le_two).congr
          (Filter.Eventually.of_forall fun _ => by ring)
      have hiHa : IntegrableOn (fun z => (H z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) Os := by
        have hc_t : ContinuousOn (fun z => H z * (φ z * dy a z / a z ^ 2)) (Metric.closedBall z₀ r_s) :=
          hc.2.2.2.2.1.continuous.continuousOn.mul
            ((hφ.continuous.continuousOn.mul (contDiff_dy hc.2.1).continuous.continuousOn).div
              (hc.2.1.continuous.continuousOn.pow 2) fun z hz => pow_ne_zero 2 (ha_ne_cl z hz))
        exact ((hconst_contOn hc_t).integrable one_le_two).congr
          (Filter.Eventually.of_forall fun _ => by push_cast; rfl)
      have hiYy := integrableOn_mul_ofReal_cont (hmemLp_Os hYy_l2) hψ_cd.continuous
      have hidyH := integrableOn_mul_ofReal_cont (hconst_contOn (contDiff_dy hc.2.2.2.2.1).continuous.continuousOn) hψ_cd.continuous
      have hL : ∫ z in Os, (Bf z : ℂ) * (dy φ z : ℂ) =
          (∫ z in Os, (Y z : ℂ) * (dy ψ z : ℂ)) + (∫ z in Os, (H z : ℂ) * (dy ψ z : ℂ)) +
          (∫ z in Os, (Y z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) +
          (∫ z in Os, (H z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) := by
        rw [← integral_add (f := fun z => (Y z : ℂ) * (dy ψ z : ℂ)) (g := fun z => (H z : ℂ) * (dy ψ z : ℂ)) hiYdy hiHdy,
            ← integral_add (f := fun z => (Y z : ℂ) * (dy ψ z : ℂ) + (H z : ℂ) * (dy ψ z : ℂ)) (g := fun z => (Y z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) (hiYdy.add hiHdy) hiYa,
            ← integral_add (f := fun z => (Y z : ℂ) * (dy ψ z : ℂ) + (H z : ℂ) * (dy ψ z : ℂ) + (Y z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) (g := fun z => (H z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) ((hiYdy.add hiHdy).add hiYa) hiHa]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hY_def_s] with z hz hYz
        have haz := ha_ne_O z (hOs_sub hz)
        have hBz : Bf z = (Y z + H z) / a z := by rw [hYz]; field_simp [haz]; ring
        rw [hBz, hdy_ψ z hz]; push_cast; field_simp [haz]; ring
      have hR : -∫ z in Os, (By z : ℂ) * (φ z : ℂ) =
          -(∫ z in Os, (Yy z : ℂ) * (ψ z : ℂ)) + -(∫ z in Os, (dy H z : ℂ) * (ψ z : ℂ)) +
          (∫ z in Os, (Y z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) +
          (∫ z in Os, (H z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) := by
        have hneg : -(∫ z in Os, (Yy z : ℂ) * (ψ z : ℂ)) + -(∫ z in Os, (dy H z : ℂ) * (ψ z : ℂ)) +
            (∫ z in Os, (Y z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) +
            (∫ z in Os, (H z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) =
            -((((∫ z in Os, (Yy z : ℂ) * (ψ z : ℂ)) + ∫ z in Os, (dy H z : ℂ) * (ψ z : ℂ)) -
              ∫ z in Os, (Y z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) -
              ∫ z in Os, (H z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) := by ring
        rw [hneg,
            ← integral_add (f := fun z => (Yy z : ℂ) * (ψ z : ℂ)) (g := fun z => (dy H z : ℂ) * (ψ z : ℂ)) hiYy hidyH,
            ← integral_sub (f := fun z => (Yy z : ℂ) * (ψ z : ℂ) + (dy H z : ℂ) * (ψ z : ℂ)) (g := fun z => (Y z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) (hiYy.add hidyH) hiYa,
            ← integral_sub (f := fun z => (Yy z : ℂ) * (ψ z : ℂ) + (dy H z : ℂ) * (ψ z : ℂ) - (Y z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) (g := fun z => (H z : ℂ) * ((φ z * dy a z / a z ^ 2 : ℝ) : ℂ)) ((hiYy.add hidyH).sub hiYa) hiHa]
        congr 1; refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz => ?_
        have haz := ha_ne_O z (hOs_sub hz)
        dsimp [By, ψ]; rw [ite_eq_left hz]; push_cast; field_simp [haz]; ring
      rw [hL, hR, h1, hH_ibp]
  have hlapA := weak_lap_A_of_curl_div hr_s_pos
    ⟨hmemLp_Os hA1x_l2, hmemLp_Os hA1y_l2, hmemLp_Os hA2x_l2, hmemLp_Os hA2y_l2⟩
    (hmemLp_Os hB_l2) (hwg_Os hwgA1) (hwg_Os hwgA2) hwgB_s hB_def_s hdiv_s
  -- Weak Laplacian equation for `P`: `∫ (Px dx φ + Py dy φ) = -∫ FP φ` on `Os`
  -- Step 1: `A₁, A₂ ∈ LocalHs 2` and `∇A ∈ LocalHs 1` on `r_0 = 13 * r₀ / 16`
  let r_m0 : ℝ := 27 * r₀ / 32
  let r_0 : ℝ := 13 * r₀ / 16
  have hr_m0_pos : 0 < r_m0 := by dsimp [r_m0]; positivity
  have hr_m0_lt : r_m0 < r_s := by dsimp [r_m0, r_s]; linarith
  have hr_0_pos : 0 < r_0 := by dsimp [r_0]; positivity
  have hr_0_lt : r_0 < r_m0 := by dsimp [r_0, r_m0]; linarith
  have hA1_0 := localHs_lap_gain hr_s_pos hr_0_pos hr_0_lt hr_m0_lt (hwg_Os hwgA1)
    hlapA.1 (hmemLp_Os hA1_l2) (hmemLp_Os hA1x_l2) (hmemLp_Os hA1y_l2) hBy_l2.neg
    (localHs_zero_of_memLp hr_s_pos hr_m0_lt.le (hmemLp_Os hA1_l2))
    (localHs_zero_of_memLp hr_s_pos hr_m0_lt.le (hmemLp_Os hA1x_l2))
    (localHs_zero_of_memLp hr_s_pos hr_m0_lt.le (hmemLp_Os hA1y_l2))
    (localHs_zero_of_memLp hr_s_pos hr_m0_lt.le hBy_l2.neg)
  have hA2_0 := localHs_lap_gain hr_s_pos hr_0_pos hr_0_lt hr_m0_lt (hwg_Os hwgA2)
    hlapA.2 (hmemLp_Os hA2_l2) (hmemLp_Os hA2x_l2) (hmemLp_Os hA2y_l2) hBx_l2
    (localHs_zero_of_memLp hr_s_pos hr_m0_lt.le (hmemLp_Os hA2_l2))
    (localHs_zero_of_memLp hr_s_pos hr_m0_lt.le (hmemLp_Os hA2x_l2))
    (localHs_zero_of_memLp hr_s_pos hr_m0_lt.le (hmemLp_Os hA2y_l2))
    (localHs_zero_of_memLp hr_s_pos hr_m0_lt.le hBx_l2)
  -- Now `A₁, A₂` are a.e. bounded on `O0 := ball z₀ r_0`!
  let O0 := Metric.ball z₀ r_0
  have hO0_sub_s : O0 ⊆ Os := Metric.ball_subset_ball (hr_0_lt.trans hr_m0_lt).le
  have hO0_sub : O0 ⊆ O := hO0_sub_s.trans hOs_sub
  obtain ⟨MA1, hMA1_nn, hMA1_bd⟩ := localHs_bdd_ae hr_s_pos (hr_0_lt.trans hr_m0_lt).le hA1_0.1
  obtain ⟨MA2, hMA2_nn, hMA2_bd⟩ := localHs_bdd_ae hr_s_pos (hr_0_lt.trans hr_m0_lt).le hA2_0.1
  have hP_bd_0 : ∀ᵐ z ∂(volume.restrict O0), ‖P z‖ ≤ M_P := ae_mono (Measure.restrict_mono hO0_sub le_rfl) hP_bdd
  have hmemLp_O0 : ∀ {g : ℂ → ℂ}, MemLp g 2 (volume.restrict Os) → MemLp g 2 (volume.restrict O0) :=
    fun hg => hg.mono_measure (Measure.restrict_mono hO0_sub_s le_rfl)
  have hmul_cont0 : ∀ {f : ℂ → ℝ} {g : ℂ → ℂ}, ContinuousOn f (Metric.closedBall z₀ r_s) →
      MemLp g 2 (volume.restrict O0) → MemLp (fun z => (f z : ℂ) * g z) 2 (volume.restrict O0) := by
    intro f g hf hg
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r_s).exists_bound_of_continuousOn hf
    exact memLp_bdd_mul hg
      ((Complex.continuous_ofReal.comp_continuousOn (hf.mono (hO0_sub_s.trans Metric.ball_subset_closedBall))).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
        rw [Complex.norm_real]; exact hM z (Metric.ball_subset_closedBall (hO0_sub_s hz)))
  have hdkx_c : ContinuousOn (fun z => dx k z / k z) (Metric.closedBall z₀ r_s) :=
    (contDiff_dx hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hk_ne_cl
  have hdky_c : ContinuousOn (fun z => dy k z / k z) (Metric.closedBall z₀ r_s) :=
    (contDiff_dy hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hk_ne_cl
  have hs2k_c : ContinuousOn (fun z => s z / (2 * k z)) (Metric.closedBall z₀ r_s) :=
    hc.2.2.1.continuous.continuousOn.div (continuousOn_const.mul hc.1.continuous.continuousOn)
      fun z hz => mul_ne_zero two_ne_zero (hk_ne_cl z hz)
  have hfin_O0 : IsFiniteMeasure (volume.restrict O0) := ⟨by
    rw [Measure.restrict_apply_univ]; change volume (Metric.ball z₀ r_0) < ⊤; exact measure_ball_lt_top⟩
  let FP : ℂ → ℂ := fun z =>
    -((dx k z / k z : ℝ) : ℂ) * Px z - ((dy k z / k z : ℝ) : ℂ) * Py z +
    2 * Complex.I * (A₁ z * Px z + A₂ z * Py z) +
    Complex.I * (((dx k z / k z : ℝ) : ℂ) * A₁ z + ((dy k z / k z : ℝ) : ℂ) * A₂ z) * P z +
    (A₁ z ^ 2 + A₂ z ^ 2 - ((s z / (2 * k z) * (q z - ‖P z‖ ^ 2) : ℝ) : ℂ)) * P z
  have hFP_l2 : MemLp FP 2 (volume.restrict O0) := by
    have hPx0 := hmemLp_O0 (hmemLp_Os hPx_l2); have hPy0 := hmemLp_O0 (hmemLp_Os hPy_l2)
    have hP0 := hmemLp_O0 (hmemLp_Os hP_l2)
    have hA10 := hmemLp_O0 (hmemLp_Os hA1_l2); have hA20 := hmemLp_O0 (hmemLp_Os hA2_l2)
    have ht1 : MemLp (fun z => -((dx k z / k z : ℝ) : ℂ) * Px z) 2 (volume.restrict O0) :=
      (hmul_cont0 hdkx_c hPx0).neg.ae_eq (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.neg_apply]; ring)
    have ht2 : MemLp (fun z => ((dy k z / k z : ℝ) : ℂ) * Py z) 2 (volume.restrict O0) := hmul_cont0 hdky_c hPy0
    have ht3 : MemLp (fun z => 2 * Complex.I * (A₁ z * Px z + A₂ z * Py z)) 2 (volume.restrict O0) :=
      ((memLp_bdd_mul hPx0 hA10.aestronglyMeasurable hMA1_bd).add
       (memLp_bdd_mul hPy0 hA20.aestronglyMeasurable hMA2_bd)).const_mul (2 * Complex.I)
    have ht4 : MemLp (fun z => Complex.I * (((dx k z / k z : ℝ) : ℂ) * A₁ z + ((dy k z / k z : ℝ) : ℂ) * A₂ z) * P z) 2 (volume.restrict O0) := by
      have hmid := (hmul_cont0 hdkx_c hA10).add (hmul_cont0 hdky_c hA20)
      exact (memLp_bdd_mul (hmid.const_mul Complex.I) hP0.aestronglyMeasurable hP_bd_0).ae_eq
        (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; ring)
    have ht5 : MemLp (fun z => (A₁ z ^ 2 + A₂ z ^ 2 - ((s z / (2 * k z) * (q z - ‖P z‖ ^ 2) : ℝ) : ℂ)) * P z) 2 (volume.restrict O0) := by
      have ha12 : MemLp (fun z => A₁ z ^ 2 * P z) 2 (volume.restrict O0) :=
        memLp_bdd_mul (memLp_bdd_mul hP0 hA10.aestronglyMeasurable hMA1_bd) hA10.aestronglyMeasurable hMA1_bd
          |>.ae_eq (Filter.Eventually.of_forall fun _ => by ring)
      have ha22 : MemLp (fun z => A₂ z ^ 2 * P z) 2 (volume.restrict O0) :=
        memLp_bdd_mul (memLp_bdd_mul hP0 hA20.aestronglyMeasurable hMA2_bd) hA20.aestronglyMeasurable hMA2_bd
          |>.ae_eq (Filter.Eventually.of_forall fun _ => by ring)
      obtain ⟨Mq, hMq⟩ := (isCompact_closedBall z₀ r_s).exists_bound_of_continuousOn hc.2.2.2.1.continuous.continuousOn
      have hqP : MemLp (fun z => ((q z - ‖P z‖ ^ 2 : ℝ) : ℂ) * P z) 2 (volume.restrict O0) :=
        memLp_bdd_mul (c := max Mq 0 + M_P ^ 2) hP0
          (((Complex.continuous_ofReal.comp_continuousOn (hc.2.2.2.1.continuous.continuousOn.mono (hO0_sub_s.trans Metric.ball_subset_closedBall)))
            |>.aestronglyMeasurable Metric.isOpen_ball.measurableSet |>.sub
            (Complex.continuous_ofReal.comp_aestronglyMeasurable (hP0.aestronglyMeasurable.norm.pow 2))).congr
            (Filter.Eventually.of_forall fun z => by dsimp only [Pi.sub_apply, Function.comp_apply, Pi.pow_apply]; push_cast; rfl))
          ((ae_restrict_mem Metric.isOpen_ball.measurableSet).and hP_bd_0 |>.mono fun z ⟨hz, hPz⟩ => by
            rw [Complex.norm_real, Real.norm_eq_abs]
            have hq1 : |q z| ≤ max Mq 0 := (by simpa [Real.norm_eq_abs] using hMq z (Metric.ball_subset_closedBall (hO0_sub_s hz)) : |q z| ≤ Mq).trans (le_max_left _ _)
            have hp2 : ‖P z‖ ^ 2 ≤ M_P ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPz 2
            exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg ‖P z‖)]; linarith only [hq1, hp2]))
      have ht5c := hmul_cont0 hs2k_c hqP
      exact ((ha12.add ha22).sub ht5c).ae_eq (Filter.Eventually.of_forall fun z => by
        dsimp only [Pi.add_apply, Pi.sub_apply]; push_cast; ring)
    exact (((ht1.sub ht2).add ht3).add ht4).add ht5
  -- Weak Laplacian equation for `P` on `O0`
  have hFP_weak : ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ O0 →
      ∫ z in O0, (Px z * (dx φ z : ℂ) + Py z * (dy φ z : ℂ)) = -∫ z in O0, FP z * (φ z : ℂ) :=
    fun φ hφ hcs hts =>
      gl_boot_FP_weak (hr_0_lt.trans hr_m0_lt).le hr_s_lt.le
        hc.1 (fun z hz => hk_ne_O z (hOs_sub hz)) (hA_re.mono fun _ h => ⟨h.1, h.2.1⟩)
        (hmemLp_O0 (hmemLp_Os hPx_l2)) (hmemLp_O0 (hmemLp_Os hPy_l2)) hA_ibp
        (fun φ' hφ' _ _ =>
          ⟨(integrableOn_mul_ofReal_cont (memLp_bdd_mul (hmemLp_O0 (hmemLp_Os hA1_l2)) (hmemLp_O0 (hmemLp_Os hP_l2)).aestronglyMeasurable hP_bd_0
              |>.ae_eq (Filter.Eventually.of_forall fun _ => by ring)) (contDiff_dx hφ').continuous).add
            (integrableOn_mul_ofReal_cont (memLp_bdd_mul (hmemLp_O0 (hmemLp_Os hA2_l2)) (hmemLp_O0 (hmemLp_Os hP_l2)).aestronglyMeasurable hP_bd_0
              |>.ae_eq (Filter.Eventually.of_forall fun _ => by ring)) (contDiff_dy hφ').continuous),
           integrableOn_mul_ofReal_cont
            ((memLp_bdd_mul (hmemLp_O0 (hmemLp_Os hPx_l2)) (hmemLp_O0 (hmemLp_Os hA1_l2)).aestronglyMeasurable hMA1_bd).add
             (memLp_bdd_mul (hmemLp_O0 (hmemLp_Os hPy_l2)) (hmemLp_O0 (hmemLp_Os hA2_l2)).aestronglyMeasurable hMA2_bd)) hφ'.continuous⟩)
        hFP_l2 helP φ hφ hcs hts
  -- Base case for `P` on `r_1 = 3 * r₀ / 4`
  have hwgP_0 : HasWeakGrad O0 P Px Py := hasWeakGrad_subset Metric.isOpen_ball Metric.isOpen_ball hO0_sub hwgP
  let r_1m : ℝ := 25 * r₀ / 32
  let r_1 : ℝ := 3 * r₀ / 4
  have hr_1m_pos : 0 < r_1m := by dsimp [r_1m]; positivity
  have hr_1m_lt : r_1m < r_0 := by dsimp [r_1m, r_0]; linarith
  have hr_1_pos : 0 < r_1 := by dsimp [r_1]; positivity
  have hr_1_lt : r_1 < r_1m := by dsimp [r_1, r_1m]; linarith
  have hP_0 := localHs_lap_gain hr_0_pos hr_1_pos hr_1_lt hr_1m_lt hwgP_0
    hFP_weak (hmemLp_O0 (hmemLp_Os hP_l2)) (hmemLp_O0 (hmemLp_Os hPx_l2)) (hmemLp_O0 (hmemLp_Os hPy_l2)) hFP_l2
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le (hmemLp_O0 (hmemLp_Os hP_l2)))
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le (hmemLp_O0 (hmemLp_Os hPx_l2)))
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le (hmemLp_O0 (hmemLp_Os hPy_l2)))
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le hFP_l2)
  -- Helper: shrink `LocalHs` scale from `r_s` to `r_0` (just by `localHs_zero_of_memLp` — wait: easier to use scale `r_0` for the ENTIRE induction!)
  -- Do `A₁, A₂` induction at scale `r_0` directly via `hA1_0_on_0`, `hA2_0_on_0`!
  -- Actually `hA1_0` is at scale `r_s`, `hP_0` is at scale `r_0`: convert `hP_0`? Even easier: prove `hFP_weak` at scale `r_0`, AND just apply `localHs_lap_gain` at scale `r_0` for `A₁, A₂` using `hA1_0`? No, we only need `P, A₁, A₂` all at scale `r_0`!
  -- Wait: for `A₁, A₂` at scale `r_0`: we only need `localHs_zero_of_memLp hr_0_pos` on `O0` for the base case!
  have hwgA1_0 : HasWeakGrad O0 A₁ A₁x A₁y := hasWeakGrad_subset Metric.isOpen_ball Metric.isOpen_ball hO0_sub hwgA1
  have hwgA2_0 : HasWeakGrad O0 A₂ A₂x A₂y := hasWeakGrad_subset Metric.isOpen_ball Metric.isOpen_ball hO0_sub hwgA2
  have hwgY_0 : HasWeakGrad O0 (fun z => (Y z : ℂ)) (fun z => (Yx z : ℂ)) (fun z => (Yy z : ℂ)) :=
    hasWeakGrad_subset Metric.isOpen_ball Metric.isOpen_ball hO0_sub hwgY
  have hwgB_0 : HasWeakGrad O0 (fun z => (Bf z : ℂ)) (fun z => (Bx z : ℂ)) (fun z => (By z : ℂ)) :=
    hasWeakGrad_subset Metric.isOpen_ball Metric.isOpen_ball hO0_sub_s hwgB_s
  have hlapA_0 := weak_lap_A_of_curl_div hr_0_pos
    ⟨hmemLp_O0 (hmemLp_Os hA1x_l2), hmemLp_O0 (hmemLp_Os hA1y_l2), hmemLp_O0 (hmemLp_Os hA2x_l2), hmemLp_O0 (hmemLp_Os hA2y_l2)⟩
    (hmemLp_O0 (hmemLp_Os hB_l2)) hwgA1_0 hwgA2_0 hwgB_0
    (ae_mono (Measure.restrict_mono hO0_sub_s le_rfl) hB_def_s)
    (ae_mono (Measure.restrict_mono hO0_sub_s le_rfl) hdiv_s)
  -- Bootstrapped radii `rad m = 5*r₀/8 + (r₀/8)/(m+1)`, strictly decreasing from `r_1 = 3*r₀/4` to `5*r₀/8`
  let rad : ℕ → ℝ := fun m => 5 * r₀ / 8 + (r₀ / 8) / (m + 1 : ℝ)
  have hrad_pos : ∀ m, 0 < rad m := fun m => by dsimp [rad]; positivity
  have hrad_hi : ∀ m, 5 * r₀ / 8 < rad m := fun m => by dsimp [rad]; linarith [show (0 : ℝ) < (r₀ / 8) / (m + 1 : ℝ) by positivity]
  have hrad_lt_0 : ∀ m, rad m < r_0 := fun m => by
    dsimp [rad, r_0]
    have : (r₀ / 8) / (m + 1 : ℝ) ≤ r₀ / 8 := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hrad_anti : ∀ m, rad (m + 1) < rad m := fun m => by
    dsimp [rad]
    have hlt : (r₀ / 8) / ((m + 1 : ℕ) + 1 : ℝ) < (r₀ / 8) / (m + 1 : ℝ) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by push_cast; linarith)
    linarith
  -- Smooth coefficient wrappers on `O0`
  have hsm_k : ContDiffOn ℝ smTop (fun z => (k z : ℂ)) O0 := (Complex.ofRealCLM.contDiff.comp hc.1).contDiffOn
  have hsm_a : ContDiffOn ℝ smTop (fun z => (a z : ℂ)) O0 := (Complex.ofRealCLM.contDiff.comp hc.2.1).contDiffOn
  have hsm_ia : ContDiffOn ℝ smTop (fun z => ((a z)⁻¹ : ℂ)) O0 :=
    (Complex.ofRealCLM.contDiff.contDiffOn.comp (hc.2.1.contDiffOn.inv fun z hz => ha_ne_O z (hO0_sub hz)) (Set.mapsTo_univ _ _)).congr
      fun z _ => by simp [Complex.ofReal_inv]
  have hsm_ia2 : ContDiffOn ℝ smTop (fun z => ((a z ^ 2 : ℝ) : ℂ)⁻¹) O0 :=
    (Complex.ofRealCLM.contDiff.contDiffOn.comp ((hc.2.1.pow 2).contDiffOn.inv fun z hz => pow_ne_zero 2 (ha_ne_O z (hO0_sub hz))) (Set.mapsTo_univ _ _)).congr
      fun z _ => by simp [Complex.ofReal_inv]
  have hsm_dkx : ContDiffOn ℝ smTop (fun z => ((dx k z / k z : ℝ) : ℂ)) O0 :=
    Complex.ofRealCLM.contDiff.contDiffOn.comp
      ((contDiff_dx hc.1).contDiffOn.div hc.1.contDiffOn fun z hz => hk_ne_O z (hO0_sub hz)) (Set.mapsTo_univ _ _)
  have hsm_dky : ContDiffOn ℝ smTop (fun z => ((dy k z / k z : ℝ) : ℂ)) O0 :=
    Complex.ofRealCLM.contDiff.contDiffOn.comp
      ((contDiff_dy hc.1).contDiffOn.div hc.1.contDiffOn fun z hz => hk_ne_O z (hO0_sub hz)) (Set.mapsTo_univ _ _)
  have hsm_s2k : ContDiffOn ℝ smTop (fun z => ((s z / (2 * k z) : ℝ) : ℂ)) O0 :=
    Complex.ofRealCLM.contDiff.contDiffOn.comp
      (hc.2.2.1.contDiffOn.div (contDiffOn_const.mul hc.1.contDiffOn) fun z hz => mul_ne_zero two_ne_zero (hk_ne_O z (hO0_sub hz))) (Set.mapsTo_univ _ _)
  have hsm_q : ContDiffOn ℝ smTop (fun z => (q z : ℂ)) O0 := (Complex.ofRealCLM.contDiff.comp hc.2.2.2.1).contDiffOn
  have hsm_H : ContDiffOn ℝ smTop (fun z => (H z : ℂ)) O0 := (Complex.ofRealCLM.contDiff.comp hc.2.2.2.2.1).contDiffOn
  have hsm_dxa : ContDiffOn ℝ smTop (fun z => (dx a z : ℂ)) O0 := (Complex.ofRealCLM.contDiff.comp (contDiff_dx hc.2.1)).contDiffOn
  have hsm_dya : ContDiffOn ℝ smTop (fun z => (dy a z : ℂ)) O0 := (Complex.ofRealCLM.contDiff.comp (contDiff_dy hc.2.1)).contDiffOn
  have hsm_dxH : ContDiffOn ℝ smTop (fun z => (dx H z : ℂ)) O0 := (Complex.ofRealCLM.contDiff.comp (contDiff_dx hc.2.2.2.2.1)).contDiffOn
  have hsm_dyH : ContDiffOn ℝ smTop (fun z => (dy H z : ℂ)) O0 := (Complex.ofRealCLM.contDiff.comp (contDiff_dy hc.2.2.2.2.1)).contDiffOn
  have hsm_c : ∀ {r : ℝ} {f : ℂ → ℂ}, 0 < r → r < r_0 → LocalHs z₀ r_0 0 f r → True := fun _ _ _ => trivial
  -- Base case at `rad 0 = r_1`: `P, A₁, A₂ ∈ LocalHs 2` and `Px, Py, A₁x, A₁y, A₂x, A₂y ∈ LocalHs 1` (all at scale `r_0`!)
  have hA1_b0 := localHs_lap_gain hr_0_pos hr_1_pos hr_1_lt hr_1m_lt hwgA1_0
    hlapA_0.1 (hmemLp_O0 (hmemLp_Os hA1_l2)) (hmemLp_O0 (hmemLp_Os hA1x_l2)) (hmemLp_O0 (hmemLp_Os hA1y_l2)) (hmemLp_O0 hBy_l2.neg)
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le (hmemLp_O0 (hmemLp_Os hA1_l2)))
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le (hmemLp_O0 (hmemLp_Os hA1x_l2)))
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le (hmemLp_O0 (hmemLp_Os hA1y_l2)))
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le (hmemLp_O0 hBy_l2.neg))
  have hA2_b0 := localHs_lap_gain hr_0_pos hr_1_pos hr_1_lt hr_1m_lt hwgA2_0
    hlapA_0.2 (hmemLp_O0 (hmemLp_Os hA2_l2)) (hmemLp_O0 (hmemLp_Os hA2x_l2)) (hmemLp_O0 (hmemLp_Os hA2y_l2)) (hmemLp_O0 hBx_l2)
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le (hmemLp_O0 (hmemLp_Os hA2_l2)))
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le (hmemLp_O0 (hmemLp_Os hA2x_l2)))
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le (hmemLp_O0 (hmemLp_Os hA2y_l2)))
    (localHs_zero_of_memLp hr_0_pos hr_1m_lt.le (hmemLp_O0 hBx_l2))
  -- Induction on `n : ℕ`: at `m = n + 1`, `P, A₁, A₂ ∈ LocalHs (m + 1) (rad n)` and `grads ∈ LocalHs m (rad n)`
  have hind : ∀ n : ℕ,
      let m := n + 1
      let r := rad n
      LocalHs z₀ r_0 (m + 1) P r ∧ LocalHs z₀ r_0 m Px r ∧ LocalHs z₀ r_0 m Py r ∧
      LocalHs z₀ r_0 (m + 1) A₁ r ∧ LocalHs z₀ r_0 m A₁x r ∧ LocalHs z₀ r_0 m A₁y r ∧
      LocalHs z₀ r_0 (m + 1) A₂ r ∧ LocalHs z₀ r_0 m A₂x r ∧ LocalHs z₀ r_0 m A₂y r := by
    intro n; induction n with
    | zero =>
      have hr0 : rad 0 = r_1 := by dsimp [rad, r_1]; norm_num; ring
      rw [hr0]; exact ⟨hP_0.1, hP_0.2.1, hP_0.2.2, hA1_b0.1, hA1_b0.2.1, hA1_b0.2.2, hA2_b0.1, hA2_b0.2.1, hA2_b0.2.2⟩
    | succ n ih =>
      obtain ⟨hPm, hPxm, hPym, hA1m, hA1xm, hA1ym, hA2m, hA2xm, hA2ym⟩ := ih
      let m := n + 1
      have hm1 : 1 ≤ m := Nat.succ_pos n
      let r := rad n; let rn := rad (n + 1)
      let ra := (2 * r + rn) / 3
      let rb := (r + 2 * rn) / 3
      have hrb_lt : rb < ra := by dsimp [ra, rb]; linarith [hrad_anti n]
      have hra_lt : ra < r := by dsimp [ra]; linarith [hrad_anti n]
      have hrn_lt : rn < rb := by dsimp [rb]; linarith [hrad_anti n]
      have hr_sub : Metric.ball z₀ r ⊆ O0 := Metric.ball_subset_ball (hrad_lt_0 n).le
      have hDPx : LocalHs z₀ r_0 m (fun z => Px z - Complex.I * A₁ z * P z) r :=
        localHs_sub hPxm (localHs_smul Complex.I (localHs_alg_mul hm1 hA1m (localHs_mono (by omega) le_rfl hPm))
          |> fun h => by simpa [mul_assoc] using h)
      have hDPy : LocalHs z₀ r_0 m (fun z => Py z - Complex.I * A₂ z * P z) r :=
        localHs_sub hPym (localHs_smul Complex.I (localHs_alg_mul hm1 hA2m (localHs_mono (by omega) le_rfl hPm))
          |> fun h => by simpa [mul_assoc] using h)
      have hYx_m : LocalHs z₀ r_0 m (fun z => (Yx z : ℂ)) r := by
        have h1 : LocalHs z₀ r_0 m (fun z => starRingEnd ℂ (P z) * (Py z - Complex.I * A₂ z * P z)) r :=
          localHs_alg_mul hm1 (localHs_conj hPm) hDPy
        have h2 := localHs_mul_smooth hr_0_pos (hrad_lt_0 n) (hrad_pos n) hsm_k (localHs_im h1)
        refine localHs_congr_ae hr_0_pos (hrad_lt_0 n).le ?_ (localHs_smul (-1) h2)
        filter_upwards [ae_mono (Measure.restrict_mono (hr_sub.trans hO0_sub) le_rfl) hYx_def] with z hz
        rw [hz]; push_cast; ring
      have hYy_m : LocalHs z₀ r_0 m (fun z => (Yy z : ℂ)) r := by
        have h1 : LocalHs z₀ r_0 m (fun z => starRingEnd ℂ (P z) * (Px z - Complex.I * A₁ z * P z)) r :=
          localHs_alg_mul hm1 (localHs_conj hPm) hDPx
        have h2 := localHs_mul_smooth hr_0_pos (hrad_lt_0 n) (hrad_pos n) hsm_k (localHs_im h1)
        refine localHs_congr_ae hr_0_pos (hrad_lt_0 n).le ?_ h2
        filter_upwards [ae_mono (Measure.restrict_mono (hr_sub.trans hO0_sub) le_rfl) hYy_def] with z hz
        rw [hz]; push_cast; ring
      have hBm : LocalHs z₀ r_0 m (fun z => (Bf z : ℂ)) r :=
        localHs_congr_ae hr_0_pos (hrad_lt_0 n).le (ae_mono (Measure.restrict_mono hr_sub le_rfl) (ae_mono (Measure.restrict_mono hO0_sub_s le_rfl) hB_def_s))
          (localHs_sub hA2xm hA1ym)
      have hYm : LocalHs z₀ r_0 m (fun z => (Y z : ℂ)) r :=
        localHs_congr_ae hr_0_pos (hrad_lt_0 n).le
          (by filter_upwards [ae_mono (Measure.restrict_mono (hr_sub.trans hO0_sub_s) le_rfl) hY_def_s] with z hz
              rw [hz]; push_cast; ring)
          (localHs_sub (localHs_mul_smooth hr_0_pos (hrad_lt_0 n) (hrad_pos n) hsm_a hBm)
            (localHs_of_contDiff hr_0_pos (hrad_lt_0 n) (hrad_pos n) m hsm_H))
      have hY_succ : LocalHs z₀ r_0 (m + 1) (fun z => (Y z : ℂ)) ra :=
        localHs_succ_of_weakGrad hr_0_pos (by linarith [hrad_pos (n + 1), hrn_lt, hrb_lt]) hra_lt (hrad_lt_0 n)
          hwgY_0 (hmemLp_O0 (hmemLp_Os hY_l2)) (hmemLp_O0 (hmemLp_Os hYx_l2)) (hmemLp_O0 (hmemLp_Os hYy_l2))
          hYm hYx_m hYy_m
      have hB_succ : LocalHs z₀ r_0 (m + 1) (fun z => (Bf z : ℂ)) ra :=
        localHs_congr_ae hr_0_pos (hra_lt.trans (hrad_lt_0 n)).le
          (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
                ae_mono (Measure.restrict_mono ((Metric.ball_subset_ball hra_lt.le).trans (hr_sub.trans hO0_sub_s)) le_rfl) hY_def_s] with z hz hYz
              have haz := ha_ne_O z (hO0_sub (Metric.ball_subset_ball (hra_lt.trans (hrad_lt_0 n)).le hz))
              rw [hYz]; push_cast; field_simp [haz]; ring)
          (localHs_mul_smooth hr_0_pos (hra_lt.trans (hrad_lt_0 n)) (by linarith [hrad_pos (n + 1), hrn_lt, hrb_lt]) hsm_ia
            (localHs_add hY_succ (localHs_of_contDiff hr_0_pos (hra_lt.trans (hrad_lt_0 n)) (by linarith [hrad_pos (n + 1), hrn_lt, hrb_lt]) (m + 1) hsm_H)))
      obtain ⟨hBx_m, hBy_m⟩ := localHs_derivs_of_weakGrad hr_0_pos
        (by linarith [hrad_pos (n + 1), hrn_lt]) hrb_lt (hra_lt.trans (hrad_lt_0 n))
        hwgB_0 (hmemLp_O0 (hmemLp_Os hB_l2)) (hmemLp_O0 hBx_l2) (hmemLp_O0 hBy_l2) hB_succ
      have hA1_n := localHs_lap_gain hr_0_pos (hrad_pos (n + 1)) hrn_lt (hrb_lt.trans (hra_lt.trans (hrad_lt_0 n)))
        hwgA1_0 hlapA_0.1 (hmemLp_O0 (hmemLp_Os hA1_l2)) (hmemLp_O0 (hmemLp_Os hA1x_l2)) (hmemLp_O0 (hmemLp_Os hA1y_l2)) (hmemLp_O0 hBy_l2.neg)
        (localHs_mono (by omega) le_rfl (localHs_mono_r (hrb_lt.trans hra_lt).le hA1m))
        (localHs_mono_r (hrb_lt.trans hra_lt).le hA1xm)
        (localHs_mono_r (hrb_lt.trans hra_lt).le hA1ym)
        (localHs_neg_fun_l hBy_m)
      have hA2_n := localHs_lap_gain hr_0_pos (hrad_pos (n + 1)) hrn_lt (hrb_lt.trans (hra_lt.trans (hrad_lt_0 n)))
        hwgA2_0 hlapA_0.2 (hmemLp_O0 (hmemLp_Os hA2_l2)) (hmemLp_O0 (hmemLp_Os hA2x_l2)) (hmemLp_O0 (hmemLp_Os hA2y_l2)) (hmemLp_O0 hBx_l2)
        (localHs_mono (by omega) le_rfl (localHs_mono_r (hrb_lt.trans hra_lt).le hA2m))
        (localHs_mono_r (hrb_lt.trans hra_lt).le hA2xm)
        (localHs_mono_r (hrb_lt.trans hra_lt).le hA2ym)
        hBx_m
      have hFP_m : LocalHs z₀ r_0 m FP rb := by
        have hrb_p : 0 < rb := by linarith [hrad_pos (n + 1), hrn_lt]
        have hrb_0 : rb < r_0 := hrb_lt.trans (hra_lt.trans (hrad_lt_0 n))
        have hrb_le : rb ≤ r := (hrb_lt.trans hra_lt).le
        have hP_b := localHs_mono_r hrb_le hPm
        have hPx_b := localHs_mono_r hrb_le hPxm; have hPy_b := localHs_mono_r hrb_le hPym
        have hA1_b := localHs_mono_r hrb_le hA1m; have hA2_b := localHs_mono_r hrb_le hA2m
        have ht1 := localHs_smul (-1) (localHs_mul_smooth hr_0_pos hrb_0 hrb_p hsm_dkx hPx_b)
        have ht2 := localHs_mul_smooth hr_0_pos hrb_0 hrb_p hsm_dky hPy_b
        have ht3 := localHs_smul (2 * Complex.I) (localHs_add (localHs_alg_mul hm1 hA1_b hPx_b) (localHs_alg_mul hm1 hA2_b hPy_b))
        have ht4 := localHs_smul Complex.I (localHs_alg_mul hm1 hP_b
          (localHs_add (localHs_mul_smooth hr_0_pos hrb_0 hrb_p hsm_dkx (localHs_mono (by omega) le_rfl hA1_b))
                       (localHs_mul_smooth hr_0_pos hrb_0 hrb_p hsm_dky (localHs_mono (by omega) le_rfl hA2_b))))
        have hP2_b : LocalHs z₀ r_0 (m + 1) (fun z => ((‖P z‖ ^ 2 : ℝ) : ℂ)) rb := by
          have := localHs_mul (by omega : 2 ≤ m + 1) hP_b (localHs_conj hP_b)
          refine localHs_congr_ae hr_0_pos hrb_0.le (Filter.Eventually.of_forall fun z => ?_) this
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have ht5a := localHs_alg_mul hm1 hA1_b (localHs_alg_mul hm1 hA1_b (localHs_mono (by omega) le_rfl hP_b))
        have ht5b := localHs_alg_mul hm1 hA2_b (localHs_alg_mul hm1 hA2_b (localHs_mono (by omega) le_rfl hP_b))
        have ht5c := localHs_mul_smooth hr_0_pos hrb_0 hrb_p hsm_s2k
          (localHs_alg_mul hm1 (localHs_sub (localHs_of_contDiff hr_0_pos hrb_0 hrb_p (m + 1) hsm_q) hP2_b) (localHs_mono (by omega) le_rfl hP_b))
        exact localHs_congr_ae hr_0_pos hrb_0.le (Filter.Eventually.of_forall fun z => by dsimp [FP]; push_cast; ring)
          (localHs_add (localHs_add (localHs_add (localHs_sub ht1 ht2) ht3) ht4) (localHs_sub (localHs_add ht5a ht5b) ht5c))
      have hP_n := localHs_lap_gain hr_0_pos (hrad_pos (n + 1)) hrn_lt (hrb_lt.trans (hra_lt.trans (hrad_lt_0 n)))
        hwgP_0 hFP_weak (hmemLp_O0 (hmemLp_Os hP_l2)) (hmemLp_O0 (hmemLp_Os hPx_l2)) (hmemLp_O0 (hmemLp_Os hPy_l2)) hFP_l2
        (localHs_mono (by omega) le_rfl (localHs_mono_r (hrb_lt.trans hra_lt).le hPm))
        (localHs_mono_r (hrb_lt.trans hra_lt).le hPxm)
        (localHs_mono_r (hrb_lt.trans hra_lt).le hPym)
        hFP_m
      exact ⟨hP_n.1, hP_n.2.1, hP_n.2.2, hA1_n.1, hA1_n.2.1, hA1_n.2.2, hA2_n.1, hA2_n.2.1, hA2_n.2.2⟩
  -- Extract `C^∞` representatives on `B(z₀, r₀ / 2)` (using `r_hi = 5 * r₀ / 8`)
  have hr_half_pos : 0 < r₀ / 2 := half_pos hr₀
  have hr_half_lt : r₀ / 2 < 5 * r₀ / 8 := by linarith
  have hr_hi_lt : 5 * r₀ / 8 < r_0 := by dsimp [r_0]; linarith
  obtain ⟨P_sm, hP_sm_cd, hP_sm_ae⟩ := smooth_rep_of_localHs hr_0_pos hr_half_pos hr_half_lt hr_hi_lt
    fun m => localHs_mono (by omega) le_rfl (localHs_mono_r (hrad_hi m).le (hind m).1)
  obtain ⟨A1c_sm, hA1c_cd, hA1c_ae⟩ := smooth_rep_of_localHs hr_0_pos hr_half_pos hr_half_lt hr_hi_lt
    fun m => localHs_mono (by omega) le_rfl (localHs_mono_r (hrad_hi m).le (hind m).2.2.2.1)
  obtain ⟨A2c_sm, hA2c_cd, hA2c_ae⟩ := smooth_rep_of_localHs hr_0_pos hr_half_pos hr_half_lt hr_hi_lt
    fun m => localHs_mono (by omega) le_rfl (localHs_mono_r (hrad_hi m).le (hind m).2.2.2.2.2.2.1)
  let A1_sm : ℂ → ℝ := fun z => (A1c_sm z).re
  let A2_sm : ℂ → ℝ := fun z => (A2c_sm z).re
  let U_sm : Field := (P_sm, A1_sm, A2_sm)
  have hU_ok : okS U_sm := ⟨hP_sm_cd, contDiff_re hA1c_cd, contDiff_re hA2c_cd⟩
  let Oh := Metric.ball z₀ (r₀ / 2)
  have hOh_sub : Oh ⊆ O := Metric.ball_subset_ball (by linarith)
  have hOh_sub0 : Oh ⊆ O0 := Metric.ball_subset_ball (by dsimp [r_0]; linarith)
  have hA1_sm_ae : (fun z => (A1_sm z : ℂ)) =ᵐ[volume.restrict Oh] A₁ := by
    filter_upwards [hA1c_ae, ae_mono (Measure.restrict_mono hOh_sub le_rfl) hA_re] with z h1 h2
    dsimp [A1_sm]; rw [h1]; exact Complex.ext rfl h2.1.symm
  have hA2_sm_ae : (fun z => (A2_sm z : ℂ)) =ᵐ[volume.restrict Oh] A₂ := by
    filter_upwards [hA2c_ae, ae_mono (Measure.restrict_mono hOh_sub le_rfl) hA_re] with z h1 h2
    dsimp [A2_sm]; rw [h1]; exact Complex.ext rfl h2.2.1.symm
  have hmem_Oh : ∀ {g : ℂ → ℂ}, MemLp g 2 (volume.restrict O) → MemLp g 2 (volume.restrict Oh) :=
    fun hg => hg.mono_measure (Measure.restrict_mono hOh_sub le_rfl)
  obtain ⟨hPx_m, hPy_m⟩ := gl_boot_deriv_match (half_pos hr₀) (by linarith) hP_sm_cd hP_sm_ae (hmem_Oh hPx_l2) (hmem_Oh hPy_l2) hwgP
  obtain ⟨hA1x_m, hA1y_m⟩ := gl_boot_deriv_match (half_pos hr₀) (by linarith) (Complex.ofRealCLM.contDiff.comp hU_ok.2.1) hA1_sm_ae (hmem_Oh hA1x_l2) (hmem_Oh hA1y_l2) hwgA1
  obtain ⟨hA2x_m, hA2y_m⟩ := gl_boot_deriv_match (half_pos hr₀) (by linarith) (Complex.ofRealCLM.contDiff.comp hU_ok.2.2) hA2_sm_ae (hmem_Oh hA2x_l2) (hmem_Oh hA2y_l2) hwgA2
  have hB_sm_ae : B U_sm =ᵐ[volume.restrict Oh] Bf := by
    filter_upwards [hA2x_m, hA1y_m, ae_mono (Measure.restrict_mono hOh_sub le_rfl) hB_def] with z h2 h1 hB
    change deriv (fun t : ℝ => (A2_sm (z + (t : ℂ)) : ℂ)) 0 = A₂x z at h2
    change deriv (fun t : ℝ => (A1_sm (z + Complex.I * (t : ℂ)) : ℂ)) 0 = A₁y z at h1
    rw [deriv_ofReal_x hU_ok.2.2 z] at h2
    rw [deriv_ofReal_y hU_ok.2.1 z] at h1
    exact Complex.ofReal_injective (by dsimp [B, U_sm]; push_cast; rw [h2, h1, hB])
  have hY_sm_ae : Yfield a H U_sm =ᵐ[volume.restrict Oh] Y := by
    filter_upwards [hB_sm_ae, ae_mono (Measure.restrict_mono hOh_sub le_rfl) hY_def] with z hB hY
    dsimp [Yfield]; rw [hB, hY]
  have hY_sm_cd : ContDiff ℝ smTop (Yfield a H U_sm) := contDiff_Yfield hc hU_ok
  have hdxY_sm_ae : dx (Yfield a H U_sm) =ᵐ[volume.restrict Oh] fun z => -k z * (starRingEnd ℂ (U_sm.1 z) * covY U_sm z).im := by
    have h1 : dx (Yfield a H U_sm) =ᵐ[volume.restrict Oh] Yx := by
      have hae_c : (fun z => (dx (Yfield a H U_sm) z : ℂ)) =ᵐ[volume.restrict Oh] fun z => (Yx z : ℂ) := by
        refine (ae_eq_of_integral_mul_eq_zero_ball (half_pos hr₀) ?_ ?_).mono fun _ h => sub_eq_zero.mp h
        · have : IsFiniteMeasure (volume.restrict Oh) := ⟨by
            rw [Measure.restrict_apply_univ]; change volume (Metric.ball z₀ (r₀ / 2)) < ⊤; exact measure_ball_lt_top⟩
          obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ (r₀ / 2)).exists_bound_of_continuousOn (contDiff_dx hY_sm_cd).continuous.continuousOn
          exact (MemLp.of_bound (Complex.continuous_ofReal.comp (contDiff_dx hY_sm_cd).continuous).aestronglyMeasurable M
            ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
              change ‖(dx (Yfield a H U_sm) z : ℂ)‖ ≤ M; rw [Complex.norm_real]; exact hM z (Metric.ball_subset_closedBall hz))).sub (hmem_Oh hYx_l2)
        · intro φ hφ hcs hts
          have hibp := integral_mul_dx_univ hY_sm_cd hφ hcs
          have h0_φ : ∀ z, z ∉ Oh → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)
          have h0_dxφ : ∀ z, z ∉ Oh → dx φ z = 0 := fun z hz =>
            dx_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Oh) (f := fun z => Yfield a H U_sm z * dx φ z) fun z hz => by rw [h0_dxφ z hz, mul_zero],
              ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Oh) (f := fun z => dx (Yfield a H U_sm) z * φ z) fun z hz => by rw [h0_φ z hz, mul_zero]] at hibp
          have h2 := hwgY.1 φ hφ hcs (hts.trans hOh_sub)
          rw [setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hOh_sub
                (fun z _ hn => by rw [h0_dxφ z hn, Complex.ofReal_zero, mul_zero]),
              setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hOh_sub
                (fun z _ hn => by rw [h0_φ z hn, Complex.ofReal_zero, mul_zero])] at h2
          have hcongr : ∫ z in Oh, (Yfield a H U_sm z : ℂ) * (dx φ z : ℂ) = ∫ z in Oh, (Y z : ℂ) * (dx φ z : ℂ) :=
            integral_congr_ae (hY_sm_ae.mono fun z hz => by dsimp only; rw [hz])
          have hibp_c : ∫ z in Oh, (Yfield a H U_sm z : ℂ) * (dx φ z : ℂ) =
              -∫ z in Oh, (dx (Yfield a H U_sm) z : ℂ) * (φ z : ℂ) := by
            have hL_c : (∫ z in Oh, (Yfield a H U_sm z : ℂ) * (dx φ z : ℂ)) = ((∫ z in Oh, Yfield a H U_sm z * dx φ z : ℝ) : ℂ) := by
              rw [show (fun z => (Yfield a H U_sm z : ℂ) * (dx φ z : ℂ)) = fun z => ((Yfield a H U_sm z * dx φ z : ℝ) : ℂ) from funext fun _ => by push_cast; rfl]
              exact integral_ofReal
            have hR_c : (∫ z in Oh, (dx (Yfield a H U_sm) z : ℂ) * (φ z : ℂ)) = ((∫ z in Oh, dx (Yfield a H U_sm) z * φ z : ℝ) : ℂ) := by
              rw [show (fun z => (dx (Yfield a H U_sm) z : ℂ) * (φ z : ℂ)) = fun z => ((dx (Yfield a H U_sm) z * φ z : ℝ) : ℂ) from funext fun _ => by push_cast; rfl]
              exact integral_ofReal
            rw [hL_c, hR_c, ← Complex.ofReal_neg, hibp]
          have : ∫ z in Oh, ((dx (Yfield a H U_sm) z : ℂ) - (Yx z : ℂ)) * (φ z : ℂ) =
              (∫ z in Oh, (dx (Yfield a H U_sm) z : ℂ) * (φ z : ℂ)) - ∫ z in Oh, (Yx z : ℂ) * (φ z : ℂ) := by
            rw [← integral_sub
              (integrableOn_mul_ofReal_cont (by
                have : IsFiniteMeasure (volume.restrict Oh) := ⟨by
                  rw [Measure.restrict_apply_univ]; change volume (Metric.ball z₀ (r₀ / 2)) < ⊤; exact measure_ball_lt_top⟩
                obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ (r₀ / 2)).exists_bound_of_continuousOn (contDiff_dx hY_sm_cd).continuous.continuousOn
                exact MemLp.of_bound (Complex.continuous_ofReal.comp (contDiff_dx hY_sm_cd).continuous).aestronglyMeasurable M
                  ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
                    rw [Complex.norm_real]; exact hM z (Metric.ball_subset_closedBall hz))) hφ.continuous)
              (integrableOn_mul_ofReal_cont (hmem_Oh hYx_l2) hφ.continuous)]
            exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by ring
          rw [this]; linear_combination hibp_c - hcongr - h2
      exact hae_c.mono fun z hz => Complex.ofReal_injective hz
    filter_upwards [h1, hP_sm_ae, hA2_sm_ae, hPy_m, ae_mono (Measure.restrict_mono hOh_sub le_rfl) hYx_def] with z h1 hP hA2 hPy hYx
    rw [h1, hYx]; dsimp [covY, U_sm]; rw [hP, hA2, hPy]
  have hdyY_sm_ae : dy (Yfield a H U_sm) =ᵐ[volume.restrict Oh] fun z => k z * (starRingEnd ℂ (U_sm.1 z) * covX U_sm z).im := by
    have h1 : dy (Yfield a H U_sm) =ᵐ[volume.restrict Oh] Yy := by
      have hae_c : (fun z => (dy (Yfield a H U_sm) z : ℂ)) =ᵐ[volume.restrict Oh] fun z => (Yy z : ℂ) := by
        refine (ae_eq_of_integral_mul_eq_zero_ball (half_pos hr₀) ?_ ?_).mono fun _ h => sub_eq_zero.mp h
        · have : IsFiniteMeasure (volume.restrict Oh) := ⟨by
            rw [Measure.restrict_apply_univ]; change volume (Metric.ball z₀ (r₀ / 2)) < ⊤; exact measure_ball_lt_top⟩
          obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ (r₀ / 2)).exists_bound_of_continuousOn (contDiff_dy hY_sm_cd).continuous.continuousOn
          exact (MemLp.of_bound (Complex.continuous_ofReal.comp (contDiff_dy hY_sm_cd).continuous).aestronglyMeasurable M
            ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
              change ‖(dy (Yfield a H U_sm) z : ℂ)‖ ≤ M; rw [Complex.norm_real]; exact hM z (Metric.ball_subset_closedBall hz))).sub (hmem_Oh hYy_l2)
        · intro φ hφ hcs hts
          have hibp := integral_mul_dy_univ hY_sm_cd hφ hcs
          have h0_φ : ∀ z, z ∉ Oh → φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)
          have h0_dyφ : ∀ z, z ∉ Oh → dy φ z = 0 := fun z hz =>
            dy_zero_of_ev_zero (Filter.eventually_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm => hz (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Oh) (f := fun z => Yfield a H U_sm z * dy φ z) fun z hz => by rw [h0_dyφ z hz, mul_zero],
              ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Oh) (f := fun z => dy (Yfield a H U_sm) z * φ z) fun z hz => by rw [h0_φ z hz, mul_zero]] at hibp
          have h2 := hwgY.2 φ hφ hcs (hts.trans hOh_sub)
          rw [setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hOh_sub
                (fun z _ hn => by rw [h0_dyφ z hn, Complex.ofReal_zero, mul_zero]),
              setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hOh_sub
                (fun z _ hn => by rw [h0_φ z hn, Complex.ofReal_zero, mul_zero])] at h2
          have hcongr : ∫ z in Oh, (Yfield a H U_sm z : ℂ) * (dy φ z : ℂ) = ∫ z in Oh, (Y z : ℂ) * (dy φ z : ℂ) :=
            integral_congr_ae (hY_sm_ae.mono fun z hz => by dsimp only; rw [hz])
          have hibp_c : ∫ z in Oh, (Yfield a H U_sm z : ℂ) * (dy φ z : ℂ) =
              -∫ z in Oh, (dy (Yfield a H U_sm) z : ℂ) * (φ z : ℂ) := by
            have hL_c : (∫ z in Oh, (Yfield a H U_sm z : ℂ) * (dy φ z : ℂ)) = ((∫ z in Oh, Yfield a H U_sm z * dy φ z : ℝ) : ℂ) := by
              rw [show (fun z => (Yfield a H U_sm z : ℂ) * (dy φ z : ℂ)) = fun z => ((Yfield a H U_sm z * dy φ z : ℝ) : ℂ) from funext fun _ => by push_cast; rfl]
              exact integral_ofReal
            have hR_c : (∫ z in Oh, (dy (Yfield a H U_sm) z : ℂ) * (φ z : ℂ)) = ((∫ z in Oh, dy (Yfield a H U_sm) z * φ z : ℝ) : ℂ) := by
              rw [show (fun z => (dy (Yfield a H U_sm) z : ℂ) * (φ z : ℂ)) = fun z => ((dy (Yfield a H U_sm) z * φ z : ℝ) : ℂ) from funext fun _ => by push_cast; rfl]
              exact integral_ofReal
            rw [hL_c, hR_c, ← Complex.ofReal_neg, hibp]
          have : ∫ z in Oh, ((dy (Yfield a H U_sm) z : ℂ) - (Yy z : ℂ)) * (φ z : ℂ) =
              (∫ z in Oh, (dy (Yfield a H U_sm) z : ℂ) * (φ z : ℂ)) - ∫ z in Oh, (Yy z : ℂ) * (φ z : ℂ) := by
            rw [← integral_sub
              (integrableOn_mul_ofReal_cont (by
                have : IsFiniteMeasure (volume.restrict Oh) := ⟨by
                  rw [Measure.restrict_apply_univ]; change volume (Metric.ball z₀ (r₀ / 2)) < ⊤; exact measure_ball_lt_top⟩
                obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ (r₀ / 2)).exists_bound_of_continuousOn (contDiff_dy hY_sm_cd).continuous.continuousOn
                exact MemLp.of_bound (Complex.continuous_ofReal.comp (contDiff_dy hY_sm_cd).continuous).aestronglyMeasurable M
                  ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => by
                    rw [Complex.norm_real]; exact hM z (Metric.ball_subset_closedBall hz))) hφ.continuous)
              (integrableOn_mul_ofReal_cont (hmem_Oh hYy_l2) hφ.continuous)]
            exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ => by ring
          rw [this]; linear_combination hibp_c - hcongr - h2
      exact hae_c.mono fun z hz => Complex.ofReal_injective hz
    filter_upwards [h1, hP_sm_ae, hA1_sm_ae, hPx_m, ae_mono (Measure.restrict_mono hOh_sub le_rfl) hYy_def] with z h1 hP hA1 hPx hYy
    rw [h1, hYy]; dsimp [covX, U_sm]; rw [hP, hA1, hPx]
  have hpt_of_ae : ∀ {f g : ℂ → ℝ}, Continuous f → Continuous g → f =ᵐ[volume.restrict Oh] g → ∀ z ∈ Oh, f z = g z :=
    fun {f g} hf hg hae => by
      have hopen : IsOpen (Oh ∩ {z | f z ≠ g z}) := Metric.isOpen_ball.inter (isOpen_ne_fun hf hg)
      have h0 : volume (Oh ∩ {z | f z ≠ g z}) = 0 := by
        have := ae_iff.mp hae; rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at this
        rwa [Set.inter_comm] at this
      intro z hz; by_contra hne
      exact (hopen.measure_pos volume ⟨z, hz, hne⟩).ne' h0
  refine ⟨U_sm, hU_ok, hP_sm_ae, hA1_sm_ae, hA2_sm_ae, hB_sm_ae, ?_, ?_, ?_⟩
  · intro Q hQ hcs hts
    rw [← helP Q hQ hcs (hts.trans hOh_sub),
        setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hOh_sub
          (fun z _ hn => by
            have h0 : Q z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hn (hts hm)
            have hdx0 : deriv (fun t : ℝ => Q (z + (t : ℂ))) 0 = 0 := by
              have hev : (fun t : ℝ => Q (z + (t : ℂ))) =ᶠ[nhds 0] fun _ => 0 := by
                change ∀ᶠ t : ℝ in nhds 0, Q (z + (t : ℂ)) = 0
                exact (show ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 by fun_prop).tendsto.eventually
                  (by rw [Complex.ofReal_zero, add_zero]; exact Filter.eventually_of_mem ((isClosed_tsupport Q).isOpen_compl.mem_nhds fun hm => hn (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
              rw [hev.deriv_eq, deriv_const]
            have hdy0 : deriv (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) 0 = 0 := by
              have hev : (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) =ᶠ[nhds 0] fun _ => 0 := by
                change ∀ᶠ t : ℝ in nhds 0, Q (z + Complex.I * (t : ℂ)) = 0
                exact (show ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 by fun_prop).tendsto.eventually
                  (by rw [Complex.ofReal_zero, mul_zero, add_zero]; exact Filter.eventually_of_mem ((isClosed_tsupport Q).isOpen_compl.mem_nhds fun hm => hn (hts hm)) fun _ hw => image_eq_zero_of_notMem_tsupport hw)
              rw [hev.deriv_eq, deriv_const]
            rw [h0, hdx0, hdy0]; simp)]
    refine integral_congr_ae ?_
    filter_upwards [hP_sm_ae, hA1_sm_ae, hA2_sm_ae, hPx_m, hPy_m] with z hP hA1 hA2 hPx hPy
    dsimp [covX, covY, U_sm]; rw [hP, hA1, hA2, hPx, hPy]
  · exact hpt_of_ae (contDiff_dx hY_sm_cd).continuous
      ((hc.1.continuous.neg).mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp hU_ok.1.continuous).mul (contDiff_covY hU_ok).continuous)))
      hdxY_sm_ae
  · exact hpt_of_ae (contDiff_dy hY_sm_cd).continuous
      (hc.1.continuous.mul (Complex.continuous_im.comp ((Complex.continuous_conj.comp hU_ok.1.continuous).mul (contDiff_covX hU_ok).continuous)))
      hdyY_sm_ae

end Compact
end GeoFreeBdy
