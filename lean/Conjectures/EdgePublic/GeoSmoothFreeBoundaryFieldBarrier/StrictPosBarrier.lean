import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CarlemanUCP
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

open EL IntProj

/-! ### Part A1: Second-derivative test at an interior local minimum on `ℂ` -/

lemma laplacian_nonneg_of_isLocalMin {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) {z : ℂ}
    (hmin : IsLocalMin f z) :
    dx f z = 0 ∧ dy f z = 0 ∧ 0 ≤ dx (dx f) z + dy (dy f) z := by
  have hd : DifferentiableAt ℝ f z := hf.differentiable smTop_ne_zero z
  have hf0 : fderiv ℝ f z = 0 := hmin.fderiv_eq_zero
  have hdx0 : dx f z = 0 := by rw [dx_eq_fderiv hd, hf0]; simp
  have hdy0 : dy f z = 0 := by rw [dy_eq_fderiv hd, hf0]; simp
  have hmin1d : ∀ (e : ℂ), ∀ (g : ℂ → ℝ), ContDiff ℝ smTop g →
      (∀ w, g w = deriv (fun s : ℝ => f (w + (s : ℂ) * e)) 0) →
      0 ≤ deriv (fun s : ℝ => g (z + (s : ℂ) * e)) 0 := by
    intro e g hg hgeq
    let φ : ℝ → ℝ := fun s => f (z + (s : ℂ) * e)
    have hφ_cd : ContDiff ℝ smTop φ := hf.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
    have hφ_d : ∀ s : ℝ, deriv φ s = g (z + (s : ℂ) * e) := fun s => by
      rw [hgeq]
      have hfun : (fun t : ℝ => φ (s + t)) = fun t : ℝ => f (z + (s : ℂ) * e + (t : ℂ) * e) :=
        funext fun t => by dsimp [φ]; push_cast; ring_nf
      rw [← hfun]
      have h1 := (deriv_comp_const_add (f := φ) s 0).symm
      simpa [add_zero] using h1
    have hφ_min : IsLocalMin φ 0 := by
      have hc : ContinuousAt (fun s : ℝ => z + (s : ℂ) * e) 0 := by fun_prop
      have h0 : z + ((0 : ℝ) : ℂ) * e = z := by simp
      exact (hc.eventually (h0 ▸ hmin)).mono fun s hs => by simpa [φ, h0] using hs
    by_contra hlt; push Not at hlt
    have hgd : HasDerivAt (deriv φ) (deriv (fun s : ℝ => g (z + (s : ℂ) * e)) 0) 0 := by
      have h1 : (deriv φ) = fun s : ℝ => g (z + (s : ℂ) * e) := funext hφ_d
      rw [h1]
      exact ((hg.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))).differentiable smTop_ne_zero 0).hasDerivAt
    have hd0 : deriv φ 0 = 0 := hφ_min.deriv_eq_zero
    have hneg_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), deriv φ s < 0 := by
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hgd).mono_left (nhdsWithin_mono 0 fun _ ht => ne_of_gt (Set.mem_Ioi.mp ht))
      have hlt_ev := hslope.eventually (gt_mem_nhds hlt)
      filter_upwards [hlt_ev, self_mem_nhdsWithin] with s hs hspos
      rw [zero_add, hd0, sub_zero, smul_eq_mul] at hs
      have := mul_lt_mul_of_pos_left hs hspos
      rwa [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul, mul_zero] at this
    change {s : ℝ | deriv φ s < 0} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) at hneg_ev
    rw [Metric.mem_nhdsWithin_iff] at hneg_ev
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := hneg_ev
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hφ_min
    let r : ℝ := min δ₁ δ₂ / 2
    have hr : 0 < r := half_pos (lt_min hδ₁ hδ₂)
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope φ hr
      (hφ_cd.continuous.continuousOn) (fun s _ => (hφ_cd.differentiable smTop_ne_zero s).differentiableWithinAt)
    have hcn : deriv φ c < 0 := hsub₁ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith only [hc.2, min_le_left δ₁ δ₂, hr, show r = min δ₁ δ₂ / 2 from rfl], hc.1⟩
    have hge : φ 0 ≤ φ r := hsub₂ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]; linarith only [min_le_right δ₁ δ₂, hr, show r = min δ₁ δ₂ / 2 from rfl])
    have : 0 ≤ (φ r - φ 0) / (r - 0) := div_nonneg (by linarith only [hge]) (by linarith only [hr])
    linarith only [hcn, hmv, this]
  have hx := hmin1d 1 (dx f) (contDiff_dx hf) fun w => by simp [dx]
  have hy := hmin1d Complex.I (dy f) (contDiff_dy hf) fun w => by
    simp only [dy, mul_comm]
  have hx' : 0 ≤ dx (dx f) z := by simpa [dx] using hx
  have hy' : 0 ≤ dy (dy f) z := by
    simpa [dy, mul_comm] using hy
  exact ⟨hdx0, hdy0, add_nonneg hx' hy'⟩

/-! ### Part A2: Hopf strong minimum principle for `div(w ∇b) = b / a` where `P_* ≠ 0` -/

lemma laplacian_nonneg_of_isLocalMin_at {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ smTop f z)
    (hmin : IsLocalMin f z) :
    dx f z = 0 ∧ dy f z = 0 ∧ 0 ≤ dx (dx f) z + dy (dy f) z := by
  have hf2 : ContDiffAt ℝ 2 f z := hf.of_le two_le_smTop
  have h1 : ∀ᶠ y in nhds z, ContDiffAt ℝ 2 f y := hf2.eventually (by decide)
  have hd : DifferentiableAt ℝ f z := hf2.differentiableAt (by norm_num)
  have hf0 : fderiv ℝ f z = 0 := hmin.fderiv_eq_zero
  have hdx0 : dx f z = 0 := by rw [dx_eq_fderiv hd, hf0]; simp
  have hdy0 : dy f z = 0 := by rw [dy_eq_fderiv hd, hf0]; simp
  have hmin1d : ∀ (e : ℂ) (g : ℂ → ℝ), ContDiffAt ℝ 1 g z →
      (∀ᶠ w in nhds z, g w = deriv (fun s : ℝ => f (w + (s : ℂ) * e)) 0) →
      0 ≤ deriv (fun s : ℝ => g (z + (s : ℂ) * e)) 0 := by
    intro e g hg hgeq
    let φ : ℝ → ℝ := fun s => f (z + (s : ℂ) * e)
    have hc_line : ContinuousAt (fun s : ℝ => z + (s : ℂ) * e) 0 := by fun_prop
    have h0 : z + ((0 : ℝ) : ℂ) * e = z := by simp
    have hφ_ev_cd : ∀ᶠ s in nhds (0 : ℝ), ContDiffAt ℝ 2 φ s :=
      (hc_line.eventually (h0 ▸ h1)).mono fun s hs =>
        hs.comp s (contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const))
    have hφ_ev_d : ∀ᶠ s in nhds (0 : ℝ), deriv φ s = g (z + (s : ℂ) * e) :=
      (hc_line.eventually (h0 ▸ hgeq)).mono fun s hs => by
        rw [hs]
        have hfun : (fun t : ℝ => φ (s + t)) = fun t : ℝ => f (z + (s : ℂ) * e + (t : ℂ) * e) :=
          funext fun t => by dsimp [φ]; push_cast; ring_nf
        rw [← hfun]
        simpa [add_zero] using (deriv_comp_const_add (f := φ) s 0).symm
    have hφ_min : IsLocalMin φ 0 := (hc_line.eventually (h0 ▸ hmin)).mono fun s hs => by simpa [φ, h0] using hs
    by_contra hlt; push Not at hlt
    have hgd_rhs : HasDerivAt (fun s : ℝ => g (z + (s : ℂ) * e)) (deriv (fun s : ℝ => g (z + (s : ℂ) * e)) 0) 0 :=
      (((by simpa using hg : ContDiffAt ℝ 1 g (z + (0 : ℝ) * e)).comp 0
        (contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const))).differentiableAt one_ne_zero).hasDerivAt
    have hgd : HasDerivAt (deriv φ) (deriv (fun s : ℝ => g (z + (s : ℂ) * e)) 0) 0 :=
      hgd_rhs.congr_of_eventuallyEq hφ_ev_d
    have hd0 : deriv φ 0 = 0 := hφ_min.deriv_eq_zero
    have hneg_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), deriv φ s < 0 := by
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hgd).mono_left (nhdsWithin_mono 0 fun _ ht => ne_of_gt (Set.mem_Ioi.mp ht))
      filter_upwards [hslope.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with s hs hspos
      rw [zero_add, hd0, sub_zero, smul_eq_mul] at hs
      have := mul_lt_mul_of_pos_left hs hspos
      rwa [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul, mul_zero] at this
    change {s : ℝ | deriv φ s < 0} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) at hneg_ev
    rw [Metric.mem_nhdsWithin_iff] at hneg_ev
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := hneg_ev
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hφ_min
    obtain ⟨δ₃, hδ₃, hsub₃⟩ := Metric.mem_nhds_iff.mp hφ_ev_cd
    let r : ℝ := min δ₁ (min δ₂ δ₃) / 2
    have hr : 0 < r := half_pos (lt_min hδ₁ (lt_min hδ₂ hδ₃))
    have hdiff_r : ∀ s ∈ Set.Icc (0 : ℝ) r, DifferentiableAt ℝ φ s := fun s hs =>
      (show ContDiffAt ℝ 2 φ s from hsub₃ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith only [hs.2, (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃), hr, show r = min δ₁ (min δ₂ δ₃) / 2 from rfl])).differentiableAt (by norm_num)
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope φ hr
      (fun s hs => (hdiff_r s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hdiff_r s ⟨hs.1.le, hs.2.le⟩).differentiableWithinAt)
    have hcn : deriv φ c < 0 := hsub₁ ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith only [hc.2, min_le_left δ₁ (min δ₂ δ₃), hr, show r = min δ₁ (min δ₂ δ₃) / 2 from rfl], hc.1⟩
    have hge : φ 0 ≤ φ r := hsub₂ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]; linarith only [(min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃), hr, show r = min δ₁ (min δ₂ δ₃) / 2 from rfl])
    have : 0 ≤ (φ r - φ 0) / (r - 0) := div_nonneg (by linarith only [hge]) (by linarith only [hr])
    linarith only [hcn, hmv, this]
  have hdx_cd : ContDiffAt ℝ 1 (dx f) z := by
    have hev : dx f =ᶠ[nhds z] fun w => (fderiv ℝ f w) 1 :=
      (h1.mono fun w hw => hw.differentiableAt (by norm_num)).mono fun w hw => dx_eq_fderiv hw
    exact ((hf2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq hev
  have hdy_cd : ContDiffAt ℝ 1 (dy f) z := by
    have hev : dy f =ᶠ[nhds z] fun w => (fderiv ℝ f w) Complex.I :=
      (h1.mono fun w hw => hw.differentiableAt (by norm_num)).mono fun w hw => dy_eq_fderiv hw
    exact ((hf2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).congr_of_eventuallyEq hev
  have hx := hmin1d 1 (dx f) hdx_cd (Filter.Eventually.of_forall fun w => by simp [dx])
  have hy := hmin1d Complex.I (dy f) hdy_cd (Filter.Eventually.of_forall fun w => by
    simp only [dy, mul_comm])
  exact ⟨hdx0, hdy0, add_nonneg (by simpa [dx] using hx) (by simpa [dy, mul_comm] using hy)⟩

lemma weak_min_principle_on {U : Set ℂ} (hUo : IsOpen U) (hUcpct : IsCompact (closure U))
    {c₁ c₂ c₀ v : ℂ → ℝ} (hv_cd : ContDiffOn ℝ smTop v U) (hv_c : ContinuousOn v (closure U))
    (hc₀_pos : ∀ z ∈ U, 0 < c₀ z)
    (hL_neg : ∀ z ∈ U, dx (dx v) z + dy (dy v) z + c₁ z * dx v z + c₂ z * dy v z - c₀ z * v z < 0)
    (hfr_nn : ∀ z ∈ frontier U, 0 ≤ v z) :
    ∀ z ∈ closure U, 0 ≤ v z := by
  by_cases hne : (closure U).Nonempty
  · obtain ⟨zm, hzm, hmin⟩ := hUcpct.exists_isMinOn hne hv_c
    suffices 0 ≤ v zm from fun z hz => this.trans (hmin hz)
    by_contra hlt; push Not at hlt
    have hnot_fr : zm ∉ frontier U := fun hf => by linarith only [hfr_nn zm hf, hlt]
    have hzmU : zm ∈ U := by
      by_contra hnot; exact hnot_fr ⟨hzm, fun hi => hnot (interior_subset hi)⟩
    have hloc : IsLocalMin v zm := Filter.eventually_of_mem (hUo.mem_nhds hzmU) fun z hz => hmin (subset_closure hz)
    obtain ⟨hx0, hy0, hlap⟩ := laplacian_nonneg_of_isLocalMin_at (hv_cd.contDiffAt (hUo.mem_nhds hzmU)) hloc
    have hneg := hL_neg zm hzmU
    rw [hx0, hy0, mul_zero, mul_zero, add_zero, add_zero] at hneg
    linarith only [hlap, hneg, mul_pos (hc₀_pos zm hzmU) (neg_pos.mpr hlt)]
  · intro z hz; exact False.elim (hne ⟨z, hz⟩)

lemma weak_min_principle {U : Set ℂ} (hUo : IsOpen U) (hUcpct : IsCompact (closure U))
    {c₁ c₂ c₀ v : ℂ → ℝ} (hv : ContDiff ℝ smTop v)
    (hc₀_pos : ∀ z ∈ U, 0 < c₀ z)
    (hL_neg : ∀ z ∈ U, dx (dx v) z + dy (dy v) z + c₁ z * dx v z + c₂ z * dy v z - c₀ z * v z < 0)
    (hfr_nn : ∀ z ∈ frontier U, 0 ≤ v z) :
    ∀ z ∈ closure U, 0 ≤ v z :=
  weak_min_principle_on hUo hUcpct hv.contDiffOn hv.continuous.continuousOn hc₀_pos hL_neg hfr_nn

private lemma hopf_barrier_derivs (α R : ℝ) (z₁ : ℂ) :
    let ψ : ℂ → ℝ := fun z => Real.exp (-α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im) ^ 2)) - Real.exp (-α * R ^ 2)
    ContDiff ℝ smTop ψ ∧
    (∀ z : ℂ, dx ψ z = -2 * α * (z.re - z₁.re) * Real.exp (-α * ‖z - z₁‖ ^ 2)) ∧
    (∀ z : ℂ, dy ψ z = -2 * α * (z.im - z₁.im) * Real.exp (-α * ‖z - z₁‖ ^ 2)) ∧
    (∀ z : ℂ, dx (dx ψ) z = (4 * α ^ 2 * (z.re - z₁.re) ^ 2 - 2 * α) * Real.exp (-α * ‖z - z₁‖ ^ 2)) ∧
    (∀ z : ℂ, dy (dy ψ) z = (4 * α ^ 2 * (z.im - z₁.im) ^ 2 - 2 * α) * Real.exp (-α * ‖z - z₁‖ ^ 2)) := by
  intro ψ
  have hcd : ContDiff ℝ smTop ψ :=
    (Real.contDiff_exp.comp (contDiff_const.mul (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)))).sub contDiff_const
  have hdx : ∀ z : ℂ, dx ψ z = -2 * α * (z.re - z₁.re) * Real.exp (-α * ‖z - z₁‖ ^ 2) := fun z => by
    have hns : (z.re - z₁.re) ^ 2 + (z.im - z₁.im) ^ 2 = ‖z - z₁‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hg : HasDerivAt (fun t : ℝ => -α * ((z.re - z₁.re + t) ^ 2 + (z.im - z₁.im) ^ 2))
        (-2 * α * (z.re - z₁.re)) 0 := by
      have hd := ((((hasDerivAt_id (0 : ℝ)).const_add (z.re - z₁.re)).pow 2).add_const ((z.im - z₁.im) ^ 2)).const_mul (-α)
      exact hd.congr_deriv (by simp only [id_eq]; ring)
    have he : HasDerivAt (fun t : ℝ => Real.exp (-α * ((z.re - z₁.re + t) ^ 2 + (z.im - z₁.im) ^ 2)))
        (Real.exp (-α * ((z.re - z₁.re + 0) ^ 2 + (z.im - z₁.im) ^ 2)) * (-2 * α * (z.re - z₁.re))) 0 :=
      (Real.hasDerivAt_exp _).comp 0 hg
    have hfun : (fun t : ℝ => ψ (z + (t : ℂ))) =
        fun t : ℝ => Real.exp (-α * ((z.re - z₁.re + t) ^ 2 + (z.im - z₁.im) ^ 2)) - Real.exp (-α * R ^ 2) :=
      funext fun t => by dsimp [ψ]; congr 3; simp; ring
    change deriv (fun t : ℝ => ψ (z + (t : ℂ))) 0 = _
    rw [hfun, (he.sub_const _).deriv]; simp only [add_zero, hns]; ring
  have hdy : ∀ z : ℂ, dy ψ z = -2 * α * (z.im - z₁.im) * Real.exp (-α * ‖z - z₁‖ ^ 2) := fun z => by
    have hns : (z.re - z₁.re) ^ 2 + (z.im - z₁.im) ^ 2 = ‖z - z₁‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hg : HasDerivAt (fun t : ℝ => -α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im + t) ^ 2))
        (-2 * α * (z.im - z₁.im)) 0 := by
      have hd := ((((hasDerivAt_id (0 : ℝ)).const_add (z.im - z₁.im)).pow 2).const_add ((z.re - z₁.re) ^ 2)).const_mul (-α)
      exact hd.congr_deriv (by simp only [id_eq]; ring)
    have he : HasDerivAt (fun t : ℝ => Real.exp (-α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im + t) ^ 2)))
        (Real.exp (-α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im + 0) ^ 2)) * (-2 * α * (z.im - z₁.im))) 0 :=
      (Real.hasDerivAt_exp _).comp 0 hg
    have hfun : (fun t : ℝ => ψ (z + Complex.I * (t : ℂ))) =
        fun t : ℝ => Real.exp (-α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im + t) ^ 2)) - Real.exp (-α * R ^ 2) :=
      funext fun t => by dsimp [ψ]; congr 3; simp; ring
    change deriv (fun t : ℝ => ψ (z + Complex.I * (t : ℂ))) 0 = _
    rw [hfun, (he.sub_const _).deriv]; simp only [add_zero, hns]; ring
  refine ⟨hcd, hdx, hdy, ?_, ?_⟩
  · intro z
    have hns : (z.re - z₁.re) ^ 2 + (z.im - z₁.im) ^ 2 = ‖z - z₁‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have heq : (fun t : ℝ => dx ψ (z + (t : ℂ))) =
        fun t : ℝ => -2 * α * (z.re - z₁.re + t) * Real.exp (-α * ((z.re - z₁.re + t) ^ 2 + (z.im - z₁.im) ^ 2)) :=
      funext fun t => by
        rw [hdx]; congr 1
        · congr 1; simp; ring
        · congr 2; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
    have h1 : HasDerivAt (fun t : ℝ => -2 * α * (z.re - z₁.re + t)) (-2 * α) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (z.re - z₁.re)).const_mul (-2 * α)).congr_deriv (by ring)
    have hg : HasDerivAt (fun t : ℝ => -α * ((z.re - z₁.re + t) ^ 2 + (z.im - z₁.im) ^ 2))
        (-2 * α * (z.re - z₁.re)) 0 := by
      have hd := ((((hasDerivAt_id (0 : ℝ)).const_add (z.re - z₁.re)).pow 2).add_const ((z.im - z₁.im) ^ 2)).const_mul (-α)
      exact hd.congr_deriv (by simp only [id_eq]; ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-α * ((z.re - z₁.re + t) ^ 2 + (z.im - z₁.im) ^ 2)))
        (Real.exp (-α * ((z.re - z₁.re + 0) ^ 2 + (z.im - z₁.im) ^ 2)) * (-2 * α * (z.re - z₁.re))) 0 :=
      (Real.hasDerivAt_exp _).comp 0 hg
    have hm : HasDerivAt (fun t : ℝ => -2 * α * (z.re - z₁.re + t) *
        Real.exp (-α * ((z.re - z₁.re + t) ^ 2 + (z.im - z₁.im) ^ 2))) _ 0 := h1.mul h2
    change deriv (fun t : ℝ => dx ψ (z + (t : ℂ))) 0 = _
    rw [heq, hm.deriv]; simp only [add_zero, hns]; ring
  · intro z
    have hns : (z.re - z₁.re) ^ 2 + (z.im - z₁.im) ^ 2 = ‖z - z₁‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have heq : (fun t : ℝ => dy ψ (z + Complex.I * (t : ℂ))) =
        fun t : ℝ => -2 * α * (z.im - z₁.im + t) * Real.exp (-α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im + t) ^ 2)) :=
      funext fun t => by
        rw [hdy]; congr 1
        · congr 1; simp; ring
        · congr 2; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
    have h1 : HasDerivAt (fun t : ℝ => -2 * α * (z.im - z₁.im + t)) (-2 * α) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (z.im - z₁.im)).const_mul (-2 * α)).congr_deriv (by ring)
    have hg : HasDerivAt (fun t : ℝ => -α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im + t) ^ 2))
        (-2 * α * (z.im - z₁.im)) 0 := by
      have hd := ((((hasDerivAt_id (0 : ℝ)).const_add (z.im - z₁.im)).pow 2).const_add ((z.re - z₁.re) ^ 2)).const_mul (-α)
      exact hd.congr_deriv (by simp only [id_eq]; ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im + t) ^ 2)))
        (Real.exp (-α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im + 0) ^ 2)) * (-2 * α * (z.im - z₁.im))) 0 :=
      (Real.hasDerivAt_exp _).comp 0 hg
    have hm : HasDerivAt (fun t : ℝ => -2 * α * (z.im - z₁.im + t) *
        Real.exp (-α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im + t) ^ 2))) _ 0 := h1.mul h2
    change deriv (fun t : ℝ => dy ψ (z + Complex.I * (t : ℂ))) 0 = _
    rw [heq, hm.deriv]; simp only [add_zero, hns]; ring

private lemma hopf_ray_contradiction {b ψ : ℂ → ℝ} {z₂ u : ℂ} {ε : ℝ}
    (hb : ContDiff ℝ smTop b) (hψ : ContDiff ℝ smTop ψ) (hε_pos : 0 < ε)
    (hd_nonneg : 0 ≤ deriv (fun t : ℝ => b (z₂ - (t : ℂ) * u) - ε * ψ (z₂ - (t : ℂ) * u)) 0)
    (hdb0 : deriv (fun t : ℝ => b (z₂ - (t : ℂ) * u)) 0 = 0)
    (hdψ_neg : deriv (fun t : ℝ => -(ψ (z₂ - (t : ℂ) * u))) 0 < 0) : False := by
  let ray : ℝ → ℂ := fun t => z₂ - (t : ℂ) * u
  have hray : ContDiff ℝ smTop ray := contDiff_const.sub (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have h1 : HasDerivAt (fun t : ℝ => b (ray t)) (deriv (fun t : ℝ => b (ray t)) 0) 0 :=
    ((hb.comp hray).differentiable smTop_ne_zero 0).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => -(ψ (ray t))) (deriv (fun t : ℝ => -(ψ (ray t))) 0) 0 :=
    ((hψ.neg.comp hray).differentiable smTop_ne_zero 0).hasDerivAt
  have hsum : (fun t : ℝ => b (z₂ - (t : ℂ) * u) - ε * ψ (z₂ - (t : ℂ) * u)) =
      fun t => b (ray t) + ε * -(ψ (ray t)) := funext fun _ => by ring
  have hadd : HasDerivAt (fun t : ℝ => b (ray t) + ε * -(ψ (ray t)))
      (deriv (fun t : ℝ => b (ray t)) 0 + ε * deriv (fun t : ℝ => -(ψ (ray t))) 0) 0 :=
    h1.add (h2.const_mul ε)
  rw [hsum, hadd.deriv] at hd_nonneg
  linarith only [hd_nonneg, hdb0, mul_neg_of_pos_of_neg hε_pos hdψ_neg]

lemma hopf_strong_min_principle {O : Set ℂ} (hOo : IsOpen O)
    {c₁ c₂ c₀ b : ℂ → ℝ} (hb : ContDiff ℝ smTop b)
    (hc₁_c : ContinuousOn c₁ O) (hc₂_c : ContinuousOn c₂ O) (hc₀_c : ContinuousOn c₀ O)
    (hc₀_pos : ∀ z ∈ O, 0 < c₀ z)
    (hb_nn : ∀ z ∈ O, 0 ≤ b z)
    (hpde : ∀ z ∈ O, dx (dx b) z + dy (dy b) z + c₁ z * dx b z + c₂ z * dy b z - c₀ z * b z = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ O) (hb0 : b z₀ = 0) :
    ∃ r > 0, Metric.ball z₀ r ⊆ O ∧ ∀ z ∈ Metric.ball z₀ r, b z = 0 := by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hOo z₀ hz₀
  refine ⟨r₀ / 4, by linarith only [hr₀],
    (Metric.ball_subset_ball (by linarith only [hr₀])).trans hr₀_sub, ?_⟩
  intro z₁ hz₁; by_contra hne
  have hb1_pos : 0 < b z₁ := lt_of_le_of_ne (hb_nn z₁ (hr₀_sub (Metric.ball_subset_ball (by linarith only [hr₀]) hz₁))) (Ne.symm hne)
  -- Find nearest zero `z₂` of `b` to `z₁`
  let Z : Set ℂ := {z ∈ Metric.closedBall z₁ (r₀ / 2) | b z = 0}
  have hZ_cpct : IsCompact Z := (isCompact_closedBall z₁ (r₀ / 2)).of_isClosed_subset
    (Metric.isClosed_closedBall.inter (isClosed_eq hb.continuous continuous_const)) (fun _ h => h.1)
  have hz₀_Z : z₀ ∈ Z := ⟨Metric.mem_closedBall.mpr (by
    have := Metric.mem_ball.mp hz₁; rw [dist_comm]; linarith only [this, hr₀]), hb0⟩
  obtain ⟨z₂, hz₂_Z, hz₂_min⟩ := hZ_cpct.exists_isMinOn ⟨z₀, hz₀_Z⟩ (continuous_const.dist continuous_id).continuousOn
  let R : ℝ := dist z₁ z₂
  have hR_pos : 0 < R := dist_pos.mpr fun h => hb1_pos.ne' (h ▸ hz₂_Z.2)
  have hR_le : R ≤ r₀ / 2 := by
    change dist z₁ z₂ ≤ r₀ / 2; rw [dist_comm]; exact Metric.mem_closedBall.mp hz₂_Z.1
  have hclB_O : Metric.closedBall z₁ R ⊆ O := fun z hz => hr₀_sub (Metric.mem_ball.mpr (by
    have h1 := dist_triangle z z₁ z₀
    have h2 : dist z z₁ ≤ R := Metric.mem_closedBall.mp hz
    have h3 : dist z₁ z₀ < r₀ / 4 := Metric.mem_ball.mp hz₁
    linarith only [h1, h2, h3, hR_le, hr₀]))
  have hB_pos : ∀ z ∈ Metric.ball z₁ R, 0 < b z := fun z hz => by
    by_contra hle; push Not at hle
    have hbz : b z = 0 := le_antisymm hle (hb_nn z (hclB_O (Metric.ball_subset_closedBall hz)))
    have hzZ : z ∈ Z := ⟨Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans hR_le), hbz⟩
    have hle_d : dist z₁ z₂ ≤ dist z₁ z := hz₂_min hzZ
    have hlt_d : dist z₁ z < R := by rw [dist_comm]; exact Metric.mem_ball.mp hz
    linarith only [hle_d, hlt_d]
  -- Annular Hopf barrier `ψ(z) = exp(-α ‖z - z₁‖²) - exp(-α R²)` on `A = B_R(z₁) \ closedBall z₁ (R/2)`
  let A : Set ℂ := Metric.ball z₁ R \ Metric.closedBall z₁ (R / 2)
  have hA_open : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hA_cl_O : closure A ⊆ Metric.closedBall z₁ R :=
    closure_minimal (Set.sdiff_subset.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hA_cpct : IsCompact (closure A) := (isCompact_closedBall z₁ R).of_isClosed_subset isClosed_closure hA_cl_O
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall z₁ R).exists_bound_of_continuousOn (hc₁_c.mono hclB_O)
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall z₁ R).exists_bound_of_continuousOn (hc₂_c.mono hclB_O)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall z₁ R).exists_bound_of_continuousOn (hc₀_c.mono hclB_O)
  let M : ℝ := max (max M1 M2) (max M0 0)
  have hM_nn : 0 ≤ M := (le_max_right M0 0).trans (le_max_right _ _)
  let α : ℝ := max 1 ((4 + 4 * M * R + M + 1) / R ^ 2)
  have hα_pos : 0 < α := lt_of_lt_of_le one_pos (le_max_left _ _)
  let ψ : ℂ → ℝ := fun z => Real.exp (-α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im) ^ 2)) - Real.exp (-α * R ^ 2)
  obtain ⟨hψ_cd, hψ_dx, hψ_dy, hψ_dxx, hψ_dyy⟩ := hopf_barrier_derivs α R z₁
  have hLψ_pos : ∀ z ∈ A, 0 < dx (dx ψ) z + dy (dy ψ) z + c₁ z * dx ψ z + c₂ z * dy ψ z - c₀ z * ψ z := fun z hz => by
    have hcb : z ∈ Metric.closedBall z₁ R := Metric.ball_subset_closedBall hz.1
    have hρ_lo : R / 2 < ‖z - z₁‖ := by
      rw [← dist_eq_norm]; exact not_le.mp fun h => hz.2 (Metric.mem_closedBall.mpr h)
    have hρ_hi : ‖z - z₁‖ < R := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz.1
    have hns : (z.re - z₁.re) ^ 2 + (z.im - z₁.im) ^ 2 = ‖z - z₁‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have he_pos : 0 < Real.exp (-α * ‖z - z₁‖ ^ 2) := Real.exp_pos _
    have hc1_le : |c₁ z| ≤ M := ((by simpa [Real.norm_eq_abs] using hM1 z hcb : |c₁ z| ≤ M1).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hc2_le : |c₂ z| ≤ M := ((by simpa [Real.norm_eq_abs] using hM2 z hcb : |c₂ z| ≤ M2).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hc0_le : c₀ z ≤ M := (le_abs_self _).trans (((by simpa [Real.norm_eq_abs] using hM0 z hcb : |c₀ z| ≤ M0).trans (le_max_left _ _)).trans (le_max_right _ _))
    have hdx_bd : -2 * α * M * R * Real.exp (-α * ‖z - z₁‖ ^ 2) ≤ c₁ z * dx ψ z := by
      rw [hψ_dx]
      have hre : |z.re - z₁.re| ≤ R := (Complex.abs_re_le_norm (z - z₁)).trans hρ_hi.le
      have hprod : |c₁ z * (z.re - z₁.re)| ≤ M * R := by rw [abs_mul]; exact mul_le_mul hc1_le hre (abs_nonneg _) hM_nn
      have hl : -(M * R) ≤ c₁ z * (z.re - z₁.re) := neg_le_of_abs_le hprod
      have hr : c₁ z * (z.re - z₁.re) ≤ M * R := le_of_abs_le hprod
      nlinarith only [hr, mul_pos hα_pos he_pos]
    have hdy_bd : -2 * α * M * R * Real.exp (-α * ‖z - z₁‖ ^ 2) ≤ c₂ z * dy ψ z := by
      rw [hψ_dy]
      have him : |z.im - z₁.im| ≤ R := (Complex.abs_im_le_norm (z - z₁)).trans hρ_hi.le
      have hprod : |c₂ z * (z.im - z₁.im)| ≤ M * R := by rw [abs_mul]; exact mul_le_mul hc2_le him (abs_nonneg _) hM_nn
      have hr : c₂ z * (z.im - z₁.im) ≤ M * R := le_of_abs_le hprod
      nlinarith only [hr, mul_pos hα_pos he_pos]
    have hψ_le : ψ z ≤ Real.exp (-α * ‖z - z₁‖ ^ 2) := by
      dsimp [ψ]; rw [hns]; linarith only [Real.exp_pos (-α * R ^ 2)]
    have hc0_t : c₀ z * ψ z ≤ M * Real.exp (-α * ‖z - z₁‖ ^ 2) := by
      have hψ_nn : 0 ≤ ψ z := by
        dsimp [ψ]; rw [hns]
        have harg : -α * R ^ 2 ≤ -α * ‖z - z₁‖ ^ 2 := by
          have : ‖z - z₁‖ ^ 2 ≤ R ^ 2 := by nlinarith only [hρ_hi, norm_nonneg (z - z₁)]
          nlinarith only [this, hα_pos]
        linarith only [Real.exp_le_exp.mpr harg]
      exact (mul_le_mul_of_nonneg_right hc0_le hψ_nn).trans (mul_le_mul_of_nonneg_left hψ_le hM_nn)
    have hlap : dx (dx ψ) z + dy (dy ψ) z = (4 * α ^ 2 * ‖z - z₁‖ ^ 2 - 4 * α) * Real.exp (-α * ‖z - z₁‖ ^ 2) := by
      rw [hψ_dxx, hψ_dyy]; rw [← hns]; ring
    have hα_big : 4 + 4 * M * R + M < α * R ^ 2 := by
      have h1 : (4 + 4 * M * R + M + 1) / R ^ 2 ≤ α := le_max_right _ _
      have := (div_le_iff₀ (sq_pos_of_pos hR_pos)).mp h1
      linarith only [this]
    have hα_ge1 : 1 ≤ α := le_max_left _ _
    have hcoef : 0 < 4 * α ^ 2 * ‖z - z₁‖ ^ 2 - 4 * α - 4 * α * M * R - M := by
      have hρ2 : R ^ 2 / 4 ≤ ‖z - z₁‖ ^ 2 := by nlinarith only [hρ_lo, hR_pos]
      have h1 : α ^ 2 * R ^ 2 ≤ 4 * α ^ 2 * ‖z - z₁‖ ^ 2 := by nlinarith only [hρ2, sq_nonneg α]
      nlinarith only [h1, hα_big, hα_ge1, hM_nn]
    rw [hlap]
    nlinarith only [hdx_bd, hdy_bd, hc0_t, hcoef, he_pos]
  -- Choose `ε > 0` so `b - ε ψ ≥ 0` on `frontier A`
  have hS_in_cpct : IsCompact (Metric.sphere z₁ (R / 2)) := isCompact_sphere z₁ (R / 2)
  have hS_in_ne : (Metric.sphere z₁ (R / 2)).Nonempty :=
    ⟨z₁ + ((R / 2 : ℝ) : ℂ), by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hR_pos).le]⟩
  obtain ⟨zs, hzs, hmin_s⟩ := hS_in_cpct.exists_isMinOn hS_in_ne hb.continuous.continuousOn
  have hbs_pos : 0 < b zs := hB_pos zs (by
    rw [Metric.mem_ball]; have := Metric.mem_sphere.mp hzs; linarith only [this, hR_pos])
  let ε : ℝ := b zs / 2
  have hε_pos : 0 < ε := half_pos hbs_pos
  have hfr_nn : ∀ z ∈ frontier A, 0 ≤ b z - ε * ψ z := fun z hz => by
    have hcb : z ∈ Metric.closedBall z₁ R := hA_cl_O hz.1
    have hnotin : z ∉ A := fun hm => hz.2 (by rw [hA_open.interior_eq]; exact hm)
    by_cases hR_eq : dist z z₁ = R
    · have hψ0 : ψ z = 0 := by
        dsimp [ψ]
        have hns : (z.re - z₁.re) ^ 2 + (z.im - z₁.im) ^ 2 = R ^ 2 := by
          have hn : ‖z - z₁‖ = R := by rw [← dist_eq_norm]; exact hR_eq
          rw [← hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        rw [hns, sub_self]
      rw [hψ0, mul_zero, sub_zero]; exact hb_nn z (hclB_O hcb)
    · have hlt : dist z z₁ < R := lt_of_le_of_ne (Metric.mem_closedBall.mp hcb) hR_eq
      have hle : dist z z₁ ≤ R / 2 := by
        by_contra hgt; push Not at hgt
        exact hnotin ⟨Metric.mem_ball.mpr hlt, fun hm => by linarith only [hgt, Metric.mem_closedBall.mp hm]⟩
      have hge : R / 2 ≤ dist z z₁ := by
        by_contra hlt2; push Not at hlt2
        have hmem_nhds : Metric.ball z₁ (R / 2) ∈ nhds z := Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hlt2)
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.mp hz.1 _ hmem_nhds
        exact hw2.2 (Metric.ball_subset_closedBall hw1)
      have hsph : z ∈ Metric.sphere z₁ (R / 2) := Metric.mem_sphere.mpr (le_antisymm hle hge)
      have hψ_le1 : ψ z ≤ 1 := by
        dsimp [ψ]
        have h1 : Real.exp (-α * ((z.re - z₁.re) ^ 2 + (z.im - z₁.im) ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith only [hα_pos, sq_nonneg (z.re - z₁.re), sq_nonneg (z.im - z₁.im)])
        linarith only [h1, Real.exp_pos (-α * R ^ 2)]
      have hbz : b zs ≤ b z := hmin_s hsph
      have h1 : ε * ψ z ≤ ε * 1 := mul_le_mul_of_nonneg_left hψ_le1 hε_pos.le
      dsimp [ε] at h1 ⊢; linarith only [hbz, h1, hbs_pos]
  have hv_nn := weak_min_principle (c₁ := c₁) (c₂ := c₂) (c₀ := c₀) hA_open hA_cpct (hb.sub (contDiff_const.mul hψ_cd))
    (fun z hz => hc₀_pos z (hclB_O (Metric.ball_subset_closedBall hz.1)))
    (fun z hz => by
      have hdx_s : ∀ (f g : ℂ → ℝ), ContDiff ℝ smTop f → ContDiff ℝ smTop g →
          dx (fun w => f w - ε * g w) z = dx f z - ε * dx g z := fun f g hf hg => by
        rw [dx_eq_fderiv ((hf.sub (contDiff_const.mul hg)).differentiable smTop_ne_zero z),
            fderiv_fun_sub (hf.differentiable smTop_ne_zero z) ((hg.differentiable smTop_ne_zero z).const_mul ε),
            fderiv_const_mul (hg.differentiable smTop_ne_zero z), sub_apply, smul_apply, smul_eq_mul,
            ← dx_eq_fderiv (hf.differentiable smTop_ne_zero z), ← dx_eq_fderiv (hg.differentiable smTop_ne_zero z)]
      have hdy_s : ∀ (f g : ℂ → ℝ), ContDiff ℝ smTop f → ContDiff ℝ smTop g →
          dy (fun w => f w - ε * g w) z = dy f z - ε * dy g z := fun f g hf hg => by
        rw [dy_eq_fderiv ((hf.sub (contDiff_const.mul hg)).differentiable smTop_ne_zero z),
            fderiv_fun_sub (hf.differentiable smTop_ne_zero z) ((hg.differentiable smTop_ne_zero z).const_mul ε),
            fderiv_const_mul (hg.differentiable smTop_ne_zero z), sub_apply, smul_apply, smul_eq_mul,
            ← dy_eq_fderiv (hf.differentiable smTop_ne_zero z), ← dy_eq_fderiv (hg.differentiable smTop_ne_zero z)]
      have h1 : dx (fun w => b w - ε * ψ w) = fun w => dx b w - ε * dx ψ w := funext fun w => by
        rw [dx_eq_fderiv ((hb.sub (contDiff_const.mul hψ_cd)).differentiable smTop_ne_zero w),
            fderiv_fun_sub (hb.differentiable smTop_ne_zero w) ((hψ_cd.differentiable smTop_ne_zero w).const_mul ε),
            fderiv_const_mul (hψ_cd.differentiable smTop_ne_zero w), sub_apply, smul_apply, smul_eq_mul,
            ← dx_eq_fderiv (hb.differentiable smTop_ne_zero w), ← dx_eq_fderiv (hψ_cd.differentiable smTop_ne_zero w)]
      have h2 : dy (fun w => b w - ε * ψ w) = fun w => dy b w - ε * dy ψ w := funext fun w => by
        rw [dy_eq_fderiv ((hb.sub (contDiff_const.mul hψ_cd)).differentiable smTop_ne_zero w),
            fderiv_fun_sub (hb.differentiable smTop_ne_zero w) ((hψ_cd.differentiable smTop_ne_zero w).const_mul ε),
            fderiv_const_mul (hψ_cd.differentiable smTop_ne_zero w), sub_apply, smul_apply, smul_eq_mul,
            ← dy_eq_fderiv (hb.differentiable smTop_ne_zero w), ← dy_eq_fderiv (hψ_cd.differentiable smTop_ne_zero w)]
      rw [h1, h2, hdx_s (dx b) (dx ψ) (contDiff_dx hb) (contDiff_dx hψ_cd),
          hdy_s (dy b) (dy ψ) (contDiff_dy hb) (contDiff_dy hψ_cd)]
      dsimp only
      have hb_eq := hpde z (hclB_O (Metric.ball_subset_closedBall hz.1))
      have hψ_gt := hLψ_pos z hz
      have hmul_gt : 0 < ε * (dx (dx ψ) z + dy (dy ψ) z + c₁ z * dx ψ z + c₂ z * dy ψ z - c₀ z * ψ z) :=
        mul_pos hε_pos hψ_gt
      linarith only [hb_eq, hmul_gt])
    hfr_nn
  -- Evaluate inward radial derivative of `b - ε ψ` at `z₂`!
  let u : ℂ := ((R⁻¹ : ℝ) : ℂ) * (z₂ - z₁)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le,
      ← dist_eq_norm, dist_comm, inv_mul_cancel₀ hR_pos.ne']
  have hge_ray : ∀ t : ℝ, 0 < t → t < R / 2 → 0 ≤ (b (z₂ - (t : ℂ) * u) - ε * ψ (z₂ - (t : ℂ) * u)) := fun t ht0 htR => by
    have hdist : dist (z₂ - (t : ℂ) * u) z₁ = R - t := by
      rw [dist_eq_norm]
      have : z₂ - (t : ℂ) * u - z₁ = (((R - t) / R : ℝ) : ℂ) * (z₂ - z₁) := by
        dsimp [u]; push_cast; field_simp [hR_pos.ne']; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith only [htR, hR_pos]) hR_pos.le),
          ← dist_eq_norm, dist_comm]
      exact div_mul_cancel₀ _ hR_pos.ne'
    exact hv_nn _ (subset_closure ⟨Metric.mem_ball.mpr (by linarith only [hdist, ht0]),
      fun hm => by linarith only [Metric.mem_closedBall.mp hm, hdist, htR]⟩)
  have hv_z₂ : b z₂ - ε * ψ z₂ = 0 := by
    rw [hz₂_Z.2]; dsimp [ψ]
    have hns : (z₂.re - z₁.re) ^ 2 + (z₂.im - z₁.im) ^ 2 = R ^ 2 := by
      have : ‖z₂ - z₁‖ = R := by rw [← dist_eq_norm, dist_comm]
      rw [← this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [hns, sub_self, mul_zero, sub_self]
  have hd_nonneg : 0 ≤ deriv (fun t : ℝ => b (z₂ - (t : ℂ) * u) - ε * ψ (z₂ - (t : ℂ) * u)) 0 := by
    let g_ray : ℝ → ℝ := fun t => b (z₂ - (t : ℂ) * u) - ε * ψ (z₂ - (t : ℂ) * u)
    have hg_cd : ContDiff ℝ smTop g_ray :=
      (hb.sub (contDiff_const.mul hψ_cd)).comp
        (contDiff_const.sub (Complex.ofRealCLM.contDiff.mul contDiff_const))
    have hg_d : HasDerivAt g_ray (deriv g_ray 0) 0 := (hg_cd.differentiable smTop_ne_zero 0).hasDerivAt
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hg_d).mono_left
      (nhdsWithin_mono 0 fun _ ht => ne_of_gt (Set.mem_Ioi.mp ht))
    exact ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos hR_pos)) fun t ht => by
      dsimp only [g_ray]
      simp only [zero_add, Complex.ofReal_zero, zero_mul, sub_zero, hv_z₂, smul_eq_mul]
      exact mul_nonneg (inv_pos.mpr ht.1).le (hge_ray t ht.1 ht.2))
  have hb_min : IsLocalMin b z₂ := Filter.eventually_of_mem (hOo.mem_nhds (hclB_O (by
    rw [Metric.mem_closedBall, dist_comm]))) fun z hz => by rw [hz₂_Z.2]; exact hb_nn z hz
  have hdb0 : deriv (fun t : ℝ => b (z₂ - (t : ℂ) * u)) 0 = 0 := by
    have hfd := hb_min.fderiv_eq_zero
    have hg : HasDerivAt (fun t : ℝ => z₂ - (t : ℂ) * u) (-u) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const u).const_sub z₂)
      simpa using this
    have hb_fd : HasFDerivAt b (fderiv ℝ b z₂) (z₂ - ((0 : ℝ) : ℂ) * u) := by
      simpa using (hb.differentiable smTop_ne_zero z₂).hasFDerivAt
    have hc : HasDerivAt (b ∘ fun t : ℝ => z₂ - (t : ℂ) * u) (fderiv ℝ b z₂ (-u)) 0 :=
      hb_fd.comp_hasDerivAt 0 hg
    change deriv (b ∘ fun t : ℝ => z₂ - (t : ℂ) * u) 0 = 0
    rw [hc.deriv, hfd]; simp
  have hdψ_neg : deriv (fun t : ℝ => -(ψ (z₂ - (t : ℂ) * u))) 0 < 0 := by
    have hns_t : ∀ t : ℝ, ((z₂ - (t : ℂ) * u).re - z₁.re) ^ 2 + ((z₂ - (t : ℂ) * u).im - z₁.im) ^ 2 = (R - t) ^ 2 := fun t => by
      have : z₂ - (t : ℂ) * u - z₁ = (((R - t) / R : ℝ) : ℂ) * (z₂ - z₁) := by
        dsimp [u]; push_cast; field_simp [hR_pos.ne']; ring
      have hn : (z₂ - (t : ℂ) * u).re - z₁.re = (z₂ - (t : ℂ) * u - z₁).re := by simp
      have hm : (z₂ - (t : ℂ) * u).im - z₁.im = (z₂ - (t : ℂ) * u - z₁).im := by simp
      rw [hn, hm, show ((z₂ - (t : ℂ) * u - z₁).re ^ 2 + (z₂ - (t : ℂ) * u - z₁).im ^ 2) = ‖z₂ - (t : ℂ) * u - z₁‖ ^ 2 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq],
        this, norm_mul, Complex.norm_real, ← dist_eq_norm, dist_comm, Real.norm_eq_abs]
      have : |((R - t) / R)| * R = |R - t| := by
        rw [abs_div, abs_of_pos hR_pos, div_mul_cancel₀ _ hR_pos.ne']
      rw [this, sq_abs]
    have hfun : (fun t : ℝ => -(ψ (z₂ - (t : ℂ) * u))) = fun t => Real.exp (-α * R ^ 2) - Real.exp (-α * (R - t) ^ 2) :=
      funext fun t => by
        dsimp [ψ]
        have h := hns_t t
        simp only [Complex.sub_re, Complex.sub_im] at h
        rw [h]; ring
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => -α * (R - t) ^ 2) (2 * α * R) 0 := by
      have hsub := ((hasDerivAt_id (0 : ℝ)).const_sub R).pow 2
      convert hsub.const_mul (-α) using 1
      · rfl
      · simp only [id_eq, sub_zero]; norm_num; ring
    have he : HasDerivAt (fun t : ℝ => Real.exp (-α * (R - t) ^ 2))
        (Real.exp (-α * (R - 0) ^ 2) * (2 * α * R)) 0 :=
      (Real.hasDerivAt_exp _).comp 0 h1
    have hsub_d : HasDerivAt (fun t : ℝ => Real.exp (-α * R ^ 2) - Real.exp (-α * (R - t) ^ 2))
        (0 - Real.exp (-α * (R - 0) ^ 2) * (2 * α * R)) 0 :=
      (hasDerivAt_const 0 (Real.exp (-α * R ^ 2))).sub he
    rw [hsub_d.deriv]
    simp only [sub_zero, zero_sub]
    linarith only [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hα_pos hR_pos)) (Real.exp_pos (-α * R ^ 2))]
  exact hopf_ray_contradiction hb hψ_cd hε_pos hd_nonneg hdb0 hdψ_neg

end StrictPos
end GeoFreeBdy
