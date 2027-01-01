import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.RadialSolution
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrange
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangePDE
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangeStrong
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.Blowup

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Identity theorem helper: a ContDiff ℝ ⊤ function f : ℂ → ℝ vanishing on unitDisk vanishes on all of ℂ. -/
private lemma eq_zero_of_contDiff_top_unitDisk {f : ℂ → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hz : ∀ w ∈ unitDisk, f w = 0) :
    ∀ w : ℂ, f w = 0 := by
  have han : AnalyticOnNhd ℝ f univ := analyticOnNhd_of_contDiff_top hf
  have hfreq : f =ᶠ[𝓝 (0 : ℂ)] 0 :=
    Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds (mem_ball_self (by norm_num))) hz
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) hfreq
  exact fun w => heq (mem_univ w)

lemma contDiff_top_dx {f : ℂ → ℝ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (dx f) := by
  rw [show dx f = fun z => (fderiv ℝ f z) 1 from funext fun z =>
    dx_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
  exact (hf.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

lemma contDiff_top_dy {f : ℂ → ℝ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (dy f) := by
  rw [show dy f = fun z => (fderiv ℝ f z) Complex.I from funext fun z =>
    dy_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
  exact (hf.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

lemma contDiff_top_dxC {f : ℂ → ℂ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (dxC f) := by
  rw [show dxC f = fun z => (fderiv ℝ f z) 1 from funext fun z =>
    dxC_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
  exact (hf.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

lemma contDiff_top_dyC {f : ℂ → ℂ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (dyC f) := by
  rw [show dyC f = fun z => (fderiv ℝ f z) Complex.I from funext fun z =>
    dyC_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
  exact (hf.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

lemma contDiff_top_covX {U : Field} (hU : okF U) : ContDiff ℝ ⊤ (covX U) :=
  (contDiff_top_dxC hU.1).sub
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hU.2.1)).mul hU.1)

lemma contDiff_top_covY {U : Field} (hU : okF U) : ContDiff ℝ ⊤ (covY U) :=
  (contDiff_top_dyC hU.1).sub
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hU.2.2)).mul hU.1)

lemma contDiff_top_magB {U : Field} (hU : okF U) : ContDiff ℝ ⊤ (magB U) :=
  (contDiff_top_dx hU.2.2).sub (contDiff_top_dy hU.2.1)

lemma contDiff_top_normSq {f : ℂ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun z : ℂ => ‖f z‖ ^ 2) := by
  rw [show (fun z : ℂ => ‖f z‖ ^ 2) = fun z => (f z).re ^ 2 + (f z).im ^ 2 from
    funext fun z => norm_sq_eq_re_im (f z)]
  exact ((Complex.reCLM.contDiff.comp hf).pow 2).add ((Complex.imCLM.contDiff.comp hf).pow 2)

/-- Restricting a ContDiff ℝ ⊤ function f : ℂ → ℝ to ℝ gives derivatives agreeing with dx and dx ∘ dx. -/
private lemma deriv_restrict_eq_dx {f : ℂ → ℝ} (hf : ContDiff ℝ ⊤ f) (r : ℝ) :
    deriv (fun x : ℝ => f (x : ℂ)) r = dx f (r : ℂ) := by
  have hd : DifferentiableAt ℝ f (r : ℂ) := (hf.differentiable (by simp)).differentiableAt
  simpa using (dx_eq_deriv_re hd (z := (r : ℂ))).symm

private lemma deriv2_restrict_eq_dxx {f : ℂ → ℝ} (hf : ContDiff ℝ ⊤ f) (r : ℝ) :
    deriv (deriv (fun x : ℝ => f (x : ℂ))) r = dx (dx f) (r : ℂ) := by
  rw [show deriv (fun x : ℝ => f (x : ℂ)) = fun x : ℝ => dx f (x : ℂ) from
    funext (deriv_restrict_eq_dx hf)]
  exact deriv_restrict_eq_dx (contDiff_top_dx hf) r

/-- Schwarz symmetry dx (dy f) = dy (dx f) for ContDiff ℝ ⊤ f : ℂ → ℝ. -/
lemma dx_dy_comm_top {f : ℂ → ℝ} (hf : ContDiff ℝ ⊤ f) (z : ℂ) :
    dx (dy f) z = dy (dx f) z := by
  have hsymm := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp : (minSmoothness ℝ 2) ≤ ⊤)
  have hdf : ∀ w : ℂ, DifferentiableAt ℝ f w := fun w => (hf.differentiable (by simp)).differentiableAt
  have h1 : dx (dy f) z = (fderiv ℝ (fderiv ℝ f) z) 1 Complex.I := by
    rw [show dy f = fun w => (fderiv ℝ f w) Complex.I from funext fun w => dy_eq_fderiv (hdf w)]
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z := ((hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) |>.differentiableAt
    rw [dx_eq_fderiv (hfd.clm_apply (differentiableAt_const Complex.I))]
    have := (fderiv_clm_apply hfd (differentiableAt_const Complex.I))
    simp [this]
  have h2 : dy (dx f) z = (fderiv ℝ (fderiv ℝ f) z) Complex.I 1 := by
    rw [show dx f = fun w => (fderiv ℝ f w) 1 from funext fun w => dx_eq_fderiv (hdf w)]
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z := ((hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) |>.differentiableAt
    rw [dy_eq_fderiv (hfd.clm_apply (differentiableAt_const (1 : ℂ)))]
    have := (fderiv_clm_apply hfd (differentiableAt_const (1 : ℂ)))
    simp [this]
  rw [h1, h2]
  exact hsymm.eq 1 Complex.I

/-- Quotient and difference rules for dx, dy. -/
private lemma dx_sub_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun w => f w - g w) z = dx f z - dx g z := by
  have h1 : fderiv ℝ (fun w => f w - g w) z = fderiv ℝ f z - fderiv ℝ g z := fderiv_sub hf hg
  have hfg : DifferentiableAt ℝ (fun w => f w - g w) z := hf.sub hg
  rw [dx_eq_fderiv hfg, dx_eq_fderiv hf, dx_eq_fderiv hg, h1]; rfl

private lemma dy_sub_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dy (fun w => f w - g w) z = dy f z - dy g z := by
  have h1 : fderiv ℝ (fun w => f w - g w) z = fderiv ℝ f z - fderiv ℝ g z := fderiv_sub hf hg
  have hfg : DifferentiableAt ℝ (fun w => f w - g w) z := hf.sub hg
  rw [dy_eq_fderiv hfg, dy_eq_fderiv hf, dy_eq_fderiv hg, h1]; rfl

private lemma dx_add_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun w => f w + g w) z = dx f z + dx g z := by
  have h1 : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z := fderiv_add hf hg
  have hfg : DifferentiableAt ℝ (fun w => f w + g w) z := hf.add hg
  rw [dx_eq_fderiv hfg, dx_eq_fderiv hf, dx_eq_fderiv hg, h1]; rfl

private lemma dy_add_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dy (fun w => f w + g w) z = dy f z + dy g z := by
  have h1 : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z := fderiv_add hf hg
  have hfg : DifferentiableAt ℝ (fun w => f w + g w) z := hf.add hg
  rw [dy_eq_fderiv hfg, dy_eq_fderiv hf, dy_eq_fderiv hg, h1]; rfl

private lemma dx_mul_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun w => f w * g w) z = dx f z * g z + f z * dx g z := by
  have h1 : fderiv ℝ (fun w => f w * g w) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z := fderiv_mul hf hg
  have hfg : DifferentiableAt ℝ (fun w => f w * g w) z := hf.mul hg
  rw [dx_eq_fderiv hfg, dx_eq_fderiv hf, dx_eq_fderiv hg, h1]
  simp [smul_eq_mul]; ring

private lemma dy_mul_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dy (fun w => f w * g w) z = dy f z * g z + f z * dy g z := by
  have h1 : fderiv ℝ (fun w => f w * g w) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z := fderiv_mul hf hg
  have hfg : DifferentiableAt ℝ (fun w => f w * g w) z := hf.mul hg
  rw [dy_eq_fderiv hfg, dy_eq_fderiv hf, dy_eq_fderiv hg, h1]
  simp [smul_eq_mul]; ring

private lemma dx_div_at {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hgn : g z ≠ 0) :
    dx (fun w => f w / g w) z = (dx f z * g z - f z * dx g z) / g z ^ 2 := by
  have h0 : z + ((0 : ℝ) : ℂ) = z := by rw [Complex.ofReal_zero, add_zero]
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + (t : ℂ)) 0 :=
    (differentiableAt_const z).add Complex.ofRealCLM.differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (dx f z) 0 :=
    (DifferentiableAt.comp (0 : ℝ) (h0.symm ▸ hf) hlin).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => g (z + (t : ℂ))) (dx g z) 0 :=
    (DifferentiableAt.comp (0 : ℝ) (h0.symm ▸ hg) hlin).hasDerivAt
  have hq := h1.div h2 (h0.symm ▸ hgn)
  have hq' : HasDerivAt (fun t : ℝ => f (z + (t : ℂ)) / g (z + (t : ℂ)))
      ((dx f z * g z - f z * dx g z) / g z ^ 2) 0 :=
    hq.congr_deriv (by rw [h0])
  exact hq'.deriv

private lemma dy_div_at {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hgn : g z ≠ 0) :
    dy (fun w => f w / g w) z = (dy f z * g z - f z * dy g z) / g z ^ 2 := by
  have h0 : z + Complex.I * ((0 : ℝ) : ℂ) = z := by rw [Complex.ofReal_zero, mul_zero, add_zero]
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
    (differentiableAt_const z).add ((differentiableAt_const Complex.I).mul Complex.ofRealCLM.differentiableAt)
  have h1 : HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (dy f z) 0 :=
    (DifferentiableAt.comp (0 : ℝ) (h0.symm ▸ hf) hlin).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => g (z + Complex.I * (t : ℂ))) (dy g z) 0 :=
    (DifferentiableAt.comp (0 : ℝ) (h0.symm ▸ hg) hlin).hasDerivAt
  have hq := h1.div h2 (h0.symm ▸ hgn)
  have hq' : HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ)) / g (z + Complex.I * (t : ℂ)))
      ((dy f z * g z - f z * dy g z) / g z ^ 2) 0 :=
    hq.congr_deriv (by rw [h0])
  exact hq'.deriv

/-- Gauge-invariant curl identity for any smooth field U at a point z with U.1 z ≠ 0:
  dx (Jy / s) z - dy (Jx / s) z = -magB U z. -/
lemma curl_current_eq_neg_magB {U : Field} (hU : okF U) {z : ℂ} (hne : U.1 z ≠ 0) :
    let s := fun w => ‖U.1 w‖ ^ 2
    let Jx := fun w => (covX U w * starRingEnd ℂ (U.1 w)).im
    let Jy := fun w => (covY U w * starRingEnd ℂ (U.1 w)).im
    dx (fun w => Jy w / s w) z - dy (fun w => Jx w / s w) z = -magB U z := by
  intro s Jx Jy
  have hs_pos : 0 < s z := sq_pos_of_pos (norm_pos_iff.2 hne)
  have hs_top := contDiff_top_normSq hU.1
  have hUr_top : ContDiff ℝ ⊤ (fun w => (U.1 w).re) := Complex.reCLM.contDiff.comp hU.1
  have hUi_top : ContDiff ℝ ⊤ (fun w => (U.1 w).im) := Complex.imCLM.contDiff.comp hU.1
  have hXr_d : DifferentiableAt ℝ (fun w => (covX U w).re) z := (Complex.reCLM.contDiff.comp (contDiff_top_covX hU)).differentiable (by simp) |>.differentiableAt
  have hXi_d : DifferentiableAt ℝ (fun w => (covX U w).im) z := (Complex.imCLM.contDiff.comp (contDiff_top_covX hU)).differentiable (by simp) |>.differentiableAt
  have hYr_d : DifferentiableAt ℝ (fun w => (covY U w).re) z := (Complex.reCLM.contDiff.comp (contDiff_top_covY hU)).differentiable (by simp) |>.differentiableAt
  have hYi_d : DifferentiableAt ℝ (fun w => (covY U w).im) z := (Complex.imCLM.contDiff.comp (contDiff_top_covY hU)).differentiable (by simp) |>.differentiableAt
  have hUr_d : DifferentiableAt ℝ (fun w => (U.1 w).re) z := hUr_top.differentiable (by simp) |>.differentiableAt
  have hUi_d : DifferentiableAt ℝ (fun w => (U.1 w).im) z := hUi_top.differentiable (by simp) |>.differentiableAt
  have hAx_d : DifferentiableAt ℝ U.2.1 z := hU.2.1.differentiable (by simp) |>.differentiableAt
  have hAy_d : DifferentiableAt ℝ U.2.2 z := hU.2.2.differentiable (by simp) |>.differentiableAt
  have hJx_d : DifferentiableAt ℝ Jx z := (Complex.imCLM.contDiff.comp ((contDiff_top_covX hU).mul (Complex.conjCLE.contDiff.comp hU.1))).differentiable (by simp) |>.differentiableAt
  have hJy_d : DifferentiableAt ℝ Jy z := (Complex.imCLM.contDiff.comp ((contDiff_top_covY hU).mul (Complex.conjCLE.contDiff.comp hU.1))).differentiable (by simp) |>.differentiableAt
  have hs_d : DifferentiableAt ℝ s z := hs_top.differentiable (by simp) |>.differentiableAt
  have hdx_div := dx_div_at hJy_d hs_d hs_pos.ne'
  have hdy_div := dy_div_at hJx_d hs_d hs_pos.ne'
  have hdx_sub : ∀ {f g : ℂ → ℝ}, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      dx (fun w => f w - g w) z = dx f z - dx g z := dx_sub_at
  have hdy_sub : ∀ {f g : ℂ → ℝ}, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      dy (fun w => f w - g w) z = dy f z - dy g z := dy_sub_at
  have hdx_s : dx s z = 2 * (U.1 z).re * dx (fun w => (U.1 w).re) z + 2 * (U.1 z).im * dx (fun w => (U.1 w).im) z := by
    rw [show s = fun w => (U.1 w).re * (U.1 w).re + (U.1 w).im * (U.1 w).im from
      funext fun w => by show ‖U.1 w‖ ^ 2 = _; rw [norm_sq_eq_re_im, sq, sq],
      dx_add_at (f := fun w => (U.1 w).re * (U.1 w).re) (g := fun w => (U.1 w).im * (U.1 w).im) (hUr_d.mul hUr_d) (hUi_d.mul hUi_d),
      dx_mul_at (f := fun w => (U.1 w).re) (g := fun w => (U.1 w).re) hUr_d hUr_d,
      dx_mul_at (f := fun w => (U.1 w).im) (g := fun w => (U.1 w).im) hUi_d hUi_d]; ring
  have hdy_s : dy s z = 2 * (U.1 z).re * dy (fun w => (U.1 w).re) z + 2 * (U.1 z).im * dy (fun w => (U.1 w).im) z := by
    rw [show s = fun w => (U.1 w).re * (U.1 w).re + (U.1 w).im * (U.1 w).im from
      funext fun w => by show ‖U.1 w‖ ^ 2 = _; rw [norm_sq_eq_re_im, sq, sq],
      dy_add_at (f := fun w => (U.1 w).re * (U.1 w).re) (g := fun w => (U.1 w).im * (U.1 w).im) (hUr_d.mul hUr_d) (hUi_d.mul hUi_d),
      dy_mul_at (f := fun w => (U.1 w).re) (g := fun w => (U.1 w).re) hUr_d hUr_d,
      dy_mul_at (f := fun w => (U.1 w).im) (g := fun w => (U.1 w).im) hUi_d hUi_d]; ring
  have hXr_eq : (fun w => (covX U w).re) = fun w => dx (fun v => (U.1 v).re) w + U.2.1 w * (U.1 w).im := by
    funext w; unfold covX
    have hd := (hU.1.differentiable (by simp)).differentiableAt (x := w)
    change (dxC U.1 w - Complex.I * (U.2.1 w : ℂ) * U.1 w).re = _
    simp [Complex.mul_re, dxC_re hd]
  have hXi_eq : (fun w => (covX U w).im) = fun w => dx (fun v => (U.1 v).im) w - U.2.1 w * (U.1 w).re := by
    funext w; unfold covX
    have hd := (hU.1.differentiable (by simp)).differentiableAt (x := w)
    change (dxC U.1 w - Complex.I * (U.2.1 w : ℂ) * U.1 w).im = _
    simp [Complex.mul_im, dxC_im hd]
  have hYr_eq : (fun w => (covY U w).re) = fun w => dy (fun v => (U.1 v).re) w + U.2.2 w * (U.1 w).im := by
    funext w; unfold covY
    have hd := (hU.1.differentiable (by simp)).differentiableAt (x := w)
    change (dyC U.1 w - Complex.I * (U.2.2 w : ℂ) * U.1 w).re = _
    simp [Complex.mul_re, dyC_re hd]
  have hYi_eq : (fun w => (covY U w).im) = fun w => dy (fun v => (U.1 v).im) w - U.2.2 w * (U.1 w).re := by
    funext w; unfold covY
    have hd := (hU.1.differentiable (by simp)).differentiableAt (x := w)
    change (dyC U.1 w - Complex.I * (U.2.2 w : ℂ) * U.1 w).im = _
    simp [Complex.mul_im, dyC_im hd]
  have hd_dxr := (contDiff_top_dx hUr_top).differentiable (by simp) |>.differentiableAt (x := z)
  have hd_dxi := (contDiff_top_dx hUi_top).differentiable (by simp) |>.differentiableAt (x := z)
  have hd_dyr := (contDiff_top_dy hUr_top).differentiable (by simp) |>.differentiableAt (x := z)
  have hd_dyi := (contDiff_top_dy hUi_top).differentiable (by simp) |>.differentiableAt (x := z)
  have hdx_Jy : dx Jy z = dx (fun w => (covY U w).im) z * (U.1 z).re + (covY U z).im * dx (fun w => (U.1 w).re) z -
      (dx (fun w => (covY U w).re) z * (U.1 z).im + (covY U z).re * dx (fun w => (U.1 w).im) z) := by
    rw [show Jy = fun w => (covY U w).im * (U.1 w).re - (covY U w).re * (U.1 w).im from
      funext fun w => by simp [Jy, Complex.mul_im]; ring,
      dx_sub_at (f := fun w => (covY U w).im * (U.1 w).re) (g := fun w => (covY U w).re * (U.1 w).im) (hYi_d.mul hUr_d) (hYr_d.mul hUi_d),
      dx_mul_at (f := fun w => (covY U w).im) (g := fun w => (U.1 w).re) hYi_d hUr_d,
      dx_mul_at (f := fun w => (covY U w).re) (g := fun w => (U.1 w).im) hYr_d hUi_d]
  have hdy_Jx : dy Jx z = dy (fun w => (covX U w).im) z * (U.1 z).re + (covX U z).im * dy (fun w => (U.1 w).re) z -
      (dy (fun w => (covX U w).re) z * (U.1 z).im + (covX U z).re * dy (fun w => (U.1 w).im) z) := by
    rw [show Jx = fun w => (covX U w).im * (U.1 w).re - (covX U w).re * (U.1 w).im from
      funext fun w => by simp [Jx, Complex.mul_im]; ring,
      dy_sub_at (f := fun w => (covX U w).im * (U.1 w).re) (g := fun w => (covX U w).re * (U.1 w).im) (hXi_d.mul hUr_d) (hXr_d.mul hUi_d),
      dy_mul_at (f := fun w => (covX U w).im) (g := fun w => (U.1 w).re) hXi_d hUr_d,
      dy_mul_at (f := fun w => (covX U w).re) (g := fun w => (U.1 w).im) hXr_d hUi_d]
  rw [hdx_div, hdy_div, hdx_Jy, hdy_Jx, hdx_s, hdy_s,
      hYr_eq, hYi_eq, hXr_eq, hXi_eq,
      dx_add_at (f := dy (fun v => (U.1 v).re)) (g := fun w => U.2.2 w * (U.1 w).im) hd_dyr (hAy_d.mul hUi_d),
      dx_sub_at (f := dy (fun v => (U.1 v).im)) (g := fun w => U.2.2 w * (U.1 w).re) hd_dyi (hAy_d.mul hUr_d),
      dy_add_at (f := dx (fun v => (U.1 v).re)) (g := fun w => U.2.1 w * (U.1 w).im) hd_dxr (hAx_d.mul hUi_d),
      dy_sub_at (f := dx (fun v => (U.1 v).im)) (g := fun w => U.2.1 w * (U.1 w).re) hd_dxi (hAx_d.mul hUr_d),
      dx_mul_at (f := U.2.2) (g := fun w => (U.1 w).im) hAy_d hUi_d,
      dx_mul_at (f := U.2.2) (g := fun w => (U.1 w).re) hAy_d hUr_d,
      dy_mul_at (f := U.2.1) (g := fun w => (U.1 w).im) hAx_d hUi_d,
      dy_mul_at (f := U.2.1) (g := fun w => (U.1 w).re) hAx_d hUr_d,
      dx_dy_comm_top hUr_top z, dx_dy_comm_top hUi_top z]
  have hJy_v : Jy z = (dy (fun v => (U.1 v).im) z - U.2.2 z * (U.1 z).re) * (U.1 z).re -
      (dy (fun v => (U.1 v).re) z + U.2.2 z * (U.1 z).im) * (U.1 z).im := by
    change (covY U z * starRingEnd ℂ (U.1 z)).im = _
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [congrFun hYr_eq z, congrFun hYi_eq z]; ring
  have hJx_v : Jx z = (dx (fun v => (U.1 v).im) z - U.2.1 z * (U.1 z).re) * (U.1 z).re -
      (dx (fun v => (U.1 v).re) z + U.2.1 z * (U.1 z).im) * (U.1 z).im := by
    change (covX U z * starRingEnd ℂ (U.1 z)).im = _
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [congrFun hXr_eq z, congrFun hXi_eq z]; ring
  have hs_v : s z = (U.1 z).re ^ 2 + (U.1 z).im ^ 2 := norm_sq_eq_re_im (U.1 z)
  rw [hJy_v, hJx_v, congrFun hYr_eq z, congrFun hYi_eq z, congrFun hXr_eq z, congrFun hXi_eq z]
  unfold magB
  field_simp [hs_pos.ne']
  rw [hs_v]
  ring

/-- For a rotationally symmetric ContDiff ℝ ⊤ function f : ℂ → ℝ, dy (dy f) (r : ℂ) = dx f (r : ℂ) / r
for all r ≠ 0. -/
private lemma dyy_eq_dx_div_r_of_radial {f : ℂ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hrad : ∀ z : ℂ, z.re * dy f z - z.im * dx f z = 0) {r : ℝ} (hr : r ≠ 0) :
    dy (dy f) (r : ℂ) = dx f (r : ℂ) / r := by
  have h1 : dy (fun z : ℂ => z.re * dy f z - z.im * dx f z) (r : ℂ) = 0 := by
    rw [show (fun z : ℂ => z.re * dy f z - z.im * dx f z) = fun _ => 0 from funext hrad]
    unfold dy; simp
  have hd_re : DifferentiableAt ℝ (fun z : ℂ => z.re) (r : ℂ) := Complex.reCLM.differentiableAt
  have hd_im : DifferentiableAt ℝ (fun z : ℂ => z.im) (r : ℂ) := Complex.imCLM.differentiableAt
  have hd_dx : DifferentiableAt ℝ (dx f) (r : ℂ) := ((contDiff_top_dx hf).differentiable (by simp)).differentiableAt
  have hd_dy : DifferentiableAt ℝ (dy f) (r : ℂ) := ((contDiff_top_dy hf).differentiable (by simp)).differentiableAt
  have hdy_sub := dy_sub_at (f := fun z : ℂ => z.re * dy f z) (g := fun z : ℂ => z.im * dx f z)
    (hd_re.mul hd_dy) (hd_im.mul hd_dx)
  rw [hdy_sub, dy_mul_at (f := fun z : ℂ => z.re) (g := dy f) hd_re hd_dy,
      dy_mul_at (f := fun z : ℂ => z.im) (g := dx f) hd_im hd_dx] at h1
  have hre0 : dy (fun z : ℂ => z.re) (r : ℂ) = 0 := by unfold dy; simp
  have him1 : dy (fun z : ℂ => z.im) (r : ℂ) = 1 := by
    unfold dy; simp
  simp only [Complex.ofReal_re, Complex.ofReal_im, hre0, him1, zero_mul, zero_add, one_mul] at h1
  exact (eq_div_iff hr).2 (by linarith)

/-- Smooth positive denominator matching t on [1/2, ∞) and strictly above 1/4 everywhere. -/
private noncomputable def safeDenom (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 1 / 2 - (1 / 2 - t) / (1 + 4 * (1 / 2 - t)) else t

private lemma safeDenom_gt_quarter (t : ℝ) : 1 / 4 < safeDenom t := by
  unfold safeDenom; split_ifs with ht
  · have hd : 0 < 1 + 4 * (1 / 2 - t) := by linarith
    have : (1 / 2 - t) / (1 + 4 * (1 / 2 - t)) < 1 / 4 := by
      rw [div_lt_div_iff₀ hd (by norm_num)]; linarith
    linarith
  · linarith

private lemma safeDenom_eq_self {t : ℝ} (ht : 1 / 2 ≤ t) : safeDenom t = t := by
  unfold safeDenom; split_ifs with h1
  · have : t = 1 / 2 := by linarith
    subst this; norm_num
  · rfl

private lemma safeDenom_contDiff : ContDiff ℝ 1 safeDenom := by
  rw [contDiff_one_iff_deriv]
  have hd : ∀ t : ℝ, HasDerivAt safeDenom (if t ≤ 1 / 2 then 1 / (1 + 4 * (1 / 2 - t)) ^ 2 else 1) t := fun t => by
    by_cases h1 : t < 1 / 2
    · rw [ite_eq_left h1.le]
      have hden : 1 + 4 * (1 / 2 - t) ≠ 0 := by linarith
      have hnum : HasDerivAt (fun x : ℝ => 1 / 2 - x) (-1) t :=
        ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hden_d : HasDerivAt (fun x : ℝ => 1 + 4 * (1 / 2 - x)) (-4) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hnum.const_mul 4)).congr_deriv (by ring)
      have hq := (hasDerivAt_const t (1 / 2 : ℝ)).sub (hnum.div hden_d hden)
      have hq' : HasDerivAt (fun x : ℝ => 1 / 2 - (1 / 2 - x) / (1 + 4 * (1 / 2 - x)))
          (1 / (1 + 4 * (1 / 2 - t)) ^ 2) t :=
        hq.congr_deriv (by field_simp [hden]; ring)
      exact hq'.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds h1) fun s (hs : s < 1 / 2) => ite_eq_left hs.le)
    · by_cases h2 : 1 / 2 < t
      · rw [ite_eq_right (by linarith)]
        exact (hasDerivAt_id t).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds h2) fun s (hs : 1 / 2 < s) => ite_eq_right (by linarith))
      · have ht : t = 1 / 2 := by linarith
        subst ht
        simp only [le_refl, ↓reduceIte, sub_self, mul_zero, add_zero, one_pow, div_one]
        refine hasDerivAt_iff_tendsto_slope.2 ?_
        have hbd : ∀ᶠ s in 𝓝[≠] (1 / 2 : ℝ), |slope safeDenom (1 / 2) s - 1| ≤ 4 * |s - 1 / 2| := by
          filter_upwards [self_mem_nhdsWithin] with s (he : s ≠ 1 / 2)
          unfold slope safeDenom
          by_cases hs : s ≤ 1 / 2
          · simp only [smul_eq_mul, vsub_eq_sub, ite_eq_left hs, ite_eq_left (le_refl (1 / 2 : ℝ))]
            have hp : 0 < 1 / 2 - s := by linarith [lt_of_le_of_ne hs he]
            have hden : 0 < 1 + 4 * (1 / 2 - s) := by linarith
            have heq : (s - 1 / 2)⁻¹ * (1 / 2 - (1 / 2 - s) / (1 + 4 * (1 / 2 - s)) - (1 / 2 - (1 / 2 - 1 / 2) / (1 + 4 * (1 / 2 - 1 / 2)))) - 1 =
                -4 * (1 / 2 - s) / (1 + 4 * (1 / 2 - s)) := by
              have h3 : 3 - 4 * s ≠ 0 := by linarith
              rw [show 1 + 4 * (1 / 2 - s) = 3 - 4 * s by ring,
                  show (1 / 2 : ℝ) - (1 / 2 - 1 / 2) / (1 + 4 * (1 / 2 - 1 / 2)) = 1 / 2 by norm_num,
                  show (1 / 2 : ℝ) - (1 / 2 - s) / (3 - 4 * s) - 1 / 2 = (s - 1 / 2) / (3 - 4 * s) by ring,
                  show (s - 1 / 2)⁻¹ * ((s - 1 / 2) / (3 - 4 * s)) = 1 / (3 - 4 * s) by
                    rw [← mul_div_assoc, inv_mul_cancel₀ (sub_ne_zero.2 he)]]
              apply mul_right_cancel₀ h3
              rw [sub_mul, div_mul_cancel₀ _ h3, div_mul_cancel₀ _ h3]; ring
            rw [heq, abs_div, abs_of_pos hden, abs_mul, abs_of_neg (by norm_num : (-4 : ℝ) < 0),
                abs_of_pos hp, abs_of_neg (by linarith : s - 1 / 2 < 0)]
            have : 4 * (1 / 2 - s) / (1 + 4 * (1 / 2 - s)) ≤ 4 * (1 / 2 - s) := by
              rw [div_le_iff₀ hden]; nlinarith
            linarith
          · simp only [smul_eq_mul, vsub_eq_sub, ite_eq_right hs, ite_eq_left (le_refl (1 / 2 : ℝ))]
            have hhalf : (1 / 2 : ℝ) - (1 / 2 - 1 / 2) / (1 + 4 * (1 / 2 - 1 / 2)) = 1 / 2 := by norm_num
            rw [hhalf, inv_mul_cancel₀ (sub_ne_zero.2 he), sub_self, abs_zero]; positivity
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero_norm' (by filter_upwards [hbd] with s hs; simpa [Real.norm_eq_abs] using hs) ?_
        have hc : Continuous (fun s : ℝ => 4 * |s - 1 / 2|) :=
          continuous_const.mul (continuous_id.sub continuous_const).abs
        have ht : Tendsto (fun s : ℝ => 4 * |s - 1 / 2|) (𝓝 (1 / 2 : ℝ)) (𝓝 0) := by
          simpa using hc.continuousAt (x := (1 / 2 : ℝ)) |>.tendsto
        simpa only [one_div] using ht.mono_left (nhdsWithin_le_nhds (s := ({(1 / 2 : ℝ)}ᶜ)))
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  have heq : deriv safeDenom = fun t => 1 / (1 + 4 * (1 / 2 - min t (1 / 2))) ^ 2 := by
    funext t; rw [(hd t).deriv]; split_ifs with ht
    · rw [min_eq_left ht]
    · rw [min_eq_right (le_of_not_ge ht)]; norm_num
  rw [heq]
  exact continuous_const.div
    ((continuous_const.add (continuous_const.mul (continuous_const.sub (continuous_id.min continuous_const)))).pow 2)
    fun t => by have h0 : 0 ≤ 1 / 2 - min t (1 / 2) := by linarith [min_le_right t (1 / 2)]
                have h1 : 0 < 1 + 4 * (1 / 2 - min t (1 / 2)) := by linarith
                exact (pow_pos h1 2).ne'

/-- Real-analytic extension contradiction: if a global C^ω minimizer U agrees on unitDisk with a
RadialSol K h (in modulus squared and magnetic field), then Blowup.no_global_radial_ext gives False! -/
lemma false_of_minim_eq_radial {K h : ℝ} {U : Field} (sol : RadialSol K h)
    (hK : 100 ≤ K) (h8 : 8 * h ≤ K) (hh : 0 < h)
    (hmin : minimF K h U)
    (hs_eq : ∀ z ∈ unitDisk, ‖U.1 z‖ ^ 2 = sol.F (projI (z.re ^ 2 + z.im ^ 2)) ^ 2)
    (hB_eq : ∀ z ∈ unitDisk, magB U z = sol.G (projI (z.re ^ 2 + z.im ^ 2))) : False := by
  have hU := hmin.1
  set s : ℂ → ℝ := fun z => ‖U.1 z‖ ^ 2
  set B : ℂ → ℝ := magB U
  set Jx : ℂ → ℝ := fun z => (covX U z * starRingEnd ℂ (U.1 z)).im
  set Jy : ℂ → ℝ := fun z => (covY U z * starRingEnd ℂ (U.1 z)).im
  have hs_top : ContDiff ℝ ⊤ s := contDiff_top_normSq hU.1
  have hB_top : ContDiff ℝ ⊤ B := contDiff_top_magB hU
  have hJx_top : ContDiff ℝ ⊤ Jx :=
    Complex.imCLM.contDiff.comp ((contDiff_top_covX hU).mul (Complex.conjCLE.contDiff.comp hU.1))
  have hJy_top : ContDiff ℝ ⊤ Jy :=
    Complex.imCLM.contDiff.comp ((contDiff_top_covY hU).mul (Complex.conjCLE.contDiff.comp hU.1))
  obtain ⟨hF'_c, hFd⟩ := radialSol_F_hasDerivWithinAt sol
  have hs_rad_disk : ∀ z ∈ unitDisk, z.re * dy s z - z.im * dx s z = 0 := fun z hz => by
    by_cases hz0 : z = 0
    · subst hz0; simp
    have hev : s =ᶠ[𝓝 z] fun w => sol.F (projI (w.re ^ 2 + w.im ^ 2)) ^ 2 :=
      Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds hz) hs_eq
    have ht_mem : z.re ^ 2 + z.im ^ 2 ∈ Ioo (0 : ℝ) 1 := by
      have hn : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
      have hsq : z.re ^ 2 + z.im ^ 2 < 1 := by rw [← norm_sq_eq_re_im]; nlinarith [norm_nonneg z]
      exact ⟨by by_contra hle; push Not at hle
                exact hz0 (Complex.ext (show z.re = 0 by nlinarith [sq_nonneg z.re, sq_nonneg z.im])
                  (show z.im = 0 by nlinarith [sq_nonneg z.re, sq_nonneg z.im])), hsq⟩
    have hφ_d : DifferentiableAt ℝ (fun t : ℝ => sol.F (projI t) ^ 2) (z.re ^ 2 + z.im ^ 2) :=
      (((hFd _ ⟨ht_mem.1.le, ht_mem.2.le⟩).hasDerivAt (Icc_mem_nhds ht_mem.1 ht_mem.2)).pow 2).differentiableAt
    have htx : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
    have hty : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
    have hdx_e : dx s z = dx (fun w => sol.F (projI (w.re ^ 2 + w.im ^ 2)) ^ 2) z := by
      unfold dx; exact Filter.EventuallyEq.deriv_eq (htx.eventually hev)
    have hdy_e : dy s z = dy (fun w => sol.F (projI (w.re ^ 2 + w.im ^ 2)) ^ 2) z := by
      unfold dy; exact Filter.EventuallyEq.deriv_eq (hty.eventually hev)
    rw [hdx_e, hdy_e, dx_radial (φ := fun t => sol.F (projI t) ^ 2) hφ_d,
        dy_radial (φ := fun t => sol.F (projI t) ^ 2) hφ_d]; ring
  have hs_rad_all : ∀ z : ℂ, z.re * dy s z - z.im * dx s z = 0 :=
    eq_zero_of_contDiff_top_unitDisk
      ((Complex.reCLM.contDiff.mul (contDiff_top_dy hs_top)).sub
       (Complex.imCLM.contDiff.mul (contDiff_top_dx hs_top))) hs_rad_disk
  have hB_rad_disk : ∀ z ∈ unitDisk, z.re * dy B z - z.im * dx B z = 0 := fun z hz => by
    by_cases hz0 : z = 0
    · subst hz0; simp
    have hev : B =ᶠ[𝓝 z] fun w => sol.G (projI (w.re ^ 2 + w.im ^ 2)) :=
      Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds hz) hB_eq
    have ht_mem : z.re ^ 2 + z.im ^ 2 ∈ Ioo (0 : ℝ) 1 := by
      have hn : ‖z‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hz
      have hsq : z.re ^ 2 + z.im ^ 2 < 1 := by rw [← norm_sq_eq_re_im]; nlinarith [norm_nonneg z]
      exact ⟨by by_contra hle; push Not at hle
                exact hz0 (Complex.ext (show z.re = 0 by nlinarith [sq_nonneg z.re, sq_nonneg z.im])
                  (show z.im = 0 by nlinarith [sq_nonneg z.re, sq_nonneg z.im])), hsq⟩
    set Ge : ℝ → ℝ := fun t => h + (1 / 2 : ℝ) * ∫ r in (1 : ℝ)..t, sol.F (projI r) ^ 2 * sol.C (projI r)
    have hfc : Continuous (fun r : ℝ => sol.F (projI r) ^ 2 * sol.C (projI r)) :=
      ((sol.F.continuous.comp projI_cont).pow 2).mul (sol.C.continuous.comp projI_cont)
    have hd_Ge : HasDerivAt Ge ((1 / 2 : ℝ) * (sol.F (projI (z.re ^ 2 + z.im ^ 2)) ^ 2 * sol.C (projI (z.re ^ 2 + z.im ^ 2)))) (z.re ^ 2 + z.im ^ 2) :=
      ((hasDerivAt_const _ h).add ((intervalIntegral.integral_hasDerivAt_right
        (hfc.intervalIntegrable 1 _) (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
    have heqG : (fun t : ℝ => sol.G (projI t)) =ᶠ[𝓝 (z.re ^ 2 + z.im ^ 2)] Ge :=
      Filter.eventually_of_mem (Icc_mem_nhds ht_mem.1 ht_mem.2) fun t ht => by
        dsimp only
        rw [sol.G_eq (projI t), projI_coe ht]; unfold Ge
        have hs := intervalIntegral.integral_symm (μ := volume) (f := fun r => sol.F (projI r) ^ 2 * sol.C (projI r)) 1 t
        linarith
    have hG_d : DifferentiableAt ℝ (fun t : ℝ => sol.G (projI t)) (z.re ^ 2 + z.im ^ 2) :=
      (hd_Ge.congr_of_eventuallyEq heqG).differentiableAt
    have htx : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
    have hty : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
    have hdx_e : dx B z = dx (fun w => sol.G (projI (w.re ^ 2 + w.im ^ 2))) z := by
      unfold dx; exact Filter.EventuallyEq.deriv_eq (htx.eventually hev)
    have hdy_e : dy B z = dy (fun w => sol.G (projI (w.re ^ 2 + w.im ^ 2))) z := by
      unfold dy; exact Filter.EventuallyEq.deriv_eq (hty.eventually hev)
    rw [hdx_e, hdy_e, dx_radial (φ := fun t => sol.G (projI t)) hG_d,
        dy_radial (φ := fun t => sol.G (projI t)) hG_d]; ring
  have hB_rad_all : ∀ z : ℂ, z.re * dy B z - z.im * dx B z = 0 :=
    eq_zero_of_contDiff_top_unitDisk
      ((Complex.reCLM.contDiff.mul (contDiff_top_dy hB_top)).sub
       (Complex.imCLM.contDiff.mul (contDiff_top_dx hB_top))) hB_rad_disk
  have hBdx_all : ∀ z : ℂ, dx B z + Jy z = 0 :=
    eq_zero_of_contDiff_top_unitDisk ((contDiff_top_dx hB_top).add hJy_top)
      fun z hz => by linarith [magB_dx_eq hmin z hz]
  have hBdy_all : ∀ z : ℂ, dy B z - Jx z = 0 :=
    eq_zero_of_contDiff_top_unitDisk ((contDiff_top_dy hB_top).sub hJx_top)
      fun z hz => by linarith [magB_dy_eq hmin z hz]
  have hnorm_pde_all : ∀ z : ℂ,
      (1 / 2 : ℝ) * (dx (dx s) z + dy (dy s) z) -
        (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + K ^ 2 / 2 * (s z - 1) * s z) = 0 :=
    eq_zero_of_contDiff_top_unitDisk
      ((contDiff_const.mul ((contDiff_top_dx (contDiff_top_dx hs_top)).add (contDiff_top_dy (contDiff_top_dy hs_top)))).sub
       (((contDiff_top_normSq (contDiff_top_covX hU)).add (contDiff_top_normSq (contDiff_top_covY hU))).add
        ((contDiff_const.mul (hs_top.sub contDiff_const)).mul hs_top)))
      fun z hz => by linarith [normSq_pde hmin z hz]
  -- Boundary values at r = 1 via radial sequence rn = 1 - 1 / (n + 2) → 1
  have hrn_mem : ∀ n : ℕ, ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) ∈ unitDisk := fun n => by
    simp only [unitDisk, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hl : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_pos (by linarith)]; linarith
  have hrn_tend_R : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have hrn_tend_C : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hrn_tend_R
  have hp1 : projI ((1 : ℝ) ^ 2) = ⟨1, ⟨by norm_num, le_refl _⟩⟩ := by
    rw [one_pow]; exact projI_eq_mk ⟨by norm_num, le_refl _⟩
  set sr : ℝ → ℝ := fun r => s (r : ℂ)
  set br : ℝ → ℝ := fun r => B (r : ℂ)
  set jyr : ℝ → ℝ := fun r => Jy (r : ℂ)
  set ar : ℝ → ℝ := fun r => -jyr r / safeDenom (sr r)
  have hsr_diff : ContDiff ℝ 2 sr := (hs_top.of_le (by simp)).comp Complex.ofRealCLM.contDiff
  have hbr_diff : ContDiff ℝ 1 br := (hB_top.of_le (by simp)).comp Complex.ofRealCLM.contDiff
  have hjyr_diff : ContDiff ℝ 1 jyr := (hJy_top.of_le (by simp)).comp Complex.ofRealCLM.contDiff
  have har_diff : ContDiff ℝ 1 ar :=
    hjyr_diff.neg.div (safeDenom_contDiff.comp (hsr_diff.of_le (by norm_num)))
      fun r => (by linarith [safeDenom_gt_quarter (sr r)] : 0 < safeDenom (sr r)).ne'
  have hs1_val : sr 1 = sol.F ⟨1, ⟨by norm_num, le_refl _⟩⟩ ^ 2 := by
    have hl : Tendsto (fun n : ℕ => s ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (sr 1)) :=
      (hs_top.continuous.continuousAt (x := (1 : ℂ))).tendsto.comp hrn_tend_C
    have hrn_sq : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) ^ 2) atTop (𝓝 1) := by
      simpa [one_pow] using hrn_tend_R.pow 2
    have hr : Tendsto (fun n : ℕ => sol.F (projI ((1 - 1 / ((n : ℝ) + 2)) ^ 2)) ^ 2) atTop
        (𝓝 (sol.F ⟨1, ⟨by norm_num, le_refl _⟩⟩ ^ 2)) := by
      have ht := (((sol.F.continuous.comp projI_cont).pow 2).continuousAt (x := (1 : ℝ))).tendsto.comp hrn_sq
      simpa only [Function.comp_def, Pi.pow_apply, show projI (1 : ℝ) = ⟨1, ⟨by norm_num, le_refl _⟩⟩ from projI_eq_mk ⟨by norm_num, le_refl _⟩] using ht
    have hfeq : (fun n : ℕ => s ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) =
        fun n : ℕ => sol.F (projI ((1 - 1 / ((n : ℝ) + 2)) ^ 2)) ^ 2 :=
      funext fun n => by
        have := hs_eq _ (hrn_mem n)
        simpa only [s, Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using this
    rw [hfeq] at hl
    exact tendsto_nhds_unique hl hr
  have hbr1_val : br 1 = h := by
    have hl : Tendsto (fun n : ℕ => B ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (br 1)) :=
      (hB_top.continuous.continuousAt (x := (1 : ℂ))).tendsto.comp hrn_tend_C
    have hrn_sq : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) ^ 2) atTop (𝓝 1) := by
      simpa [one_pow] using hrn_tend_R.pow 2
    have hr : Tendsto (fun n : ℕ => sol.G (projI ((1 - 1 / ((n : ℝ) + 2)) ^ 2))) atTop (𝓝 h) := by
      have ht := ((sol.G.continuous.comp projI_cont).continuousAt (x := (1 : ℝ))).tendsto.comp hrn_sq
      simpa only [Function.comp_def, show projI (1 : ℝ) = ⟨1, ⟨by norm_num, le_refl _⟩⟩ from projI_eq_mk ⟨by norm_num, le_refl _⟩, sol.G_one] using ht
    have hfeq : (fun n : ℕ => B ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) =
        fun n : ℕ => sol.G (projI ((1 - 1 / ((n : ℝ) + 2)) ^ 2)) :=
      funext fun n => by
        have := hB_eq _ (hrn_mem n)
        simpa only [B, Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using this
    rw [hfeq] at hl
    exact tendsto_nhds_unique hl hr
  have hdsr1 : deriv sr 1 = 0 := by
    rw [deriv_restrict_eq_dx hs_top 1]
    have hval : ∀ n : ℕ, dx s ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) =
        2 * (1 - 1 / ((n : ℝ) + 2)) * (2 * sol.F (projI ((1 - 1 / ((n : ℝ) + 2)) ^ 2)) *
          radialF' sol ((1 - 1 / ((n : ℝ) + 2)) ^ 2)) := fun n => by
      set rn := 1 - 1 / ((n : ℝ) + 2)
      have hrp : 0 < rn := by
        have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      have hrlt : rn < 1 := by
        have hp1' : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have hev : s =ᶠ[𝓝 (rn : ℂ)] fun w => sol.F (projI (w.re ^ 2 + w.im ^ 2)) ^ 2 :=
        Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds (hrn_mem n)) hs_eq
      have hdF : HasDerivAt (fun t : ℝ => sol.F (projI t) ^ 2)
          (2 * sol.F (projI (rn ^ 2)) * radialF' sol (rn ^ 2)) (rn ^ 2) :=
        (((hFd (rn ^ 2) ⟨by positivity, by nlinarith⟩).hasDerivAt
          (Icc_mem_nhds (sq_pos_of_pos hrp) (by nlinarith))).pow 2).congr_deriv (by ring)
      have htx : Tendsto (fun t : ℝ => (rn : ℂ) + (t : ℂ)) (𝓝 0) (𝓝 (rn : ℂ)) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add (rn : ℂ)
      have hdx_e : dx s (rn : ℂ) = dx (fun w => sol.F (projI (w.re ^ 2 + w.im ^ 2)) ^ 2) (rn : ℂ) := by
        unfold dx; exact Filter.EventuallyEq.deriv_eq (htx.eventually hev)
      have hr2 : (rn : ℂ).re ^ 2 + (rn : ℂ).im ^ 2 = rn ^ 2 := by simp
      rw [hdx_e, dx_radial (φ := fun t => sol.F (projI t) ^ 2) (by rw [hr2]; exact hdF.differentiableAt), hr2, hdF.deriv]; simp
    have hF'1 : radialF' sol 1 = 0 := by
      unfold radialF'; simp only [one_mul]; rw [sol.F_bc, mul_zero]
    have hl : Tendsto (fun n : ℕ => dx s ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (dx s 1)) :=
      ((contDiff_top_dx hs_top).continuous.continuousAt (x := (1 : ℂ))).tendsto.comp hrn_tend_C
    have hr_cont : Continuous (fun r : ℝ =>
        2 * r * (2 * sol.F (projI (r ^ 2)) * radialF' sol (r ^ 2))) :=
      (continuous_const.mul continuous_id).mul
        ((continuous_const.mul (sol.F.continuous.comp (projI_cont.comp (continuous_id.pow 2)))).mul
          (hF'_c.comp (continuous_id.pow 2)))
    have hr : Tendsto (fun n : ℕ => 2 * (1 - 1 / ((n : ℝ) + 2)) *
        (2 * sol.F (projI ((1 - 1 / ((n : ℝ) + 2)) ^ 2)) * radialF' sol ((1 - 1 / ((n : ℝ) + 2)) ^ 2)))
        atTop (𝓝 0) := by
      have ht := (hr_cont.continuousAt (x := (1 : ℝ))).tendsto.comp hrn_tend_R
      simpa only [Function.comp_def, one_pow, hF'1, mul_zero] using ht
    have hfeq : (fun n : ℕ => dx s ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) = _ := funext hval
    rw [hfeq] at hl
    exact tendsto_nhds_unique hl hr
  have hjyr1_val : jyr 1 = -sol.C ⟨1, ⟨by norm_num, le_refl _⟩⟩ * sr 1 := by
    have heq_B : jyr 1 = -dx B (1 : ℂ) := by
      change Jy ((1 : ℝ) : ℂ) = -dx B 1; rw [Complex.ofReal_one]; linarith [hBdx_all (1 : ℂ)]
    rw [heq_B, hs1_val]
    have hval : ∀ n : ℕ, dx B ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) =
        (1 - 1 / ((n : ℝ) + 2)) * (sol.F (projI ((1 - 1 / ((n : ℝ) + 2)) ^ 2)) ^ 2 *
          sol.C (projI ((1 - 1 / ((n : ℝ) + 2)) ^ 2))) := fun n => by
      set rn := 1 - 1 / ((n : ℝ) + 2)
      have hrp : 0 < rn := by
        have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      have hrlt : rn < 1 := by
        have hp1' : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have hev : B =ᶠ[𝓝 (rn : ℂ)] fun w => sol.G (projI (w.re ^ 2 + w.im ^ 2)) :=
        Filter.eventually_of_mem (unitDisk_isOpen.mem_nhds (hrn_mem n)) hB_eq
      set Ge : ℝ → ℝ := fun t => h + (1 / 2 : ℝ) * ∫ r in (1 : ℝ)..t, sol.F (projI r) ^ 2 * sol.C (projI r)
      have hfc : Continuous (fun r : ℝ => sol.F (projI r) ^ 2 * sol.C (projI r)) :=
        ((sol.F.continuous.comp projI_cont).pow 2).mul (sol.C.continuous.comp projI_cont)
      have hd_Ge : HasDerivAt Ge ((1 / 2 : ℝ) * (sol.F (projI (rn ^ 2)) ^ 2 * sol.C (projI (rn ^ 2)))) (rn ^ 2) :=
        ((hasDerivAt_const _ h).add ((intervalIntegral.integral_hasDerivAt_right
          (hfc.intervalIntegrable 1 (rn ^ 2)) (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
      have hmem_rn2 : Icc (0 : ℝ) 1 ∈ 𝓝 (rn ^ 2) :=
        Icc_mem_nhds (sq_pos_of_pos hrp) (by nlinarith [hrp, hrlt])
      have heqG : (fun t : ℝ => sol.G (projI t)) =ᶠ[𝓝 (rn ^ 2)] Ge :=
        Filter.eventually_of_mem hmem_rn2 fun t ht => by
          dsimp only
          rw [sol.G_eq (projI t), projI_coe ht]; unfold Ge
          have hs := intervalIntegral.integral_symm (μ := volume) (f := fun r => sol.F (projI r) ^ 2 * sol.C (projI r)) 1 t
          linarith
      have hdG := hd_Ge.congr_of_eventuallyEq heqG
      have htx : Tendsto (fun t : ℝ => (rn : ℂ) + (t : ℂ)) (𝓝 0) (𝓝 (rn : ℂ)) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add (rn : ℂ)
      have hdx_e : dx B (rn : ℂ) = dx (fun w => sol.G (projI (w.re ^ 2 + w.im ^ 2))) (rn : ℂ) := by
        unfold dx; exact Filter.EventuallyEq.deriv_eq (htx.eventually hev)
      have hr2 : (rn : ℂ).re ^ 2 + (rn : ℂ).im ^ 2 = rn ^ 2 := by simp
      rw [hdx_e, dx_radial (φ := fun t => sol.G (projI t)) (by rw [hr2]; exact hdG.differentiableAt), hr2, hdG.deriv]; simp; ring
    have hl : Tendsto (fun n : ℕ => dx B ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (dx B 1)) :=
      ((contDiff_top_dx hB_top).continuous.continuousAt (x := (1 : ℂ))).tendsto.comp hrn_tend_C
    have hr_cont : Continuous (fun r : ℝ =>
        r * (sol.F (projI (r ^ 2)) ^ 2 * sol.C (projI (r ^ 2)))) :=
      continuous_id.mul (((sol.F.continuous.comp (projI_cont.comp (continuous_id.pow 2))).pow 2).mul
        (sol.C.continuous.comp (projI_cont.comp (continuous_id.pow 2))))
    have hr : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) *
        (sol.F (projI ((1 - 1 / ((n : ℝ) + 2)) ^ 2)) ^ 2 * sol.C (projI ((1 - 1 / ((n : ℝ) + 2)) ^ 2))))
        atTop (𝓝 (sol.F ⟨1, ⟨by norm_num, le_refl _⟩⟩ ^ 2 * sol.C ⟨1, ⟨by norm_num, le_refl _⟩⟩)) := by
      have ht := (hr_cont.continuousAt (x := (1 : ℝ))).tendsto.comp hrn_tend_R
      simpa only [Function.comp_def, one_pow, one_mul, show projI (1 : ℝ) = ⟨1, ⟨by norm_num, le_refl _⟩⟩ from projI_eq_mk ⟨by norm_num, le_refl _⟩] using ht
    have hfeq : (fun n : ℕ => dx B ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) = _ := funext hval
    rw [hfeq] at hl
    linarith [tendsto_nhds_unique hl hr]
  have hF1_bd := sol.F_bd ⟨1, ⟨by norm_num, le_refl _⟩⟩
  have hC1_bd := sol.C_bd ⟨1, ⟨by norm_num, le_refl _⟩⟩
  have hδ_le : 2 * h ^ 2 / K ^ 2 ≤ 1 / 32 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hs1_lo : 1 / 2 < sr 1 := by rw [hs1_val]; nlinarith [hF1_bd.1]
  have hs1_hi : sr 1 ≤ 1 := by rw [hs1_val]; nlinarith [hF1_bd.1, hF1_bd.2]
  have har1_val : ar 1 = sol.C ⟨1, ⟨by norm_num, le_refl _⟩⟩ := by
    unfold ar; rw [safeDenom_eq_self hs1_lo.le, hjyr1_val]; field_simp [show sr 1 ≠ 0 by linarith]
  refine no_global_radial_ext (K := K) (h := h) (s := sr) (a := ar) (b := br)
    (by linarith) hh hsr_diff har_diff hbr_diff hs1_lo hs1_hi hdsr1
    (by rw [har1_val]; linarith [hC1_bd.1]) (by rw [har1_val]; linarith [hC1_bd.2])
    hbr1_val (by rw [har1_val, hs1_val]; exact sol.q_one_nonneg) ?_ ?_ ?_
  · intro r hr hsr
    have hsr_pos : 0 < sr r := by linarith
    have har_r : ar r = -jyr r / sr r := by unfold ar; rw [safeDenom_eq_self hsr.le]
    have hpde := hnorm_pde_all (r : ℂ)
    have hdyy := dyy_eq_dx_div_r_of_radial hs_top hs_rad_all (by linarith : r ≠ 0)
    rw [← deriv2_restrict_eq_dxx hs_top r, hdyy, ← deriv_restrict_eq_dx hs_top r] at hpde
    have hcs : sr r * ar r ^ 2 ≤ ‖covY U (r : ℂ)‖ ^ 2 := by
      have hnorm : |jyr r| ≤ ‖covY U (r : ℂ)‖ * ‖U.1 (r : ℂ)‖ := by
        calc |jyr r| ≤ ‖covY U (r : ℂ) * starRingEnd ℂ (U.1 (r : ℂ))‖ := Complex.abs_im_le_norm _
          _ = ‖covY U (r : ℂ)‖ * ‖U.1 (r : ℂ)‖ := by rw [norm_mul, Complex.norm_conj]
      have hsq : jyr r ^ 2 ≤ ‖covY U (r : ℂ)‖ ^ 2 * sr r := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
        rw [sq_abs, mul_pow] at h1; exact h1
      rw [har_r, div_pow, neg_sq]
      calc sr r * (jyr r ^ 2 / sr r ^ 2) = jyr r ^ 2 / sr r := by field_simp [hsr_pos.ne']
        _ ≤ ‖covY U (r : ℂ)‖ ^ 2 := (div_le_iff₀ hsr_pos).2 hsq
    have : 0 ≤ ‖covX U (r : ℂ)‖ ^ 2 := sq_nonneg _
    change 2 * sr r * (ar r ^ 2 + K ^ 2 / 2 * (sr r - 1)) ≤ deriv (deriv sr) r + deriv sr r / r
    linarith
  · intro r hr hsr
    have hne : U.1 (r : ℂ) ≠ 0 := fun h0 => by
      have : sr r = 0 := by change ‖U.1 (r : ℂ)‖ ^ 2 = 0; rw [h0, norm_zero, sq, mul_zero]
      linarith
    have hcurl := curl_current_eq_neg_magB hU hne
    dsimp only at hcurl
    have hopen_sr : ar =ᶠ[𝓝 r] fun x : ℝ => -Jy (x : ℂ) / s (x : ℂ) :=
      Filter.eventually_of_mem (hsr_diff.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hsr))
        fun x (hx : 1 / 2 < sr x) => by unfold ar; rw [safeDenom_eq_self hx.le]
    have hdar : deriv ar r = -dx (fun w => Jy w / s w) (r : ℂ) := by
      rw [hopen_sr.deriv_eq]
      have hfn : (fun x : ℝ => -Jy (x : ℂ) / s (x : ℂ)) = fun x : ℝ => -(Jy (x : ℂ) / s (x : ℂ)) :=
        funext fun x => by ring
      have htop_div : ContDiffAt ℝ 1 (fun w => Jy w / s w) (r : ℂ) :=
        ((hJy_top.of_le (by simp)).contDiffAt).div ((hs_top.of_le (by simp)).contDiffAt) (by change s (r : ℂ) ≠ 0; linarith)
      have hd := (htop_div.differentiableAt (by norm_num))
      have hd_r : DifferentiableAt ℝ (fun x : ℝ => Jy (x : ℂ) / s (x : ℂ)) r :=
        hd.comp r Complex.ofRealCLM.differentiableAt
      have heq := dx_eq_deriv_re hd (z := (r : ℂ))
      rw [hfn]
      exact (hd_r.hasDerivAt.neg.deriv).trans (by simpa using congrArg Neg.neg heq.symm)
    have hdy_Jxs : dy (fun w => Jx w / s w) (r : ℂ) = -jyr r / (r * sr r) := by
      have hJx_r : Jx (r : ℂ) = 0 := by
        have hrad := hB_rad_all (r : ℂ)
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hrad
        have hdy0 : dy B (r : ℂ) = 0 := (mul_eq_zero.1 hrad).resolve_left (by linarith)
        linarith [hBdy_all (r : ℂ)]
      have hdy_Jx : dy Jx (r : ℂ) = -jyr r / r := by
        have hJe : Jx = dy B := funext fun w => by linarith [hBdy_all w]
        rw [hJe, dyy_eq_dx_div_r_of_radial hB_top hB_rad_all (by linarith : r ≠ 0)]
        have : dx B (r : ℂ) = -jyr r := by linarith [hBdx_all (r : ℂ)]
        rw [this]
      have hd_Jx : DifferentiableAt ℝ Jx (r : ℂ) := hJx_top.differentiable (by simp) |>.differentiableAt
      have hd_s : DifferentiableAt ℝ s (r : ℂ) := hs_top.differentiable (by simp) |>.differentiableAt
      rw [dy_div_at hd_Jx hd_s (by linarith : s (r : ℂ) ≠ 0), hJx_r, hdy_Jx]
      change (-jyr r / r * sr r - 0 * dy s (r : ℂ)) / sr r ^ 2 = -jyr r / (r * sr r)
      field_simp [show r ≠ 0 by linarith, show sr r ≠ 0 by linarith]; ring
    have har_r : ar r = -jyr r / sr r := by unfold ar; rw [safeDenom_eq_self hsr.le]
    rw [hdar, har_r]
    change -dx (fun w => Jy w / s w) (r : ℂ) + (-jyr r / sr r) / r = B (r : ℂ)
    have h1 : dx (fun w => Jy w / s w) (r : ℂ) - (-jyr r / (r * sr r)) = -B (r : ℂ) := by
      change dx (fun w => Jy w / s w) (r : ℂ) - dy (fun w => Jx w / s w) (r : ℂ) = -B (r : ℂ) at hcurl
      rwa [hdy_Jxs] at hcurl
    have heq : (-jyr r / sr r) / r = -jyr r / (r * sr r) := by rw [div_div, mul_comm]
    rw [heq]; linarith
  · intro r _ hsr
    rw [deriv_restrict_eq_dx hB_top r]
    have har_r : ar r = -jyr r / sr r := by unfold ar; rw [safeDenom_eq_self hsr.le]
    rw [har_r, mul_div_cancel₀ _ (by linarith : sr r ≠ 0)]
    linarith [hBdx_all (r : ℂ)]

end SingleWellRefute
