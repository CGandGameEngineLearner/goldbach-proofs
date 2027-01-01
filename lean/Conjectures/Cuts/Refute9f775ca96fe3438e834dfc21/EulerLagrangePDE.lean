import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.GaussMollify
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrange

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Derivative helper for complex-valued functions along x. -/
lemma dxC_eq_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dxC f z = (fderiv ℝ f z) 1 := by
  unfold dxC
  have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 (0 : ℝ) :=
    (Complex.ofRealCLM.hasDerivAt (x := 0)).const_add z
  have hcomp := (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ))).comp_hasDerivAt 0 hg
  simpa [Function.comp_def] using hcomp.deriv

lemma dyC_eq_fderiv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dyC f z = (fderiv ℝ f z) Complex.I := by
  unfold dyC
  have hg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I (0 : ℝ) := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul Complex.I).const_add z
  have hcomp := (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f z) (z + Complex.I * ((0 : ℝ) : ℂ))).comp_hasDerivAt 0 hg
  simpa [Function.comp_def] using hcomp.deriv

lemma dxC_re {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    (dxC f z).re = dx (fun w => (f w).re) z := by
  rw [dxC_eq_fderiv hf]
  change (Complex.reCLM ((fderiv ℝ f z) 1)) = dx (Complex.reCLM ∘ f) z
  rw [dx_eq_fderiv (Complex.reCLM.differentiableAt.comp z hf),
      (Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]; rfl

lemma dxC_im {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    (dxC f z).im = dx (fun w => (f w).im) z := by
  rw [dxC_eq_fderiv hf]
  change (Complex.imCLM ((fderiv ℝ f z) 1)) = dx (Complex.imCLM ∘ f) z
  rw [dx_eq_fderiv (Complex.imCLM.differentiableAt.comp z hf),
      (Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]; rfl

lemma dyC_re {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    (dyC f z).re = dy (fun w => (f w).re) z := by
  rw [dyC_eq_fderiv hf]
  change (Complex.reCLM ((fderiv ℝ f z) Complex.I)) = dy (Complex.reCLM ∘ f) z
  rw [dy_eq_fderiv (Complex.reCLM.differentiableAt.comp z hf),
      (Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]; rfl

lemma dyC_im {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    (dyC f z).im = dy (fun w => (f w).im) z := by
  rw [dyC_eq_fderiv hf]
  change (Complex.imCLM ((fderiv ℝ f z) Complex.I)) = dy (Complex.imCLM ∘ f) z
  rw [dy_eq_fderiv (Complex.imCLM.differentiableAt.comp z hf),
      (Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]; rfl

lemma dxC_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dxC (fun w => f w + g w) z = dxC f z + dxC g z := by
  change dxC (f + g) z = dxC f z + dxC g z
  rw [dxC_eq_fderiv (hf.add hg), dxC_eq_fderiv hf, dxC_eq_fderiv hg,
      (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]; rfl

lemma dyC_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dyC (fun w => f w + g w) z = dyC f z + dyC g z := by
  change dyC (f + g) z = dyC f z + dyC g z
  rw [dyC_eq_fderiv (hf.add hg), dyC_eq_fderiv hf, dyC_eq_fderiv hg,
      (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]; rfl

lemma dxC_smul_real {c : ℝ} {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dxC (fun w => (c : ℂ) * f w) z = (c : ℂ) * dxC f z := by
  have heq : (fun w => (c : ℂ) * f w) = c • f := funext fun w => (Complex.real_smul ..).symm
  rw [heq, dxC_eq_fderiv (hf.const_smul c), dxC_eq_fderiv hf,
      (hf.hasFDerivAt.const_smul c).fderiv]; simp [Complex.real_smul]

lemma dyC_smul_real {c : ℝ} {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dyC (fun w => (c : ℂ) * f w) z = (c : ℂ) * dyC f z := by
  have heq : (fun w => (c : ℂ) * f w) = c • f := funext fun w => (Complex.real_smul ..).symm
  rw [heq, dyC_eq_fderiv (hf.const_smul c), dyC_eq_fderiv hf,
      (hf.hasFDerivAt.const_smul c).fderiv]; simp [Complex.real_smul]

lemma dxC_mul_real {r : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hr : DifferentiableAt ℝ r z) (hf : DifferentiableAt ℝ f z) :
    dxC (fun w => (r w : ℂ) * f w) z = (dx r z : ℂ) * f z + (r z : ℂ) * dxC f z := by
  have heq : (fun w => (r w : ℂ) * f w) = r • f := funext fun w => (Complex.real_smul ..).symm
  rw [heq, dxC_eq_fderiv (hr.smul hf), dx_eq_fderiv hr, dxC_eq_fderiv hf,
    (hr.hasFDerivAt.smul hf.hasFDerivAt).fderiv]
  simp [Complex.real_smul, add_comm]

lemma dyC_mul_real {r : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hr : DifferentiableAt ℝ r z) (hf : DifferentiableAt ℝ f z) :
    dyC (fun w => (r w : ℂ) * f w) z = (dy r z : ℂ) * f z + (r z : ℂ) * dyC f z := by
  have heq : (fun w => (r w : ℂ) * f w) = r • f := funext fun w => (Complex.real_smul ..).symm
  rw [heq, dyC_eq_fderiv (hr.smul hf), dy_eq_fderiv hr, dyC_eq_fderiv hf,
    (hr.hasFDerivAt.smul hf.hasFDerivAt).fderiv]
  simp [Complex.real_smul, add_comm]

lemma dx_add_smul {f g : ℂ → ℝ} {t : ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun w => f w + t * g w) z = dx f z + t * dx g z := by
  rw [dx_add hf (hg.const_mul t),
    show dx (fun w => t * g w) z = t * dx g z from by
      rw [dx_mul (differentiableAt_const t) hg,
        show dx (fun _ : ℂ => t) z = 0 by unfold dx; simp, zero_mul, zero_add]]

lemma dy_add_smul {f g : ℂ → ℝ} {t : ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dy (fun w => f w + t * g w) z = dy f z + t * dy g z := by
  rw [dy_add hf (hg.const_mul t),
    show dy (fun w => t * g w) z = t * dy g z from by
      rw [dy_mul (differentiableAt_const t) hg,
        show dy (fun _ : ℂ => t) z = 0 by unfold dy; simp, zero_mul, zero_add]]

/-- Linear combination of two fields: U + t • W. -/
noncomputable def fieldAddSmul (U W : Field) (t : ℝ) : Field :=
  (fun z => U.1 z + (t : ℂ) * W.1 z,
   fun z => U.2.1 z + t * W.2.1 z,
   fun z => U.2.2 z + t * W.2.2 z)

lemma okF_add_smul {U W : Field} (hU : okF U) (hW : okF W) (t : ℝ) :
    okF (fieldAddSmul U W t) :=
  ⟨hU.1.add (contDiff_const.mul hW.1),
   hU.2.1.add (contDiff_const.mul hW.2.1),
   hU.2.2.add (contDiff_const.mul hW.2.2)⟩

lemma norm_sq_add_mul_re (a b : ℂ) (t : ℝ) :
    ‖a + (t : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + 2 * t * (a * starRingEnd ℂ b).re + t ^ 2 * ‖b‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

lemma firstVarG_eq_zero_of_okF {K h : ℝ} {U W : Field} (hmin : minimF K h U) (hW : okF W) :
    firstVarG K h U W = 0 := by
  have hU := hmin.1
  have hfin : volume unitDisk < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) unitDisk_isCompact_closure.measure_lt_top
  have : IsFiniteMeasure (volume.restrict unitDisk) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hc_dx : ∀ {f : ℂ → ℝ}, ContDiff ℝ ⊤ f → Continuous (dx f) := fun {f} hf => by
    rw [show dx f = fun z => (fderiv ℝ f z) 1 from funext fun z =>
      dx_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc_dy : ∀ {f : ℂ → ℝ}, ContDiff ℝ ⊤ f → Continuous (dy f) := fun {f} hf => by
    rw [show dy f = fun z => (fderiv ℝ f z) Complex.I from funext fun z =>
      dy_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc_dxC : ∀ {f : ℂ → ℂ}, ContDiff ℝ ⊤ f → Continuous (dxC f) := fun {f} hf => by
    rw [show dxC f = fun z => (fderiv ℝ f z) 1 from funext fun z =>
      dxC_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc_dyC : ∀ {f : ℂ → ℂ}, ContDiff ℝ ⊤ f → Continuous (dyC f) := fun {f} hf => by
    rw [show dyC f = fun z => (fderiv ℝ f z) Complex.I from funext fun z =>
      dyC_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
    exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc_covX : Continuous (covX U) :=
    (hc_dxC hU.1).sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.1.continuous)).mul hU.1.continuous)
  have hc_covY : Continuous (covY U) :=
    (hc_dyC hU.1).sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.2.continuous)).mul hU.1.continuous)
  have hc_dX : Continuous (dCovX U W) :=
    ((hc_dxC hW.1).sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.1.continuous)).mul hW.1.continuous)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp hW.2.1.continuous)).mul hU.1.continuous)
  have hc_dY : Continuous (dCovY U W) :=
    ((hc_dyC hW.1).sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.2.continuous)).mul hW.1.continuous)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp hW.2.2.continuous)).mul hU.1.continuous)
  have hc_pX : Continuous (fun z => -Complex.I * (W.2.1 z : ℂ) * W.1 z) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hW.2.1.continuous)).mul hW.1.continuous
  have hc_pY : Continuous (fun z => -Complex.I * (W.2.2 z : ℂ) * W.1 z) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hW.2.2.continuous)).mul hW.1.continuous
  have hc_BU : Continuous (magB U) := (hc_dx hU.2.2).sub (hc_dy hU.2.1)
  have hc_BW : Continuous (magB W) := (hc_dx hW.2.2).sub (hc_dy hW.2.1)
  have hint_c : ∀ {f : ℂ → ℝ}, Continuous f → IntegrableOn f unitDisk volume := fun hf =>
    (hf.continuousOn.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
  -- Expand glG K h (fieldAddSmul U W t) as a degree-4 polynomial in t with linear coeff firstVarIntegrand
  set c0 : ℂ → ℝ := glG K h U
  set c1 : ℂ → ℝ := firstVarIntegrand K h U W
  set c2 : ℂ → ℝ := fun z => (
    ‖dCovX U W z‖ ^ 2 + 2 * (covX U z * starRingEnd ℂ (-Complex.I * (W.2.1 z : ℂ) * W.1 z)).re +
    ‖dCovY U W z‖ ^ 2 + 2 * (covY U z * starRingEnd ℂ (-Complex.I * (W.2.2 z : ℂ) * W.1 z)).re +
    magB W z ^ 2 +
    K ^ 2 / 4 * (4 * (U.1 z * starRingEnd ℂ (W.1 z)).re ^ 2 + 2 * (‖U.1 z‖ ^ 2 - 1) * ‖W.1 z‖ ^ 2)) / 2
  set c3 : ℂ → ℝ := fun z => (
    2 * (dCovX U W z * starRingEnd ℂ (-Complex.I * (W.2.1 z : ℂ) * W.1 z)).re +
    2 * (dCovY U W z * starRingEnd ℂ (-Complex.I * (W.2.2 z : ℂ) * W.1 z)).re +
    K ^ 2 / 4 * (4 * (U.1 z * starRingEnd ℂ (W.1 z)).re * ‖W.1 z‖ ^ 2)) / 2
  set c4 : ℂ → ℝ := fun z => (
    ‖-Complex.I * (W.2.1 z : ℂ) * W.1 z‖ ^ 2 +
    ‖-Complex.I * (W.2.2 z : ℂ) * W.1 z‖ ^ 2 +
    K ^ 2 / 4 * ‖W.1 z‖ ^ 4) / 2
  have hexp : ∀ (t : ℝ) (z : ℂ), glG K h (fieldAddSmul U W t) z =
      c0 z + t * c1 z + t ^ 2 * c2 z + t ^ 3 * c3 z + t ^ 4 * c4 z := fun t z => by
    have hX : covX (fieldAddSmul U W t) z = covX U z + (t : ℂ) * dCovX U W z +
        (t ^ 2 : ℝ) * (-Complex.I * (W.2.1 z : ℂ) * W.1 z) := by
      unfold covX fieldAddSmul dCovX
      change dxC (fun w => U.1 w + (t : ℂ) * W.1 w) z - _ = _
      rw [dxC_add (hU.1.differentiable (by simp)).differentiableAt
            ((hW.1.differentiable (by simp)).differentiableAt.const_mul (t : ℂ)),
          dxC_smul_real (hW.1.differentiable (by simp)).differentiableAt]
      unfold dxC; push_cast; ring
    have hY : covY (fieldAddSmul U W t) z = covY U z + (t : ℂ) * dCovY U W z +
        (t ^ 2 : ℝ) * (-Complex.I * (W.2.2 z : ℂ) * W.1 z) := by
      unfold covY fieldAddSmul dCovY
      change dyC (fun w => U.1 w + (t : ℂ) * W.1 w) z - _ = _
      rw [dyC_add (hU.1.differentiable (by simp)).differentiableAt
            ((hW.1.differentiable (by simp)).differentiableAt.const_mul (t : ℂ)),
          dyC_smul_real (hW.1.differentiable (by simp)).differentiableAt]
      unfold dyC; push_cast; ring
    have hB : magB (fieldAddSmul U W t) z = magB U z + t * magB W z := by
      unfold magB fieldAddSmul
      rw [dx_add_smul (hU.2.2.differentiable (by simp)).differentiableAt (hW.2.2.differentiable (by simp)).differentiableAt,
          dy_add_smul (hU.2.1.differentiable (by simp)).differentiableAt (hW.2.1.differentiable (by simp)).differentiableAt]
      ring
    have hN : 1 - ‖(fieldAddSmul U W t).1 z‖ ^ 2 =
        (1 - ‖U.1 z‖ ^ 2) - 2 * t * (U.1 z * starRingEnd ℂ (W.1 z)).re - t ^ 2 * ‖W.1 z‖ ^ 2 := by
      change 1 - ‖U.1 z + (t : ℂ) * W.1 z‖ ^ 2 = _
      rw [norm_sq_add_mul_re]; ring
    have hnsq : ∀ (a b c : ℂ), ‖a + (t : ℂ) * b + (t ^ 2 : ℝ) * c‖ ^ 2 =
        ‖a‖ ^ 2 + 2 * t * (a * starRingEnd ℂ b).re +
        t ^ 2 * (‖b‖ ^ 2 + 2 * (a * starRingEnd ℂ c).re) +
        t ^ 3 * (2 * (b * starRingEnd ℂ c).re) + t ^ 4 * ‖c‖ ^ 2 := fun a b c => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    unfold glG; rw [hX, hY, hB, hN, hnsq, hnsq]
    unfold c0 c1 c2 c3 c4 glG firstVarIntegrand
    ring
  have hc0_c : Continuous c0 :=
    ((((hc_covX.norm.pow 2).add (hc_covY.norm.pow 2)).add ((hc_BU.sub continuous_const).pow 2)).add
      ((continuous_const.mul ((continuous_const.sub (hU.1.continuous.norm.pow 2)).pow 2)).div_const 4)).div_const 2
  have hc1_c : Continuous c1 :=
    ((((Complex.continuous_re.comp (hc_covX.mul (Complex.continuous_conj.comp hc_dX))).add
      (Complex.continuous_re.comp (hc_covY.mul (Complex.continuous_conj.comp hc_dY)))).add
      ((hc_BU.sub continuous_const).mul hc_BW)).add
      ((continuous_const.mul ((hU.1.continuous.norm.pow 2).sub continuous_const)).mul
        (Complex.continuous_re.comp (hU.1.continuous.mul (Complex.continuous_conj.comp hW.1.continuous)))))
  have hc2_c : Continuous c2 :=
    ((((((hc_dX.norm.pow 2).add (continuous_const.mul (Complex.continuous_re.comp (hc_covX.mul (Complex.continuous_conj.comp hc_pX))))).add
      (hc_dY.norm.pow 2)).add (continuous_const.mul (Complex.continuous_re.comp (hc_covY.mul (Complex.continuous_conj.comp hc_pY))))).add
      (hc_BW.pow 2)).add
      (continuous_const.mul ((continuous_const.mul ((Complex.continuous_re.comp (hU.1.continuous.mul (Complex.continuous_conj.comp hW.1.continuous))).pow 2)).add
        ((continuous_const.mul ((hU.1.continuous.norm.pow 2).sub continuous_const)).mul (hW.1.continuous.norm.pow 2))))).div_const 2
  have hc3_c : Continuous c3 :=
    (((continuous_const.mul (Complex.continuous_re.comp (hc_dX.mul (Complex.continuous_conj.comp hc_pX)))).add
      (continuous_const.mul (Complex.continuous_re.comp (hc_dY.mul (Complex.continuous_conj.comp hc_pY))))).add
      (continuous_const.mul ((continuous_const.mul (Complex.continuous_re.comp (hU.1.continuous.mul (Complex.continuous_conj.comp hW.1.continuous)))).mul (hW.1.continuous.norm.pow 2)))).div_const 2
  have hc4_c : Continuous c4 :=
    (((hc_pX.norm.pow 2).add (hc_pY.norm.pow 2)).add (continuous_const.mul (hW.1.continuous.norm.pow 4))).div_const 2
  set I0 := ∫ z in unitDisk, c0 z; set I1 := ∫ z in unitDisk, c1 z
  set I2 := ∫ z in unitDisk, c2 z; set I3 := ∫ z in unitDisk, c3 z
  set I4 := ∫ z in unitDisk, c4 z
  have hpoly : ∀ t : ℝ, I0 ≤ I0 + t * I1 + t ^ 2 * I2 + t ^ 3 * I3 + t ^ 4 * I4 := fun t => by
    have hle := hmin.2 (fieldAddSmul U W t) (okF_add_smul hU hW t)
    unfold glE at hle
    have h0 : ∫ z in unitDisk, glG K h U z = I0 := rfl
    have ht : ∫ z in unitDisk, glG K h (fieldAddSmul U W t) z =
        I0 + t * I1 + t ^ 2 * I2 + t ^ 3 * I3 + t ^ 4 * I4 := by
      have hcongr : ∫ z in unitDisk, glG K h (fieldAddSmul U W t) z =
          ∫ z in unitDisk, (c0 z + t * c1 z + t ^ 2 * c2 z + t ^ 3 * c3 z + t ^ 4 * c4 z) :=
        setIntegral_congr_fun unitDisk_isOpen.measurableSet fun z _ => hexp t z
      have hi0 : IntegrableOn c0 unitDisk volume := hint_c hc0_c
      have hi1 : IntegrableOn (fun z => t * c1 z) unitDisk volume := (hint_c hc1_c).const_mul t
      have hi2 : IntegrableOn (fun z => t ^ 2 * c2 z) unitDisk volume := (hint_c hc2_c).const_mul (t ^ 2)
      have hi3 : IntegrableOn (fun z => t ^ 3 * c3 z) unitDisk volume := (hint_c hc3_c).const_mul (t ^ 3)
      have hi4 : IntegrableOn (fun z => t ^ 4 * c4 z) unitDisk volume := (hint_c hc4_c).const_mul (t ^ 4)
      have hi01 : IntegrableOn (fun z => c0 z + t * c1 z) unitDisk volume := hi0.add hi1
      have hi012 : IntegrableOn (fun z => c0 z + t * c1 z + t ^ 2 * c2 z) unitDisk volume := hi01.add hi2
      have hi0123 : IntegrableOn (fun z => c0 z + t * c1 z + t ^ 2 * c2 z + t ^ 3 * c3 z) unitDisk volume := hi012.add hi3
      rw [hcongr, integral_add hi0123 hi4, integral_add hi012 hi3, integral_add hi01 hi2, integral_add hi0 hi1,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    linarith
  have hd : HasDerivAt (fun t : ℝ => I0 + t * I1 + t ^ 2 * I2 + t ^ 3 * I3 + t ^ 4 * I4) I1 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) I0).add ((hasDerivAt_id (0 : ℝ)).mul_const I1)
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const I2
    have h3 := (hasDerivAt_pow 3 (0 : ℝ)).mul_const I3
    have h4 := (hasDerivAt_pow 4 (0 : ℝ)).mul_const I4
    exact (((h1.add h2).add h3).add h4).congr_deriv (by simp)
  have hmin0 : IsLocalMin (fun t : ℝ => I0 + t * I1 + t ^ 2 * I2 + t ^ 3 * I3 + t ^ 4 * I4) 0 :=
    Filter.Eventually.of_forall fun t => by simpa using hpoly t
  exact hmin0.hasDerivAt_eq_zero hd

/-- First variation vanishes for every compactly supported C^1 direction Φ. -/
lemma firstVarG_eq_zero_of_c1 {K h R : ℝ} {U Φ : Field} (hR : 0 ≤ R) (hmin : minimF K h U)
    (hΦ1 : ContDiff ℝ 1 Φ.1) (hΦ2 : ContDiff ℝ 1 Φ.2.1) (hΦ3 : ContDiff ℝ 1 Φ.2.2)
    (hs1 : ∀ z : ℂ, R < ‖z‖ → Φ.1 z = 0)
    (hs2 : ∀ z : ℂ, R < ‖z‖ → Φ.2.1 z = 0)
    (hs3 : ∀ z : ℂ, R < ‖z‖ → Φ.2.2 z = 0) :
    firstVarG K h U Φ = 0 := by
  have hU := hmin.1
  have hfin : volume unitDisk < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) unitDisk_isCompact_closure.measure_lt_top
  have : IsFiniteMeasure (volume.restrict unitDisk) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hbd : ∀ (f : ℂ → ℝ), Continuous f → ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closure unitDisk, |f z| ≤ M := fun f hf => by
    obtain ⟨M, hM⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun z hz => (show |f z| ≤ M by simpa [Real.norm_eq_abs] using hM z hz).trans (le_max_left _ _)⟩
  have hbdC : ∀ (f : ℂ → ℂ), Continuous f → ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closure unitDisk, ‖f z‖ ≤ M := fun f hf => by
    obtain ⟨M, hM⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  have hc_dx : ∀ {f : ℂ → ℝ}, ContDiff ℝ 1 f → Continuous (dx f) := fun {f} hf => by
    rw [show dx f = fun z => (fderiv ℝ f z) 1 from funext fun z =>
      dx_eq_fderiv ((hf.differentiable (by norm_num)).differentiableAt)]
    exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc_dy : ∀ {f : ℂ → ℝ}, ContDiff ℝ 1 f → Continuous (dy f) := fun {f} hf => by
    rw [show dy f = fun z => (fderiv ℝ f z) Complex.I from funext fun z =>
      dy_eq_fderiv ((hf.differentiable (by norm_num)).differentiableAt)]
    exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc_dxC : ∀ {f : ℂ → ℂ}, ContDiff ℝ 1 f → Continuous (dxC f) := fun {f} hf => by
    rw [show dxC f = fun z => (fderiv ℝ f z) 1 from funext fun z =>
      dxC_eq_fderiv ((hf.differentiable (by norm_num)).differentiableAt)]
    exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc_dyC : ∀ {f : ℂ → ℂ}, ContDiff ℝ 1 f → Continuous (dyC f) := fun {f} hf => by
    rw [show dyC f = fun z => (fderiv ℝ f z) Complex.I from funext fun z =>
      dyC_eq_fderiv ((hf.differentiable (by norm_num)).differentiableAt)]
    exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hre_cd : ContDiff ℝ 1 (fun z => (Φ.1 z).re) := Complex.reCLM.contDiff.comp hΦ1
  have him_cd : ContDiff ℝ 1 (fun z => (Φ.1 z).im) := Complex.imCLM.contDiff.comp hΦ1
  have hre_supp : ∀ z : ℂ, R < ‖z‖ → (Φ.1 z).re = 0 := fun z hz => by simp [hs1 z hz]
  have him_supp : ∀ z : ℂ, R < ‖z‖ → (Φ.1 z).im = 0 := fun z hz => by simp [hs1 z hz]
  have hcx_c : Continuous (covX U) :=
    (hc_dxC (hU.1.of_le (by simp))).sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.1.continuous)).mul hU.1.continuous)
  have hcy_c : Continuous (covY U) :=
    (hc_dyC (hU.1.of_le (by simp))).sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.2.continuous)).mul hU.1.continuous)
  have hB_c : Continuous (fun z => magB U z - h) :=
    ((hc_dx (hU.2.2.of_le (by simp))).sub (hc_dy (hU.2.1.of_le (by simp)))).sub continuous_const
  have hP_c : Continuous (fun z => ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul ((hU.1.continuous.norm.pow 2).sub continuous_const))).mul hU.1.continuous
  obtain ⟨MX, _, hMX⟩ := hbdC _ hcx_c
  obtain ⟨MY, _, hMY⟩ := hbdC _ hcy_c
  obtain ⟨MU, _, hMU⟩ := hbdC _ hU.1.continuous
  obtain ⟨MA1, _, hMA1⟩ := hbd _ hU.2.1.continuous
  obtain ⟨MA2, _, hMA2⟩ := hbd _ hU.2.2.continuous
  obtain ⟨MB, _, hMB⟩ := hbd _ hB_c
  obtain ⟨MP, _, hMP⟩ := hbdC _ hP_c
  set B0 : ℝ := 1 + MX + MY + MU + MA1 + MA2 + MB + MP
  have hB0_pos : 0 < B0 := by positivity
  have hsmall : ∀ η : ℝ, 0 < η → |firstVarG K h U Φ| ≤ η * volume.real unitDisk := fun η hη => by
    set δ : ℝ := η / (20 * B0 ^ 2)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨ε₁, hε₁, ha₁⟩ := gaussMollify_c1_approx hR hδ_pos hre_cd hre_supp
    obtain ⟨ε₂, hε₂, ha₂⟩ := gaussMollify_c1_approx hR hδ_pos him_cd him_supp
    obtain ⟨ε₃, hε₃, ha₃⟩ := gaussMollify_c1_approx hR hδ_pos hΦ2 hs2
    obtain ⟨ε₄, hε₄, ha₄⟩ := gaussMollify_c1_approx hR hδ_pos hΦ3 hs3
    set ε := min (min ε₁ ε₂) (min ε₃ ε₄) / 2
    have hε_pos : 0 < ε := by positivity
    set Φε : Field := (gaussMollifyC ε Φ.1, gaussMollify ε Φ.2.1, gaussMollify ε Φ.2.2)
    have hok : okF Φε :=
      ⟨gaussMollifyC_contDiff_top hε_pos hR hΦ1.continuous hs1,
       gaussMollify_contDiff_top hε_pos hR hΦ2.continuous hs2,
       gaussMollify_contDiff_top hε_pos hR hΦ3.continuous hs3⟩
    have hzero : firstVarG K h U Φε = 0 := firstVarG_eq_zero_of_okF hmin hok
    have hpt : ∀ z ∈ unitDisk, |firstVarIntegrand K h U Φε z - firstVarIntegrand K h U Φ z| ≤ η := fun z hz => by
      have hzc : z ∈ closure unitDisk := subset_closure hz
      have hε_1 : ε < ε₁ := by
        calc ε < min (min ε₁ ε₂) (min ε₃ ε₄) := half_lt_self (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄))
          _ ≤ min ε₁ ε₂ := min_le_left _ _
          _ ≤ ε₁ := min_le_left _ _
      have hε_2 : ε < ε₂ := by
        calc ε < min (min ε₁ ε₂) (min ε₃ ε₄) := half_lt_self (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄))
          _ ≤ min ε₁ ε₂ := min_le_left _ _
          _ ≤ ε₂ := min_le_right _ _
      have hε_3 : ε < ε₃ := by
        calc ε < min (min ε₁ ε₂) (min ε₃ ε₄) := half_lt_self (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄))
          _ ≤ min ε₃ ε₄ := min_le_right _ _
          _ ≤ ε₃ := min_le_left _ _
      have hε_4 : ε < ε₄ := by
        calc ε < min (min ε₁ ε₂) (min ε₃ ε₄) := half_lt_self (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄))
          _ ≤ min ε₃ ε₄ := min_le_right _ _
          _ ≤ ε₄ := min_le_right _ _
      have ⟨h1r, h1rx, h1ry⟩ := ha₁ ε hε_pos hε_1 z
      have ⟨h1i, h1ix, h1iy⟩ := ha₂ ε hε_pos hε_2 z
      have ⟨h2, _, h2y⟩ := ha₃ ε hε_pos hε_3 z
      have ⟨h3, h3x, _⟩ := ha₄ ε hε_pos hε_4 z
      have hd_m1 : ‖Φε.1 z - Φ.1 z‖ ≤ 2 * δ := by
        have : Φε.1 z - Φ.1 z = ((gaussMollify ε (fun w => (Φ.1 w).re) z - (Φ.1 z).re : ℝ) : ℂ) +
            Complex.I * ((gaussMollify ε (fun w => (Φ.1 w).im) z - (Φ.1 z).im : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [Φε, gaussMollifyC]
        rw [this]
        have := norm_add_le ((gaussMollify ε (fun w => (Φ.1 w).re) z - (Φ.1 z).re : ℝ) : ℂ)
          (Complex.I * ((gaussMollify ε (fun w => (Φ.1 w).im) z - (Φ.1 z).im : ℝ) : ℂ))
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
        linarith
      have hdx_m1 : ‖dxC Φε.1 z - dxC Φ.1 z‖ ≤ 2 * δ := by
        have hdr := (gaussMollify_contDiff_top hε_pos hR hre_cd.continuous hre_supp).differentiable (by simp) |>.differentiableAt (x := z)
        have hdi := (gaussMollify_contDiff_top hε_pos hR him_cd.continuous him_supp).differentiable (by simp) |>.differentiableAt (x := z)
        have heq1 : dxC Φε.1 z = (dx (gaussMollify ε (fun w => (Φ.1 w).re)) z : ℂ) +
            Complex.I * (dx (gaussMollify ε (fun w => (Φ.1 w).im)) z : ℂ) := by
          have hdε := (hok.1.differentiable (by simp)).differentiableAt (x := z)
          apply Complex.ext
          · rw [dxC_re hdε]; simp [Φε, gaussMollifyC]
          · rw [dxC_im hdε]; simp [Φε, gaussMollifyC]
        have heq2 : dxC Φ.1 z = (dx (fun w => (Φ.1 w).re) z : ℂ) +
            Complex.I * (dx (fun w => (Φ.1 w).im) z : ℂ) := by
          have hdΦ := (hΦ1.differentiable (by norm_num)).differentiableAt (x := z)
          apply Complex.ext <;> simp [dxC_re hdΦ, dxC_im hdΦ]
        rw [heq1, heq2]
        have hsub : ((dx (gaussMollify ε (fun w => (Φ.1 w).re)) z : ℂ) + Complex.I * (dx (gaussMollify ε (fun w => (Φ.1 w).im)) z : ℂ)) -
            ((dx (fun w => (Φ.1 w).re) z : ℂ) + Complex.I * (dx (fun w => (Φ.1 w).im) z : ℂ)) =
            ((dx (gaussMollify ε (fun w => (Φ.1 w).re)) z - dx (fun w => (Φ.1 w).re) z : ℝ) : ℂ) +
            Complex.I * ((dx (gaussMollify ε (fun w => (Φ.1 w).im)) z - dx (fun w => (Φ.1 w).im) z : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsub]
        have := norm_add_le ((dx (gaussMollify ε (fun w => (Φ.1 w).re)) z - dx (fun w => (Φ.1 w).re) z : ℝ) : ℂ)
          (Complex.I * ((dx (gaussMollify ε (fun w => (Φ.1 w).im)) z - dx (fun w => (Φ.1 w).im) z : ℝ) : ℂ))
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
        linarith
      have hdy_m1 : ‖dyC Φε.1 z - dyC Φ.1 z‖ ≤ 2 * δ := by
        have heq1 : dyC Φε.1 z = (dy (gaussMollify ε (fun w => (Φ.1 w).re)) z : ℂ) +
            Complex.I * (dy (gaussMollify ε (fun w => (Φ.1 w).im)) z : ℂ) := by
          have hdε := (hok.1.differentiable (by simp)).differentiableAt (x := z)
          apply Complex.ext
          · rw [dyC_re hdε]; simp [Φε, gaussMollifyC]
          · rw [dyC_im hdε]; simp [Φε, gaussMollifyC]
        have heq2 : dyC Φ.1 z = (dy (fun w => (Φ.1 w).re) z : ℂ) +
            Complex.I * (dy (fun w => (Φ.1 w).im) z : ℂ) := by
          have hdΦ := (hΦ1.differentiable (by norm_num)).differentiableAt (x := z)
          apply Complex.ext <;> simp [dyC_re hdΦ, dyC_im hdΦ]
        rw [heq1, heq2]
        have hsub : ((dy (gaussMollify ε (fun w => (Φ.1 w).re)) z : ℂ) + Complex.I * (dy (gaussMollify ε (fun w => (Φ.1 w).im)) z : ℂ)) -
            ((dy (fun w => (Φ.1 w).re) z : ℂ) + Complex.I * (dy (fun w => (Φ.1 w).im) z : ℂ)) =
            ((dy (gaussMollify ε (fun w => (Φ.1 w).re)) z - dy (fun w => (Φ.1 w).re) z : ℝ) : ℂ) +
            Complex.I * ((dy (gaussMollify ε (fun w => (Φ.1 w).im)) z - dy (fun w => (Φ.1 w).im) z : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsub]
        have := norm_add_le ((dy (gaussMollify ε (fun w => (Φ.1 w).re)) z - dy (fun w => (Φ.1 w).re) z : ℝ) : ℂ)
          (Complex.I * ((dy (gaussMollify ε (fun w => (Φ.1 w).im)) z - dy (fun w => (Φ.1 w).im) z : ℝ) : ℂ))
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
        linarith
      have hB0_1 : 1 ≤ B0 := by linarith
      have hdX : ‖dCovX U Φε z - dCovX U Φ z‖ ≤ 5 * B0 * δ := by
        unfold dCovX
        have hsub : (dxC Φε.1 z - Complex.I * (U.2.1 z : ℂ) * Φε.1 z - Complex.I * (Φε.2.1 z : ℂ) * U.1 z) -
            (dxC Φ.1 z - Complex.I * (U.2.1 z : ℂ) * Φ.1 z - Complex.I * (Φ.2.1 z : ℂ) * U.1 z) =
            (dxC Φε.1 z - dxC Φ.1 z) - Complex.I * (U.2.1 z : ℂ) * (Φε.1 z - Φ.1 z) -
            Complex.I * ((Φε.2.1 z - Φ.2.1 z : ℝ) : ℂ) * U.1 z := by push_cast; ring
        rw [hsub]
        have ht : ‖(dxC Φε.1 z - dxC Φ.1 z) - Complex.I * (U.2.1 z : ℂ) * (Φε.1 z - Φ.1 z) -
            Complex.I * ((Φε.2.1 z - Φ.2.1 z : ℝ) : ℂ) * U.1 z‖ ≤
            ‖dxC Φε.1 z - dxC Φ.1 z‖ + |U.2.1 z| * ‖Φε.1 z - Φ.1 z‖ + |Φε.2.1 z - Φ.2.1 z| * ‖U.1 z‖ := by
          have h1 := norm_sub_le ((dxC Φε.1 z - dxC Φ.1 z) - Complex.I * (U.2.1 z : ℂ) * (Φε.1 z - Φ.1 z))
            (Complex.I * ((Φε.2.1 z - Φ.2.1 z : ℝ) : ℂ) * U.1 z)
          have h2 := norm_sub_le (dxC Φε.1 z - dxC Φ.1 z) (Complex.I * (U.2.1 z : ℂ) * (Φε.1 z - Φ.1 z))
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1 h2
          linarith
        have hMA1z : |U.2.1 z| ≤ B0 := by linarith [hMA1 z hzc]
        have hMUz : ‖U.1 z‖ ≤ B0 := by linarith [hMU z hzc]
        calc ‖(dxC Φε.1 z - dxC Φ.1 z) - Complex.I * (U.2.1 z : ℂ) * (Φε.1 z - Φ.1 z) -
              Complex.I * ((Φε.2.1 z - Φ.2.1 z : ℝ) : ℂ) * U.1 z‖
            ≤ ‖dxC Φε.1 z - dxC Φ.1 z‖ + |U.2.1 z| * ‖Φε.1 z - Φ.1 z‖ + |Φε.2.1 z - Φ.2.1 z| * ‖U.1 z‖ := ht
          _ ≤ 2 * δ + B0 * (2 * δ) + δ * B0 := by
              gcongr
          _ ≤ 2 * B0 * δ + B0 * (2 * δ) + δ * B0 := by
              have h2d : 2 * δ ≤ 2 * B0 * δ := by
                have := mul_le_mul_of_nonneg_right hB0_1 hδ_pos.le; linarith
              linarith
          _ = 5 * B0 * δ := by ring
      have hdY : ‖dCovY U Φε z - dCovY U Φ z‖ ≤ 5 * B0 * δ := by
        unfold dCovY
        have hsub : (dyC Φε.1 z - Complex.I * (U.2.2 z : ℂ) * Φε.1 z - Complex.I * (Φε.2.2 z : ℂ) * U.1 z) -
            (dyC Φ.1 z - Complex.I * (U.2.2 z : ℂ) * Φ.1 z - Complex.I * (Φ.2.2 z : ℂ) * U.1 z) =
            (dyC Φε.1 z - dyC Φ.1 z) - Complex.I * (U.2.2 z : ℂ) * (Φε.1 z - Φ.1 z) -
            Complex.I * ((Φε.2.2 z - Φ.2.2 z : ℝ) : ℂ) * U.1 z := by push_cast; ring
        rw [hsub]
        have ht : ‖(dyC Φε.1 z - dyC Φ.1 z) - Complex.I * (U.2.2 z : ℂ) * (Φε.1 z - Φ.1 z) -
            Complex.I * ((Φε.2.2 z - Φ.2.2 z : ℝ) : ℂ) * U.1 z‖ ≤
            ‖dyC Φε.1 z - dyC Φ.1 z‖ + |U.2.2 z| * ‖Φε.1 z - Φ.1 z‖ + |Φε.2.2 z - Φ.2.2 z| * ‖U.1 z‖ := by
          have h1 := norm_sub_le ((dyC Φε.1 z - dyC Φ.1 z) - Complex.I * (U.2.2 z : ℂ) * (Φε.1 z - Φ.1 z))
            (Complex.I * ((Φε.2.2 z - Φ.2.2 z : ℝ) : ℂ) * U.1 z)
          have h2 := norm_sub_le (dyC Φε.1 z - dyC Φ.1 z) (Complex.I * (U.2.2 z : ℂ) * (Φε.1 z - Φ.1 z))
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1 h2
          linarith
        have hMA2z : |U.2.2 z| ≤ B0 := by linarith [hMA2 z hzc]
        have hMUz : ‖U.1 z‖ ≤ B0 := by linarith [hMU z hzc]
        calc ‖(dyC Φε.1 z - dyC Φ.1 z) - Complex.I * (U.2.2 z : ℂ) * (Φε.1 z - Φ.1 z) -
              Complex.I * ((Φε.2.2 z - Φ.2.2 z : ℝ) : ℂ) * U.1 z‖
            ≤ ‖dyC Φε.1 z - dyC Φ.1 z‖ + |U.2.2 z| * ‖Φε.1 z - Φ.1 z‖ + |Φε.2.2 z - Φ.2.2 z| * ‖U.1 z‖ := ht
          _ ≤ 2 * δ + B0 * (2 * δ) + δ * B0 := by
              gcongr
          _ ≤ 2 * B0 * δ + B0 * (2 * δ) + δ * B0 := by
              have h2d : 2 * δ ≤ 2 * B0 * δ := by
                have := mul_le_mul_of_nonneg_right hB0_1 hδ_pos.le; linarith
              linarith
          _ = 5 * B0 * δ := by ring
      have hdB : |magB Φε z - magB Φ z| ≤ 2 * δ := by
        unfold magB
        rw [show (dx Φε.2.2 z - dy Φε.2.1 z) - (dx Φ.2.2 z - dy Φ.2.1 z) =
          (dx Φε.2.2 z - dx Φ.2.2 z) - (dy Φε.2.1 z - dy Φ.2.1 z) by ring]
        exact (abs_sub _ _).trans (by linarith)
      have hre_le : ∀ a b : ℂ, |(a * starRingEnd ℂ b).re| ≤ ‖a‖ * ‖b‖ := fun a b =>
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
      have hre_sub : ∀ a b c : ℂ, (a * starRingEnd ℂ b).re - (a * starRingEnd ℂ c).re =
          (a * starRingEnd ℂ (b - c)).re := fun a b c => by
        rw [map_sub, mul_sub, Complex.sub_re]
      have ht1 : |(covX U z * starRingEnd ℂ (dCovX U Φε z)).re - (covX U z * starRingEnd ℂ (dCovX U Φ z)).re| ≤
          5 * B0 ^ 2 * δ := by
        rw [hre_sub]
        refine (hre_le _ _).trans ?_
        have h1 : ‖covX U z‖ ≤ B0 := by linarith [hMX z hzc]
        calc ‖covX U z‖ * ‖dCovX U Φε z - dCovX U Φ z‖
            ≤ B0 * (5 * B0 * δ) := mul_le_mul h1 hdX (norm_nonneg _) hB0_pos.le
          _ = 5 * B0 ^ 2 * δ := by ring
      have ht2 : |(covY U z * starRingEnd ℂ (dCovY U Φε z)).re - (covY U z * starRingEnd ℂ (dCovY U Φ z)).re| ≤
          5 * B0 ^ 2 * δ := by
        rw [hre_sub]
        refine (hre_le _ _).trans ?_
        have h1 : ‖covY U z‖ ≤ B0 := by linarith [hMY z hzc]
        calc ‖covY U z‖ * ‖dCovY U Φε z - dCovY U Φ z‖
            ≤ B0 * (5 * B0 * δ) := mul_le_mul h1 hdY (norm_nonneg _) hB0_pos.le
          _ = 5 * B0 ^ 2 * δ := by ring
      have ht3 : |(magB U z - h) * magB Φε z - (magB U z - h) * magB Φ z| ≤ 2 * B0 ^ 2 * δ := by
        rw [← mul_sub, abs_mul]
        have h1 : |magB U z - h| ≤ B0 := by linarith [hMB z hzc]
        have h2 : 2 * δ ≤ 2 * B0 * δ := by
          have := mul_le_mul_of_nonneg_right hB0_1 hδ_pos.le; linarith
        calc |magB U z - h| * |magB Φε z - magB Φ z|
            ≤ B0 * (2 * δ) := mul_le_mul h1 hdB (abs_nonneg _) hB0_pos.le
          _ ≤ B0 * (2 * B0 * δ) := mul_le_mul_of_nonneg_left h2 hB0_pos.le
          _ = 2 * B0 ^ 2 * δ := by ring
      have ht4 : |K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * (U.1 z * starRingEnd ℂ (Φε.1 z)).re -
          K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * (U.1 z * starRingEnd ℂ (Φ.1 z)).re| ≤ 2 * B0 ^ 2 * δ := by
        set P : ℂ := ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * U.1 z
        have heq : ∀ w : ℂ, K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * (U.1 z * starRingEnd ℂ w).re =
            (P * starRingEnd ℂ w).re := fun w => by
          rw [show P * starRingEnd ℂ w = ((K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) : ℝ) : ℂ) * (U.1 z * starRingEnd ℂ w) by
            simp only [P, mul_assoc], Complex.re_ofReal_mul]
        rw [heq, heq, hre_sub]
        refine (hre_le _ _).trans ?_
        have h1 : ‖P‖ ≤ B0 := by linarith [hMP z hzc]
        have h2 : 2 * δ ≤ 2 * B0 * δ := by
          have := mul_le_mul_of_nonneg_right hB0_1 hδ_pos.le; linarith
        calc ‖P‖ * ‖Φε.1 z - Φ.1 z‖
            ≤ B0 * (2 * δ) := mul_le_mul h1 hd_m1 (norm_nonneg _) hB0_pos.le
          _ ≤ B0 * (2 * B0 * δ) := mul_le_mul_of_nonneg_left h2 hB0_pos.le
          _ = 2 * B0 ^ 2 * δ := by ring
      unfold firstVarIntegrand
      have htot : ∀ a b c d : ℝ, |((a + b) + c) + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
        linarith [abs_add_le ((a + b) + c) d, abs_add_le (a + b) c, abs_add_le a b]
      have hrew : (covX U z * starRingEnd ℂ (dCovX U Φε z)).re +
          (covY U z * starRingEnd ℂ (dCovY U Φε z)).re + (magB U z - h) * magB Φε z +
          K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * (U.1 z * starRingEnd ℂ (Φε.1 z)).re -
          ((covX U z * starRingEnd ℂ (dCovX U Φ z)).re +
           (covY U z * starRingEnd ℂ (dCovY U Φ z)).re + (magB U z - h) * magB Φ z +
           K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * (U.1 z * starRingEnd ℂ (Φ.1 z)).re) =
          (((covX U z * starRingEnd ℂ (dCovX U Φε z)).re - (covX U z * starRingEnd ℂ (dCovX U Φ z)).re) +
           ((covY U z * starRingEnd ℂ (dCovY U Φε z)).re - (covY U z * starRingEnd ℂ (dCovY U Φ z)).re)) +
          ((magB U z - h) * magB Φε z - (magB U z - h) * magB Φ z) +
          (K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * (U.1 z * starRingEnd ℂ (Φε.1 z)).re -
           K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * (U.1 z * starRingEnd ℂ (Φ.1 z)).re) := by ring
      rw [hrew]
      have hcancel : 14 * B0 ^ 2 * δ ≤ η := by
        have h1 : 14 * B0 ^ 2 * δ ≤ 20 * B0 ^ 2 * δ := by
          have := mul_le_mul_of_nonneg_right (sq_nonneg B0) hδ_pos.le; linarith
        have h2 : 20 * B0 ^ 2 * δ = η := by unfold δ; field_simp
        linarith
      linarith [htot ((covX U z * starRingEnd ℂ (dCovX U Φε z)).re - (covX U z * starRingEnd ℂ (dCovX U Φ z)).re)
        ((covY U z * starRingEnd ℂ (dCovY U Φε z)).re - (covY U z * starRingEnd ℂ (dCovY U Φ z)).re)
        ((magB U z - h) * magB Φε z - (magB U z - h) * magB Φ z)
        (K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * (U.1 z * starRingEnd ℂ (Φε.1 z)).re -
         K ^ 2 / 2 * (‖U.1 z‖ ^ 2 - 1) * (U.1 z * starRingEnd ℂ (Φ.1 z)).re), ht1, ht2, ht3, ht4, hcancel]
    have hc_int : ∀ (Ψ : Field), ContDiff ℝ 1 Ψ.1 → ContDiff ℝ 1 Ψ.2.1 → ContDiff ℝ 1 Ψ.2.2 →
        IntegrableOn (firstVarIntegrand K h U Ψ) unitDisk volume := fun Ψ h1 h2 h3 => by
      have hc : Continuous (firstVarIntegrand K h U Ψ) := by
        unfold firstVarIntegrand dCovX dCovY magB
        have hdxΨ : Continuous (dxC Ψ.1) := hc_dxC h1
        have hdyΨ : Continuous (dyC Ψ.1) := hc_dyC h1
        exact (((Complex.continuous_re.comp (hcx_c.mul (Complex.continuous_conj.comp
          ((hdxΨ.sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.1.continuous)).mul h1.continuous)).sub
           ((continuous_const.mul (Complex.continuous_ofReal.comp h2.continuous)).mul hU.1.continuous))))).add
          (Complex.continuous_re.comp (hcy_c.mul (Complex.continuous_conj.comp
          ((hdyΨ.sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.2.continuous)).mul h1.continuous)).sub
           ((continuous_const.mul (Complex.continuous_ofReal.comp h3.continuous)).mul hU.1.continuous)))))).add
          (hB_c.mul ((hc_dx h3).sub (hc_dy h2)))).add
          ((continuous_const.mul ((hU.1.continuous.norm.pow 2).sub continuous_const)).mul
            (Complex.continuous_re.comp (hU.1.continuous.mul (Complex.continuous_conj.comp h1.continuous))))
      exact (hc.continuousOn.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
    have hint_ε : IntegrableOn (firstVarIntegrand K h U Φε) unitDisk volume :=
      hc_int Φε (hok.1.of_le (by simp)) (hok.2.1.of_le (by simp)) (hok.2.2.of_le (by simp))
    have hint_Φ : IntegrableOn (firstVarIntegrand K h U Φ) unitDisk volume :=
      hc_int Φ hΦ1 hΦ2 hΦ3
    have hdiff_eq : firstVarG K h U Φε - firstVarG K h U Φ =
        ∫ z in unitDisk, (firstVarIntegrand K h U Φε z - firstVarIntegrand K h U Φ z) :=
      (integral_sub hint_ε hint_Φ).symm
    rw [show |firstVarG K h U Φ| = |firstVarG K h U Φε - firstVarG K h U Φ| by rw [hzero, zero_sub, abs_neg], hdiff_eq]
    calc |∫ z in unitDisk, (firstVarIntegrand K h U Φε z - firstVarIntegrand K h U Φ z)|
        ≤ ∫ z in unitDisk, |firstVarIntegrand K h U Φε z - firstVarIntegrand K h U Φ z| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun z : ℂ => firstVarIntegrand K h U Φε z - firstVarIntegrand K h U Φ z)
      _ ≤ ∫ _ in unitDisk, η :=
            setIntegral_mono_on (hint_ε.sub hint_Φ).norm (integrable_const η) unitDisk_isOpen.measurableSet hpt
      _ = η * volume.real unitDisk := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  by_contra hne
  have hpos : 0 < |firstVarG K h U Φ| := abs_pos.2 hne
  have hpos_v : 0 < volume.real unitDisk := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (unitDisk_isOpen.measure_pos volume ⟨0, mem_ball_self (by norm_num)⟩).ne'
      hfin.ne
  have := hsmall (|firstVarG K h U Φ| / (2 * volume.real unitDisk)) (by positivity)
  have hcancel : |firstVarG K h U Φ| / (2 * volume.real unitDisk) * volume.real unitDisk = |firstVarG K h U Φ| / 2 := by
    field_simp [hpos_v.ne']
  linarith

/-- C^1 positive-part square function η(s) = max(0, s - 1)^2. -/
noncomputable def excessSq (s : ℝ) : ℝ :=
  if s ≤ 1 then 0 else (s - 1) ^ 2

lemma excessSq_hasDerivAt (s : ℝ) :
    HasDerivAt excessSq (if s ≤ 1 then 0 else 2 * (s - 1)) s := by
  by_cases h1 : s < 1
  · rw [ite_eq_left h1.le]
    exact (hasDerivAt_const s 0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds h1) fun t ht => ite_eq_left (le_of_lt ht))
  · by_cases h2 : 1 < s
    · rw [ite_eq_right (by linarith)]
      have hd : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (s - 1)) s :=
        (((hasDerivAt_id s).sub (hasDerivAt_const s 1)).pow 2).congr_deriv (by simp)
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds h2) fun t ht => by
          have ht1 : 1 < t := ht; unfold excessSq; exact ite_eq_right (by linarith))
    · have hs : s = 1 := by linarith
      subst hs; rw [ite_eq_left (le_refl 1)]
      refine hasDerivAt_iff_tendsto_slope.2 ?_
      have hbd : ∀ t : ℝ, |slope excessSq 1 t| ≤ |t - 1| := fun t => by
        unfold slope excessSq; simp only [le_refl, ↓reduceIte, sub_zero, smul_eq_mul, vsub_eq_sub]
        split_ifs with ht
        · simp
        · rw [abs_mul, abs_inv, abs_pow]
          have hp : 0 < t - 1 := by linarith
          rw [abs_of_pos hp]; field_simp [hp.ne']; linarith
      exact squeeze_zero_norm hbd (by
        have hc : Continuous (fun t : ℝ => |t - 1|) := (continuous_id.sub continuous_const).abs
        have ht : Tendsto (fun t : ℝ => |t - 1|) (𝓝 (1 : ℝ)) (𝓝 0) := by
          simpa using hc.continuousAt.tendsto (x := (1 : ℝ))
        exact ht.mono_left nhdsWithin_le_nhds)

lemma excessSq_contDiff : ContDiff ℝ 1 excessSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (excessSq_hasDerivAt s).differentiableAt, ?_⟩
  rw [show deriv excessSq = fun s => if s ≤ 1 then 0 else 2 * (s - 1) from
    funext fun s => (excessSq_hasDerivAt s).deriv]
  exact Continuous.if_le continuous_const (continuous_const.mul (continuous_id.sub continuous_const))
    continuous_id continuous_const fun s hs => by subst hs; ring

private lemma dx_comp_real {f : ℂ → ℝ} {φ : ℝ → ℝ} {φ' : ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hφ : HasDerivAt φ φ' (f z)) :
    dx (fun w => φ (f w)) z = φ' * dx f z := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + (t : ℂ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z).differentiableAt
  have hf0 : DifferentiableAt ℝ f (z + ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, add_zero]; exact hf
  have h1 : HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (dx f z) 0 :=
    (hf0.comp (0 : ℝ) hlin).hasDerivAt
  have h2 : HasDerivAt φ φ' (f (z + ((0 : ℝ) : ℂ))) := by
    rw [Complex.ofReal_zero, add_zero]; exact hφ
  exact (HasDerivAt.comp (h := fun t : ℝ => f (z + (t : ℂ))) (0 : ℝ) h2 h1).deriv

private lemma dy_comp_real {f : ℂ → ℝ} {φ : ℝ → ℝ} {φ' : ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hφ : HasDerivAt φ φ' (f z)) :
    dy (fun w => φ (f w)) z = φ' * dy f z := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z).differentiableAt
  have hf0 : DifferentiableAt ℝ f (z + Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hf
  have h1 : HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (dy f z) 0 :=
    (hf0.comp (0 : ℝ) hlin).hasDerivAt
  have h2 : HasDerivAt φ φ' (f (z + Complex.I * ((0 : ℝ) : ℂ))) := by
    rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hφ
  exact (HasDerivAt.comp (h := fun t : ℝ => f (z + Complex.I * (t : ℂ))) (0 : ℝ) h2 h1).deriv

/-- Every minimizer U satisfies ‖U.1 z‖ ≤ 1 on closure unitDisk when K ≠ 0. -/
lemma minim_norm_le_one {K h : ℝ} (hK : K ≠ 0) {U : Field} (hmin : minimF K h U) :
    ∀ z ∈ closure unitDisk, ‖U.1 z‖ ≤ 1 := by
  have hU := hmin.1
  set s : ℂ → ℝ := fun z => ‖U.1 z‖ ^ 2
  have hs_cd : ContDiff ℝ ⊤ s := by
    have heq : s = fun z => (U.1 z).re ^ 2 + (U.1 z).im ^ 2 := funext fun z => norm_sq_eq_re_im (U.1 z)
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp hU.1).pow 2).add ((Complex.imCLM.contDiff.comp hU.1).pow 2)
  set r : ℂ → ℝ := fun z => cutR (z.re ^ 2 + z.im ^ 2) * excessSq (s z)
  have hr_cd : ContDiff ℝ 1 r :=
    (cutR_contDiff.comp ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).mul
      (excessSq_contDiff.comp (hs_cd.of_le (by simp)))
  set Φ : Field := (fun z => -((r z : ℝ) : ℂ) * U.1 z, fun _ => 0, fun _ => 0)
  have hΦ1_cd : ContDiff ℝ 1 Φ.1 :=
    (Complex.ofRealCLM.contDiff.comp hr_cd).neg.mul (hU.1.of_le (by simp))
  have hΦ1_supp : ∀ z : ℂ, 2 < ‖z‖ → Φ.1 z = 0 := fun z hz => by
    have : cutR (z.re ^ 2 + z.im ^ 2) = 0 := by
      rw [← norm_sq_eq_re_im]; exact cutR_eq_zero (by nlinarith [norm_nonneg z])
    simp [Φ, r, this]
  have hzero : firstVarG K h U Φ = 0 :=
    firstVarG_eq_zero_of_c1 (by norm_num : (0 : ℝ) ≤ 2) hmin hΦ1_cd contDiff_const contDiff_const
      hΦ1_supp (fun _ _ => rfl) (fun _ _ => rfl)
  set η' : ℝ → ℝ := fun x => if x ≤ 1 then 0 else 2 * (x - 1)
  have hcov_re_x : ∀ z : ℂ, (covX U z * starRingEnd ℂ (U.1 z)).re = (1 / 2 : ℝ) * dx s z := fun z => by
    have hd := (hU.1.differentiable (by simp)).differentiableAt (x := z)
    have hre_d : DifferentiableAt ℝ (fun w => (U.1 w).re) z := Complex.reCLM.differentiableAt.comp z hd
    have him_d : DifferentiableAt ℝ (fun w => (U.1 w).im) z := Complex.imCLM.differentiableAt.comp z hd
    have hds : dx s z = 2 * (U.1 z).re * dx (fun w => (U.1 w).re) z + 2 * (U.1 z).im * dx (fun w => (U.1 w).im) z := by
      have h1 : dx (fun w => (U.1 w).re * (U.1 w).re + (U.1 w).im * (U.1 w).im) z =
          dx (fun w => (U.1 w).re * (U.1 w).re) z + dx (fun w => (U.1 w).im * (U.1 w).im) z :=
        dx_add (hre_d.mul hre_d) (him_d.mul him_d)
      rw [show s = fun w => (U.1 w).re * (U.1 w).re + (U.1 w).im * (U.1 w).im from
            funext fun w => by show ‖U.1 w‖ ^ 2 = _; rw [norm_sq_eq_re_im, sq, sq],
          h1, dx_mul hre_d hre_d, dx_mul him_d him_d]; ring
    rw [hds]; unfold covX
    have hcx : deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 = dxC U.1 z := rfl
    rw [hcx]; simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, dxC_re hd, dxC_im hd]
    ring
  have hcov_re_y : ∀ z : ℂ, (covY U z * starRingEnd ℂ (U.1 z)).re = (1 / 2 : ℝ) * dy s z := fun z => by
    have hd := (hU.1.differentiable (by simp)).differentiableAt (x := z)
    have hre_d : DifferentiableAt ℝ (fun w => (U.1 w).re) z := Complex.reCLM.differentiableAt.comp z hd
    have him_d : DifferentiableAt ℝ (fun w => (U.1 w).im) z := Complex.imCLM.differentiableAt.comp z hd
    have hds : dy s z = 2 * (U.1 z).re * dy (fun w => (U.1 w).re) z + 2 * (U.1 z).im * dy (fun w => (U.1 w).im) z := by
      have h1 : dy (fun w => (U.1 w).re * (U.1 w).re + (U.1 w).im * (U.1 w).im) z =
          dy (fun w => (U.1 w).re * (U.1 w).re) z + dy (fun w => (U.1 w).im * (U.1 w).im) z :=
        dy_add (hre_d.mul hre_d) (him_d.mul him_d)
      rw [show s = fun w => (U.1 w).re * (U.1 w).re + (U.1 w).im * (U.1 w).im from
            funext fun w => by show ‖U.1 w‖ ^ 2 = _; rw [norm_sq_eq_re_im, sq, sq],
          h1, dy_mul hre_d hre_d, dy_mul him_d him_d]; ring
    rw [hds]; unfold covY
    have hcy : deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 = dyC U.1 z := rfl
    rw [hcy]; simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, dyC_re hd, dyC_im hd]
    ring
  set G : ℂ → ℝ := fun z =>
    excessSq (s z) * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) +
    (1 / 2 : ℝ) * η' (s z) * (dx s z ^ 2 + dy s z ^ 2) +
    K ^ 2 / 2 * excessSq (s z) * (s z - 1) * s z
  have hG_eq : ∀ z ∈ unitDisk, -firstVarIntegrand K h U Φ z = G z := fun z hz => by
    have hr_ev : r =ᶠ[𝓝 z] fun w => excessSq (s w) := by
      filter_upwards [unitDisk_isOpen.mem_nhds hz] with w hw
      have h1 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
        rw [← norm_sq_eq_re_im]
        have : ‖w‖ < 1 := by simpa [unitDisk, mem_ball_zero_iff] using hw
        nlinarith [norm_nonneg w]
      simp [r, cutR_eq_one h1]
    have hdr_x : dx r z = η' (s z) * dx s z := by
      have heq : dx r z = dx (fun w => excessSq (s w)) z := by
        unfold dx; refine Filter.EventuallyEq.deriv_eq ?_
        have hc : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_add z
        exact hc.eventually hr_ev
      rw [heq]; exact dx_comp_real ((hs_cd.differentiable (by simp)).differentiableAt) (excessSq_hasDerivAt (s z))
    have hdr_y : dy r z = η' (s z) * dy s z := by
      have heq : dy r z = dy (fun w => excessSq (s w)) z := by
        unfold dy; refine Filter.EventuallyEq.deriv_eq ?_
        have hc : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
          simpa using ((Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).const_mul Complex.I).const_add z
        exact hc.eventually hr_ev
      rw [heq]; exact dy_comp_real ((hs_cd.differentiable (by simp)).differentiableAt) (excessSq_hasDerivAt (s z))
    have hrz : r z = excessSq (s z) := hr_ev.eq_of_nhds
    have hdx_Φ : dCovX U Φ z = -(dx r z : ℂ) * U.1 z - (r z : ℂ) * covX U z := by
      unfold dCovX covX; dsimp only [Φ]
      have hr_d := (hr_cd.differentiable (by norm_num)).differentiableAt (x := z)
      have hneg_d : DifferentiableAt ℝ (fun w => -r w) z := hr_d.neg
      have hneg_x : dx (fun w => -r w) z = -dx r z := by simpa using dx_comp_real hr_d (hasDerivAt_neg (r z))
      rw [show (fun w => -((r w : ℝ) : ℂ) * U.1 w) = fun w => ((-r w : ℝ) : ℂ) * U.1 w by funext w; push_cast; ring,
          dxC_mul_real (r := fun w => -r w) hneg_d ((hU.1.differentiable (by simp)).differentiableAt), hneg_x]
      unfold dxC; push_cast; ring
    have hdy_Φ : dCovY U Φ z = -(dy r z : ℂ) * U.1 z - (r z : ℂ) * covY U z := by
      unfold dCovY covY; dsimp only [Φ]
      have hr_d := (hr_cd.differentiable (by norm_num)).differentiableAt (x := z)
      have hneg_d : DifferentiableAt ℝ (fun w => -r w) z := hr_d.neg
      have hneg_y : dy (fun w => -r w) z = -dy r z := by simpa using dy_comp_real hr_d (hasDerivAt_neg (r z))
      rw [show (fun w => -((r w : ℝ) : ℂ) * U.1 w) = fun w => ((-r w : ℝ) : ℂ) * U.1 w by funext w; push_cast; ring,
          dyC_mul_real (r := fun w => -r w) hneg_d ((hU.1.differentiable (by simp)).differentiableAt), hneg_y]
      unfold dyC; push_cast; ring
    have hB0 : magB Φ z = 0 := by unfold magB Φ dx dy; simp
    have hnorm_mul : ∀ w : ℂ, (w * starRingEnd ℂ w).re = ‖w‖ ^ 2 := fun w => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
    unfold firstVarIntegrand
    rw [hdx_Φ, hdy_Φ, hB0, mul_zero, add_zero]
    have hre1 : (covX U z * starRingEnd ℂ (-(dx r z : ℂ) * U.1 z - (r z : ℂ) * covX U z)).re =
        -dx r z * (covX U z * starRingEnd ℂ (U.1 z)).re - r z * ‖covX U z‖ ^ 2 := by
      simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal, mul_sub]
      simp [norm_sq_eq_re_im]; ring
    have hre2 : (covY U z * starRingEnd ℂ (-(dy r z : ℂ) * U.1 z - (r z : ℂ) * covY U z)).re =
        -dy r z * (covY U z * starRingEnd ℂ (U.1 z)).re - r z * ‖covY U z‖ ^ 2 := by
      simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal, mul_sub]
      simp [norm_sq_eq_re_im]; ring
    have hre3 : (U.1 z * starRingEnd ℂ (Φ.1 z)).re = -r z * s z := by
      simp only [Φ, map_mul, map_neg, Complex.conj_ofReal]
      have : (U.1 z * (-((r z : ℝ) : ℂ) * starRingEnd ℂ (U.1 z))).re =
          -r z * (U.1 z * starRingEnd ℂ (U.1 z)).re := by
        rw [show U.1 z * (-((r z : ℝ) : ℂ) * starRingEnd ℂ (U.1 z)) = ((-r z : ℝ) : ℂ) * (U.1 z * starRingEnd ℂ (U.1 z)) by push_cast; ring]
        simp
      rw [this, hnorm_mul]
    rw [hre1, hre2, hre3, hcov_re_x z, hcov_re_y z, hdr_x, hdr_y, hrz]
    unfold G; ring
  have hG_nn : ∀ z : ℂ, 0 ≤ G z := fun z => by
    unfold G
    have hη_nn : 0 ≤ excessSq (s z) := by unfold excessSq; split_ifs <;> positivity
    have hη'_nn : 0 ≤ η' (s z) := by unfold η'; split_ifs <;> linarith
    have hpot_nn : 0 ≤ K ^ 2 / 2 * excessSq (s z) * (s z - 1) * s z := by
      unfold excessSq; split_ifs with h1
      · simp
      · have : 0 < s z - 1 := by linarith
        have : 0 ≤ s z := sq_nonneg _
        positivity
    positivity
  have hG_int : ∫ z in unitDisk, G z = 0 := by
    have heq : ∫ z in unitDisk, G z = ∫ z in unitDisk, -firstVarIntegrand K h U Φ z :=
      setIntegral_congr_fun unitDisk_isOpen.measurableSet fun z hz => (hG_eq z hz).symm
    rw [heq, integral_neg]; change -firstVarG K h U Φ = 0; rw [hzero, neg_zero]
  have hG_c : Continuous G := by
    have hc_dx : ∀ {f : ℂ → ℝ}, ContDiff ℝ ⊤ f → Continuous (dx f) := fun {f} hf => by
      rw [show dx f = fun z => (fderiv ℝ f z) 1 from funext fun z =>
        dx_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
      exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hc_dy : ∀ {f : ℂ → ℝ}, ContDiff ℝ ⊤ f → Continuous (dy f) := fun {f} hf => by
      rw [show dy f = fun z => (fderiv ℝ f z) Complex.I from funext fun z =>
        dy_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
      exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hc_dxC : ∀ {f : ℂ → ℂ}, ContDiff ℝ ⊤ f → Continuous (dxC f) := fun {f} hf => by
      rw [show dxC f = fun z => (fderiv ℝ f z) 1 from funext fun z =>
        dxC_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
      exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hc_dyC : ∀ {f : ℂ → ℂ}, ContDiff ℝ ⊤ f → Continuous (dyC f) := fun {f} hf => by
      rw [show dyC f = fun z => (fderiv ℝ f z) Complex.I from funext fun z =>
        dyC_eq_fderiv ((hf.differentiable (by simp)).differentiableAt)]
      exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hη'_c : Continuous η' :=
      Continuous.if_le continuous_const (continuous_const.mul (continuous_id.sub continuous_const))
        continuous_id continuous_const fun x hx => by subst hx; ring
    have hcx_c : Continuous (covX U) :=
      (hc_dxC hU.1).sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.1.continuous)).mul hU.1.continuous)
    have hcy_c : Continuous (covY U) :=
      (hc_dyC hU.1).sub ((continuous_const.mul (Complex.continuous_ofReal.comp hU.2.2.continuous)).mul hU.1.continuous)
    unfold G
    exact (((excessSq_contDiff.continuous.comp hs_cd.continuous).mul ((hcx_c.norm.pow 2).add (hcy_c.norm.pow 2))).add
      ((continuous_const.mul (hη'_c.comp hs_cd.continuous)).mul (((hc_dx hs_cd).pow 2).add ((hc_dy hs_cd).pow 2)))).add
      (((continuous_const.mul (excessSq_contDiff.continuous.comp hs_cd.continuous)).mul
        (hs_cd.continuous.sub continuous_const)).mul hs_cd.continuous)
  have hG_zero_disk : ∀ z ∈ unitDisk, G z = 0 := by
    intro z hz; by_contra hne
    have hpos : 0 < G z := lt_of_le_of_ne (hG_nn z) (Ne.symm hne)
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.1
      (((isOpen_lt (continuous_const (y := (0 : ℝ))) hG_c).inter unitDisk_isOpen).mem_nhds ⟨hpos, hz⟩)
    obtain ⟨ρ', hρ'_pos, hρ'⟩ := Metric.eventually_nhds_iff.1
      ((isOpen_lt (continuous_const (y := G z / 2)) hG_c).mem_nhds (by linarith : G z / 2 < G z))
    set r0 := min ρ ρ' / 2
    have hr0_pos : 0 < r0 := by positivity
    have hr0_lt1 : r0 < ρ := calc r0 < min ρ ρ' := half_lt_self (lt_min hρ_pos hρ'_pos)
      _ ≤ ρ := min_le_left _ _
    have hr0_lt2 : r0 < ρ' := calc r0 < min ρ ρ' := half_lt_self (lt_min hρ_pos hρ'_pos)
      _ ≤ ρ' := min_le_right _ _
    have hsub : ball z r0 ⊆ unitDisk := fun w hw => (hρ (lt_trans hw hr0_lt1)).2
    have hlow : ∀ w ∈ ball z r0, G z / 2 ≤ G w := fun w hw => le_of_lt (hρ' (lt_trans hw hr0_lt2))
    have hint_all : IntegrableOn G unitDisk volume :=
      (hG_c.continuousOn.integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
    have h1 := setIntegral_mono_set hint_all (Eventually.of_forall hG_nn) (Eventually.of_forall fun _ h => hsub h)
    have hfin_r0 : IsFiniteMeasure (volume.restrict (ball z r0)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono (hsub.trans subset_closure)) unitDisk_isCompact_closure.measure_lt_top⟩
    have h2 := setIntegral_mono_on (integrable_const (G z / 2))
      (hint_all.mono_set hsub) measurableSet_ball hlow
    have hpos_v : 0 < volume.real (ball z r0) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨z, mem_ball_self hr0_pos⟩).ne'
        (lt_of_le_of_lt (measure_mono (hsub.trans subset_closure)) unitDisk_isCompact_closure.measure_lt_top).ne
    have hvol : ∫ _ in ball z r0, G z / 2 = G z / 2 * volume.real (ball z r0) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hpos_int : 0 < G z / 2 * volume.real (ball z r0) := by positivity
    linarith
  have hs_le_disk : ∀ z ∈ unitDisk, s z ≤ 1 := fun z hz => by
    have hGz := hG_zero_disk z hz
    by_contra hgt; push Not at hgt
    have hη_pos : 0 < excessSq (s z) := by unfold excessSq; rw [ite_eq_right (by linarith)]; exact sq_pos_of_pos (by linarith)
    have hpot_pos : 0 < K ^ 2 / 2 * excessSq (s z) * (s z - 1) * s z := by
      have : 0 < K ^ 2 := sq_pos_of_ne_zero hK
      have : 0 < s z - 1 := by linarith
      have : 0 < s z := by linarith
      positivity
    have h1 : 0 ≤ excessSq (s z) * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * η' (s z) * (dx s z ^ 2 + dy s z ^ 2) := by
      have : 0 ≤ η' (s z) := by unfold η'; split_ifs <;> linarith
      positivity
    unfold G at hGz; linarith
  intro z hz
  have hs_le : s z ≤ 1 :=
    (isClosed_le hs_cd.continuous continuous_const).closure_subset_iff.2 hs_le_disk hz
  have : ‖U.1 z‖ ^ 2 ≤ 1 := hs_le
  nlinarith [norm_nonneg (U.1 z)]

end SingleWellRefute
