import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ResidualTarget
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenHarmonic
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSpinPair
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSpinQuot

noncomputable section
namespace GSQ.Patch
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

lemma stress_complex (v : ℂ → ℂ) (p q : ℂ) :
    stress v p q = ((v p - v q) * (p-q)⁻¹).re := by
  rw [stress,← div_eq_mul_inv,Complex.div_re,Complex.inner,Complex.sq_norm]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma analytic_lap {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) :
    lap (fun z => (f z).re) p = 0 := by
  let g : ℂ → ℝ := fun z => (f z).re
  have hg : InnerProductSpace.HarmonicAt g p := hf.harmonicAt_re
  have hd := (hg.1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (u : ℂ) : fderiv ℝ (fun z => fderiv ℝ g z u) p u =
      fderiv ℝ (fderiv ℝ g) p u u := by
    simp [fderiv_clm_apply hd (differentiableAt_const u)]
  have hz := hg.2.eq_of_nhds
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Pi.zero_apply] at hz
  change lap g p = 0
  rw [lap,he,he]
  exact hz

def dv (u : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ f z u

variable {p q : ℂ} {f g : ℂ → ℂ}

lemma dv_diff (u : ℂ) (hf : ContDiffAt ℝ 2 f q) : DifferentiableAt ℝ (dv u f) q :=
  (show ContDiffAt ℝ 1 (dv u f) q from
    (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)

lemma dv_mul (u : ℂ) (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    dv u (fun x => f x * g x) q = f q * dv u g q + g q * dv u f q := by
  simp only [dv, fderiv_fun_mul hf hg,add_apply,smul_apply,smul_eq_mul]

lemma dv2_mul (u : ℂ) (hf : ContDiffAt ℝ 2 f q) (hg : ContDiffAt ℝ 2 g q) :
    dv u (dv u (fun x => f x * g x)) q =
      f q * dv u (dv u g) q + g q * dv u (dv u f) q + 2 * dv u f q * dv u g q := by
  have he : dv u (fun x => f x * g x) =ᶠ[𝓝 q] fun x => f x * dv u g x + g x * dv u f x := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y hy hz
    exact dv_mul u (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  have h1 := hf.differentiableAt (by norm_num)
  have h2 := hg.differentiableAt (by norm_num)
  have h3 := dv_diff u hf
  have h4 := dv_diff u hg
  rw [dv,he.fderiv_eq,fderiv_fun_add (h1.fun_mul h4) (h2.fun_mul h3),add_apply]
  change dv u (fun x => f x * dv u g x) q + dv u (fun x => g x * dv u f x) q = _
  rw [dv_mul u h1 h4, dv_mul u h2 h3]
  ring

lemma re_dv (u : ℂ) (hf : DifferentiableAt ℝ f q) :
    fderiv ℝ (fun x => (f x).re) q u = (dv u f q).re := by
  change fderiv ℝ (Complex.reCLM ∘ f) q u = _
  rw [fderiv_comp q Complex.reCLM.differentiableAt hf, ContinuousLinearMap.fderiv]
  rfl

lemma re_dv2 (u : ℂ) (hf : ContDiffAt ℝ 2 f q) :
    fderiv ℝ (fun x => fderiv ℝ (fun z => (f z).re) x u) q u = (dv u (dv u f) q).re := by
  have he : (fun x => fderiv ℝ (fun z => (f z).re) x u) =ᶠ[𝓝 q]
      fun x => (dv u f x).re := by
    filter_upwards [hf.eventually (by norm_num)] with z hz
    exact re_dv u (hz.differentiableAt (by norm_num))
  rw [he.fderiv_eq,re_dv u (dv_diff u hf)]

def cauchy (p z : ℂ) : ℂ := (z-p)⁻¹

lemma cauchy_smooth (h : q ≠ p) : ContDiffAt ℝ 2 (cauchy p) q :=
  (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr h)

lemma dv_cauchy (u : ℂ) (h : q ≠ p) :
    dv u (cauchy p) q = -u * cauchy p q ^ 2 := by
  have hd := (hasFDerivAt_inv' (𝕜 := ℝ) (sub_ne_zero.mpr h)).comp q
    ((hasFDerivAt_id (𝕜 := ℝ) q).sub_const p)
  change fderiv ℝ (Inv.inv ∘ fun z : ℂ => id z-p) q u = _
  rw [hd.fderiv]
  simp [cauchy, -inv_pow]
  ring

lemma dv2_cauchy (u : ℂ) (h : q ≠ p) :
    dv u (dv u (cauchy p)) q = 2 * u ^ 2 * cauchy p q ^ 3 := by
  have he : dv u (cauchy p) =ᶠ[𝓝 q] fun z => -u * (cauchy p z * cauchy p z) := by
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    rw [dv_cauchy u hz,pow_two]
  have hc := (cauchy_smooth h).differentiableAt (by norm_num)
  rw [dv,he.fderiv_eq,fderiv_const_mul (hc.fun_mul hc),smul_apply,smul_eq_mul]
  change -u * dv u (fun z => cauchy p z * cauchy p z) q = _
  rw [dv_mul u hc hc, dv_cauchy u h]
  ring

def jet (f : ℂ → ℂ) (q z : ℂ) : ℂ :=
  z * (dv 1 (dv 1 f) q + dv Complex.I (dv Complex.I f) q) -
    2 * (dv 1 f q + Complex.I * dv Complex.I f q) * z^2

lemma jet_zero (f : ℂ → ℂ) (q : ℂ) : jet f q 0 = 0 := by simp [jet]

lemma lap_kernel (hf : ContDiff ℝ ∞ f) (h : q ≠ p) :
    lap (fun z => (f z * cauchy p z).re) q = (jet f q (cauchy p q)).re := by
  have hf2 : ContDiffAt ℝ 2 f q := hf.contDiffAt.of_le (by simp)
  have hc := cauchy_smooth h
  have hm := hf2.mul hc
  rw [lap,re_dv2 1 hm,re_dv2 Complex.I hm,← Complex.add_re]
  congr 1
  rw [dv2_mul 1 hf2 hc,dv2_mul Complex.I hf2 hc,dv2_cauchy 1 h,dv2_cauchy Complex.I h,
    dv_cauchy 1 h,dv_cauchy Complex.I h,Complex.I_sq]
  unfold jet
  ring

lemma cauchy_tail (q : ℂ) : Tendsto (fun z => cauchy z q) (cocompact ℂ) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => q-z) (cocompact ℂ) (cocompact ℂ) := by
    exact (Homeomorph.subLeft q).isClosedEmbedding.tendsto_cocompact
  rw [← Metric.cobounded_eq_cocompact] at ht
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded.comp ht

lemma cauchy_lap (a : ℂ) (h : q ≠ p) :
    lap (fun z => (a * cauchy z p).re) q = 0 := by
  refine analytic_lap (f := fun z => a * cauchy z p) ?_
  exact analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr h.symm))

lemma jet_lap (f : ℂ → ℂ) (h : q ≠ p) :
    lap (fun z => (jet f p (cauchy z p)).re) q = 0 := by
  have hc : AnalyticAt ℂ (fun z => cauchy z p) q :=
    (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr h.symm)
  refine analytic_lap (f := fun z => jet f p (cauchy z p)) ?_
  exact (hc.mul analyticAt_const).sub (analyticAt_const.mul (hc.pow 2))

lemma cauchy_decay (q a : ℂ) :
    Tendsto (fun z => (a * cauchy z q).re) (cocompact ℂ) (𝓝 0) := by
  simpa only [Function.comp_def,mul_zero,Complex.zero_re] using
    (Complex.continuous_re.tendsto _).comp ((cauchy_tail q).const_mul a)

lemma jet_decay (f : ℂ → ℂ) (q : ℂ) :
    Tendsto (fun z => (jet f q (cauchy z q)).re) (cocompact ℂ) (𝓝 0) := by
  have hc : Continuous (jet f q) := by unfold jet; fun_prop
  simpa only [Function.comp_def,jet_zero,Complex.zero_re] using
    ((Complex.continuous_re.comp hc).tendsto 0).comp (cauchy_tail q)

end GSQ.Patch
