import Mathlib
import Conjectures.EdgePublic.GeoMovingDiscOscillation.Defs
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MP2Sobolev

open MeasureTheory Filter Topology Real
open scoped ContDiff

namespace GeoMV1

open GeoFreeBdy

/-- Smoothness order matching `GeoFreeBdy.smTop`. -/
noncomputable abbrev sm : WithTop ℕ∞ := smTop

lemma sm_add_one : sm + 1 = sm := rfl

lemma diff_of_sm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContDiff ℝ sm f) : Differentiable ℝ f :=
  hf.differentiable smTop_ne_zero

lemma cont_of_sm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContDiff ℝ sm f) : Continuous f :=
  hf.continuous

lemma contDiff_lap {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    ContDiff ℝ sm (fun z => dx (dx f) z + dy (dy f) z) :=
  (contDiff_dx (contDiff_dx hf)).add (contDiff_dy (contDiff_dy hf))

/-- Real Laplacian on `ℂ`. -/
noncomputable def lap (f : ℂ → ℝ) (z : ℂ) : ℝ := dx (dx f) z + dy (dy f) z

/-- Complex coordinate derivatives. -/
noncomputable def dxc (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv (fun t : ℝ => f (z + (t : ℂ))) 0
noncomputable def dyc (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0
noncomputable def lapc (f : ℂ → ℂ) (z : ℂ) : ℂ := dxc (dxc f) z + dyc (dyc f) z

lemma contDiff_dxc {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) : ContDiff ℝ sm (dxc f) := by
  have heq : dxc f = fun z => fderiv ℝ f z 1 :=
    funext fun z => deriv_x_eq_fderiv (diff_of_sm hf z)
  rw [heq]
  exact (hf.fderiv_right (by rw [sm_add_one])).clm_apply contDiff_const

lemma contDiff_dyc {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) : ContDiff ℝ sm (dyc f) := by
  have heq : dyc f = fun z => fderiv ℝ f z Complex.I :=
    funext fun z => deriv_y_eq_fderiv (diff_of_sm hf z)
  rw [heq]
  exact (hf.fderiv_right (by rw [sm_add_one])).clm_apply contDiff_const

lemma dx_re {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dx (fun w => (f w).re) z = (dxc f z).re := by
  unfold dx dxc
  have hd : HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (fderiv ℝ f z 1) 0 := by
    have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using (diff_of_sm hf z).hasFDerivAt) hg
  rw [hd.deriv]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv

lemma dy_re {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dy (fun w => (f w).re) z = (dyc f z).re := by
  unfold dy dyc
  have hd : HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (fderiv ℝ f z Complex.I) 0 := by
    have hg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
    exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using (diff_of_sm hf z).hasFDerivAt) hg
  rw [hd.deriv]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv

lemma dx_im {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dx (fun w => (f w).im) z = (dxc f z).im := by
  unfold dx dxc
  have hd : HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (fderiv ℝ f z 1) 0 := by
    have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using (diff_of_sm hf z).hasFDerivAt) hg
  rw [hd.deriv]
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv

lemma dy_im {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dy (fun w => (f w).im) z = (dyc f z).im := by
  unfold dy dyc
  have hd : HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (fderiv ℝ f z Complex.I) 0 := by
    have hg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
    exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using (diff_of_sm hf z).hasFDerivAt) hg
  rw [hd.deriv]
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv

lemma lap_re {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    lap (fun w => (f w).re) z = (lapc f z).re := by
  unfold lap lapc
  have hx : dx (fun w => (f w).re) = fun w => (dxc f w).re := funext (dx_re hf)
  have hy : dy (fun w => (f w).re) = fun w => (dyc f w).re := funext (dy_re hf)
  rw [hx, hy, dx_re (contDiff_dxc hf), dy_re (contDiff_dyc hf), Complex.add_re]

lemma lap_im {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    lap (fun w => (f w).im) z = (lapc f z).im := by
  unfold lap lapc
  have hx : dx (fun w => (f w).im) = fun w => (dxc f w).im := funext (dx_im hf)
  have hy : dy (fun w => (f w).im) = fun w => (dyc f w).im := funext (dy_im hf)
  rw [hx, hy, dx_im (contDiff_dxc hf), dy_im (contDiff_dyc hf), Complex.add_im]

/-- Symmetry of mixed second coordinate derivatives. -/
lemma dx_dy_comm {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dx (dy f) z = dy (dx f) z := by
  have heq_y : dy f = fun w => fderiv ℝ f w Complex.I :=
    funext fun w => dy_eq_fderiv (diff_of_sm hf w)
  have heq_x : dx f = fun w => fderiv ℝ f w 1 :=
    funext fun w => dx_eq_fderiv (diff_of_sm hf w)
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (by rw [sm_add_one])).differentiable smTop_ne_zero z
  have hsym := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact two_le_smTop)
  rw [dx_eq_fderiv (diff_of_sm (contDiff_dy hf) z),
      dy_eq_fderiv (diff_of_sm (contDiff_dx hf) z), heq_y, heq_x]
  rw [fderiv_clm_apply hd_fd (differentiableAt_const _),
      fderiv_clm_apply hd_fd (differentiableAt_const _)]
  simp
  exact hsym.eq 1 Complex.I

/-- Complex symmetry of mixed second coordinate derivatives. -/
lemma dxc_dyc_comm {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dxc (dyc f) z = dyc (dxc f) z := by
  have hr := dx_dy_comm (Complex.reCLM.contDiff.comp hf) z
  have hi := dx_dy_comm (Complex.imCLM.contDiff.comp hf) z
  have hx1 : dx (fun w => (f w).re) = fun w => (dxc f w).re := funext (dx_re hf)
  have hy1 : dy (fun w => (f w).re) = fun w => (dyc f w).re := funext (dy_re hf)
  have hx2 : dx (fun w => (f w).im) = fun w => (dxc f w).im := funext (dx_im hf)
  have hy2 : dy (fun w => (f w).im) = fun w => (dyc f w).im := funext (dy_im hf)
  apply Complex.ext
  · rw [← dx_re (contDiff_dyc hf), ← dy_re (contDiff_dxc hf), ← hy1, ← hx1]
    exact hr
  · rw [← dx_im (contDiff_dyc hf), ← dy_im (contDiff_dxc hf), ← hy2, ← hx2]
    exact hi

lemma hasDerivAt_x {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (z + (s : ℂ))) (dx f (z + (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ => z + (s : ℂ)) (1 : ℂ) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add z
  have hd := HasFDerivAt.comp_hasDerivAt t (diff_of_sm hf (z + (t : ℂ))).hasFDerivAt hlin
  rwa [← dx_eq_fderiv (diff_of_sm hf (z + (t : ℂ)))] at hd

lemma hasDerivAt_y {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (z + Complex.I * (s : ℂ))) (dy f (z + Complex.I * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ => z + Complex.I * (s : ℂ)) Complex.I t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).const_add z
  have hd := HasFDerivAt.comp_hasDerivAt t (diff_of_sm hf (z + Complex.I * (t : ℂ))).hasFDerivAt hlin
  rwa [← dy_eq_fderiv (diff_of_sm hf (z + Complex.I * (t : ℂ)))] at hd

lemma dx_add {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (z : ℂ) :
    dx (fun w => f w + g w) z = dx f z + dx g z :=
  deriv_add (hasDerivAt_x hf z 0).differentiableAt (hasDerivAt_x hg z 0).differentiableAt

lemma dy_add {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (z : ℂ) :
    dy (fun w => f w + g w) z = dy f z + dy g z :=
  deriv_add (hasDerivAt_y hf z 0).differentiableAt (hasDerivAt_y hg z 0).differentiableAt

lemma dx_sub {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (z : ℂ) :
    dx (fun w => f w - g w) z = dx f z - dx g z :=
  deriv_sub (hasDerivAt_x hf z 0).differentiableAt (hasDerivAt_x hg z 0).differentiableAt

lemma dy_sub {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (z : ℂ) :
    dy (fun w => f w - g w) z = dy f z - dy g z :=
  deriv_sub (hasDerivAt_y hf z 0).differentiableAt (hasDerivAt_y hg z 0).differentiableAt

lemma dx_mul' {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (z : ℂ) :
    dx (fun w => f w * g w) z = dx f z * g z + f z * dx g z := by
  have h := ((hasDerivAt_x hf z 0).mul (hasDerivAt_x hg z 0)).deriv
  simpa [dx, Pi.mul_def] using h

lemma dy_mul' {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (z : ℂ) :
    dy (fun w => f w * g w) z = dy f z * g z + f z * dy g z := by
  have h := ((hasDerivAt_y hf z 0).mul (hasDerivAt_y hg z 0)).deriv
  simpa [dy, Pi.mul_def] using h

lemma dx_const_mul (c : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dx (fun w => c * f w) z = c * dx f z := by
  rw [dx_mul' contDiff_const hf z]; simp [dx, deriv_const]

lemma dy_const_mul (c : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dy (fun w => c * f w) z = c * dy f z := by
  rw [dy_mul' contDiff_const hf z]; simp [dy, deriv_const]

lemma dx_neg {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dx (fun w => -f w) z = -dx f z := by
  have := dx_const_mul (-1) hf z; simpa using this

lemma dy_neg {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dy (fun w => -f w) z = -dy f z := by
  have := dy_const_mul (-1) hf z; simpa using this

lemma dx_eq_zero_of_zero_outside {f : ℂ → ℝ} {S : Set ℂ} (hS : IsOpen S)
    (hz : ∀ w ∈ S, f w = 0) {z : ℂ} (hmem : z ∈ S) : dx f z = 0 := by
  unfold dx
  have hev : (fun t : ℝ => f (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    have hc : Continuous (fun t : ℝ => z + (t : ℂ)) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hS.mem_nhds hmem)] with t ht
    exact hz _ ht
  rw [hev.deriv_eq, deriv_const]

lemma dy_eq_zero_of_zero_outside {f : ℂ → ℝ} {S : Set ℂ} (hS : IsOpen S)
    (hz : ∀ w ∈ S, f w = 0) {z : ℂ} (hmem : z ∈ S) : dy f z = 0 := by
  unfold dy
  have hev : (fun t : ℝ => f (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    have hc : Continuous (fun t : ℝ => z + Complex.I * (t : ℂ)) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hS.mem_nhds hmem)] with t ht
    exact hz _ ht
  rw [hev.deriv_eq, deriv_const]

lemma dx_eq_of_eqOn {f g : ℂ → ℝ} {S : Set ℂ} (hS : IsOpen S)
    (heq : ∀ w ∈ S, f w = g w) {z : ℂ} (hmem : z ∈ S) : dx f z = dx g z := by
  unfold dx
  have hev : (fun t : ℝ => f (z + (t : ℂ))) =ᶠ[𝓝 0] fun t : ℝ => g (z + (t : ℂ)) := by
    have hc : Continuous (fun t : ℝ => z + (t : ℂ)) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hS.mem_nhds hmem)] with t ht
    exact heq _ ht
  exact hev.deriv_eq

lemma dy_eq_of_eqOn {f g : ℂ → ℝ} {S : Set ℂ} (hS : IsOpen S)
    (heq : ∀ w ∈ S, f w = g w) {z : ℂ} (hmem : z ∈ S) : dy f z = dy g z := by
  unfold dy
  have hev : (fun t : ℝ => f (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0]
      fun t : ℝ => g (z + Complex.I * (t : ℂ)) := by
    have hc : Continuous (fun t : ℝ => z + Complex.I * (t : ℂ)) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hS.mem_nhds hmem)] with t ht
    exact heq _ ht
  exact hev.deriv_eq

lemma lap_mul (χ v : ℂ → ℝ) (hχ : ContDiff ℝ sm χ) (hv : ContDiff ℝ sm v) (z : ℂ) :
    lap (fun w => χ w * v w) z =
      χ z * lap v z + 2 * (dx χ z * dx v z + dy χ z * dy v z) + lap χ z * v z := by
  have hx1 : dx (fun w => χ w * v w) = fun w => dx χ w * v w + χ w * dx v w :=
    funext (dx_mul' hχ hv)
  have hy1 : dy (fun w => χ w * v w) = fun w => dy χ w * v w + χ w * dy v w :=
    funext (dy_mul' hχ hv)
  unfold lap
  rw [hx1, hy1,
      dx_add ((contDiff_dx hχ).mul hv) (hχ.mul (contDiff_dx hv)),
      dx_mul' (contDiff_dx hχ) hv, dx_mul' hχ (contDiff_dx hv),
      dy_add ((contDiff_dy hχ).mul hv) (hχ.mul (contDiff_dy hv)),
      dy_mul' (contDiff_dy hχ) hv, dy_mul' hχ (contDiff_dy hv)]
  ring

/-- Integration by parts in `x` on a rectangle for smooth functions vanishing outside a ball inside it. -/
private lemma integral_rect_eq_ball {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf : Continuous f) (hzero : ∀ z, z ∉ Metric.ball z₀ R → f z = 0) :
    ∫ s in (z₀.re - R)..(z₀.re + R), ∫ t in (z₀.im - R)..(z₀.im + R), f ⟨s, t⟩ =
      ∫ z in Metric.ball z₀ R, f z := by
  let a := z₀.re - R; let b := z₀.re + R; let c := z₀.im - R; let d := z₀.im + R
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  have hbox_eq :
      (∫ s in a..b, ∫ t in c..d, f ⟨s, t⟩) =
      ∫ p : ℝ × ℝ in Set.Ioc a b ×ˢ Set.Ioc c d, f ⟨p.1, p.2⟩ := by
    rw [intervalIntegral.integral_of_le hab]
    have hrew : (fun s => ∫ t in c..d, f ⟨s, t⟩) = fun s => ∫ t in Set.Ioc c d, f ⟨s, t⟩ :=
      funext fun s => intervalIntegral.integral_of_le hcd
    rw [hrew]
    have hint : IntegrableOn (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) (Set.Icc a b ×ˢ Set.Icc c d)
        (volume.prod volume) := by
      have hc' : Continuous (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) :=
        hf.comp (Complex.equivRealProdCLM.symm.continuous)
      exact hc'.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsub : Set.Ioc a b ×ˢ Set.Ioc c d ⊆ Set.Icc a b ×ˢ Set.Icc c d :=
      Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl] at *
    exact (setIntegral_prod (fun p : ℝ × ℝ => f ⟨p.1, p.2⟩) (hint.mono_set hsub)).symm
  rw [hbox_eq]
  have hmp : MeasurePreserving (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) (volume.prod volume) volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hmeas_eq : ∫ p : ℝ × ℝ in Set.Ioc a b ×ˢ Set.Ioc c d, f ⟨p.1, p.2⟩ =
      ∫ z in (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) '' (Set.Ioc a b ×ˢ Set.Ioc c d), f z := by
    let e := Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv
    have h1 := hmp.setIntegral_image_emb e.measurableEmbedding f (Set.Ioc a b ×ˢ Set.Ioc c d)
    exact h1.symm
  rw [hmeas_eq]
  have hsub_ball : Metric.ball z₀ R ⊆
      (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) '' (Set.Ioc a b ×ˢ Set.Ioc c d) := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hre : |z.re - z₀.re| < R := lt_of_le_of_lt (Complex.abs_re_le_norm _) hz
    have him : |z.im - z₀.im| < R := lt_of_le_of_lt (Complex.abs_im_le_norm _) hz
    rw [abs_lt] at hre him
    exact ⟨(z.re, z.im), ⟨⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩,
      ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩⟩, Complex.eta z⟩
  have hsupp : Function.support f ⊆ Metric.ball z₀ R := fun z hz => by
    by_contra h; exact hz (hzero z h)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
        hzero z fun hb => hz (hsub_ball hb)),
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero]

private lemma integral_ball_dx_eq_zero {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf : ContDiff ℝ sm f) (hzero : ∀ z, z ∉ Metric.ball z₀ R → f z = 0) :
    ∫ z in Metric.ball z₀ R, dx f z = 0 := by
  have hzero_dx : ∀ z, z ∉ Metric.ball z₀ R → dx f z = 0 := fun z hz => by
    by_cases hfr : z ∈ closure (Metric.ball z₀ R)
    · have hev : ∀ w ∈ (closure (Metric.ball z₀ R))ᶜ, dx f w = 0 := fun w hw =>
        dx_eq_zero_of_zero_outside isClosed_closure.isOpen_compl
          (fun u hu => hzero u fun hb => hu (subset_closure hb)) hw
      have hdist : R ≤ ‖z - z₀‖ := by
        rw [Metric.mem_ball, Complex.dist_eq, not_lt] at hz; exact hz
      let u := (‖z - z₀‖⁻¹ : ℝ) • (z - z₀)
      have htend : Tendsto (fun n : ℕ => z + ((n + 1 : ℝ)⁻¹) • u) atTop (𝓝 z) := by
        have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (h1.smul_const u).const_add z
      have hval : ∀ n : ℕ, dx f (z + ((n + 1 : ℝ)⁻¹) • u) = 0 := fun n => by
        apply hev
        rw [Set.mem_compl_iff, closure_ball z₀ hR.ne', Metric.mem_closedBall,
            Complex.dist_eq, not_le]
        have hsum : z + ((n + 1 : ℝ)⁻¹) • u - z₀ =
            (1 + (n + 1 : ℝ)⁻¹ / ‖z - z₀‖) • (z - z₀) := by
          dsimp [u]; push_cast; ring
        have hnp : 0 < (n + 1 : ℝ)⁻¹ / ‖z - z₀‖ :=
          div_pos (inv_pos.mpr (by positivity)) (by linarith)
        rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hpos_m : 0 < (n + 1 : ℝ)⁻¹ / ‖z - z₀‖ * ‖z - z₀‖ := mul_pos hnp (by linarith)
        nlinarith
      exact tendsto_nhds_unique
        ((cont_of_sm (contDiff_dx hf)).continuousAt.tendsto.comp htend)
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (hval n).symm)
    · exact dx_eq_zero_of_zero_outside isClosed_closure.isOpen_compl
        (fun u hu => hzero u fun hb => hu (subset_closure hb)) hfr
  rw [← integral_rect_eq_ball hR (cont_of_sm (contDiff_dx hf)) hzero_dx]
  let a := z₀.re - R; let b := z₀.re + R; let c := z₀.im - R; let d := z₀.im + R
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  have hswap :
      (∫ s in a..b, ∫ t in c..d, dx f ⟨s, t⟩) =
      ∫ t in c..d, ∫ s in a..b, dx f ⟨s, t⟩ := by
    have hc' : Continuous (fun p : ℝ × ℝ => dx f ⟨p.1, p.2⟩) :=
      (cont_of_sm (contDiff_dx hf)).comp Complex.equivRealProdCLM.symm.continuous
    have hi : IntegrableOn (fun p : ℝ × ℝ => dx f ⟨p.1, p.2⟩)
        (Set.Ioc a b ×ˢ Set.Ioc c d) (volume.prod volume) :=
      (hc'.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
    have h1 := setIntegral_prod (fun p : ℝ × ℝ => dx f ⟨p.1, p.2⟩) hi
    have h2 : ∫ p : ℝ × ℝ in Set.Ioc a b ×ˢ Set.Ioc c d, dx f ⟨p.1, p.2⟩ =
        ∫ t in Set.Ioc c d, ∫ s in Set.Ioc a b, dx f ⟨s, t⟩ := by
      have hpr : (volume.prod volume).restrict (Set.Ioc a b ×ˢ Set.Ioc c d) =
          (volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d)) :=
        (Measure.prod_restrict (Set.Ioc a b) (Set.Ioc c d)).symm
      change ∫ p : ℝ × ℝ, dx f ⟨p.1, p.2⟩ ∂((volume.prod volume).restrict (Set.Ioc a b ×ˢ Set.Ioc c d)) = _
      rw [hpr]
      have hi' : Integrable (fun p : ℝ × ℝ => dx f ⟨p.1, p.2⟩)
          ((volume.prod volume).restrict (Set.Ioc a b ×ˢ Set.Ioc c d)) := hi
      rw [hpr] at hi'
      exact integral_prod_symm (fun p : ℝ × ℝ => dx f ⟨p.1, p.2⟩) hi'
    exact h1.symm.trans h2
  rw [hswap]
  have hinner : ∀ t : ℝ, ∫ s in a..b, dx f ⟨s, t⟩ = 0 := fun t => by
    have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => f ⟨x, t⟩) (dx f ⟨s, t⟩) s := by
      intro s _
      have := hasDerivAt_x hf ⟨0, t⟩ s
      have heq_f : (fun x : ℝ => f (⟨0, t⟩ + (x : ℂ))) = fun x : ℝ => f ⟨x, t⟩ :=
        funext fun x => by congr 1; apply Complex.ext <;> simp
      have heq_v : (⟨0, t⟩ + (s : ℂ) : ℂ) = ⟨s, t⟩ := by apply Complex.ext <;> simp
      rwa [heq_f, heq_v] at this
    have hi : IntervalIntegrable (fun s : ℝ => dx f ⟨s, t⟩) volume a b :=
      ((cont_of_sm (contDiff_dx hf)).comp
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have ha : (⟨a, t⟩ : ℂ) ∉ Metric.ball z₀ R := by
      rw [Metric.mem_ball, Complex.dist_eq, not_lt]
      have := Complex.abs_re_le_norm (⟨a, t⟩ - z₀)
      have : |(⟨a, t⟩ - z₀).re| = R := by simp [a, abs_of_pos hR]
      linarith
    have hb : (⟨b, t⟩ : ℂ) ∉ Metric.ball z₀ R := by
      rw [Metric.mem_ball, Complex.dist_eq, not_lt]
      have := Complex.abs_re_le_norm (⟨b, t⟩ - z₀)
      have : |(⟨b, t⟩ - z₀).re| = R := by simp [b, abs_of_pos hR]
      linarith
    rw [hzero _ hb, hzero _ ha, sub_self]
  simp [hinner]

private lemma integral_ball_dy_eq_zero {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf : ContDiff ℝ sm f) (hzero : ∀ z, z ∉ Metric.ball z₀ R → f z = 0) :
    ∫ z in Metric.ball z₀ R, dy f z = 0 := by
  let g : ℂ → ℝ := fun w => f (z₀ + Complex.I * (w - z₀))
  have hg : ContDiff ℝ sm g :=
    hf.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hgz : ∀ w, w ∉ Metric.ball z₀ R → g w = 0 := fun w hw => by
    apply hzero
    rw [Metric.mem_ball, Complex.dist_eq] at hw ⊢
    simpa [g, Complex.norm_I] using hw
  have hdx_g : ∀ w, dx g w = dy f (z₀ + Complex.I * (w - z₀)) := fun w => by
    unfold dx dy
    congr 1; ext t; dsimp [g]; congr 1; ring
  have h0 := integral_ball_dx_eq_zero hR hg hgz
  rw [funext hdx_g] at h0
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun u => Complex.I * u
      invFun := fun u => -Complex.I * u
      left_inv := fun u => by simp [← mul_assoc]
      right_inv := fun u => by simp [← mul_assoc]
      map_add' := fun u v => mul_add Complex.I u v
      map_smul' := fun r u => by simp [Complex.real_smul]; ring
      norm_map' := fun u => by simp [Complex.norm_I] }
  have hmp : MeasurePreserving (fun w : ℂ => z₀ + Complex.I * (w - z₀)) volume volume :=
    ((measurePreserving_add_left volume z₀).comp rot.measurePreserving).comp
      (measurePreserving_sub_right volume z₀)
  have him : (fun w : ℂ => z₀ + Complex.I * (w - z₀)) '' Metric.ball z₀ R = Metric.ball z₀ R := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Metric.mem_ball, Complex.dist_eq] at hw ⊢
      simpa [Complex.norm_I] using hw
    · intro hz
      refine ⟨z₀ - Complex.I * (z - z₀), ?_, by ring_nf; simp⟩
      rw [Metric.mem_ball, Complex.dist_eq] at hz ⊢
      simpa [norm_mul, Complex.norm_I] using hz
  have hemb : MeasurableEmbedding (fun w : ℂ => z₀ + Complex.I * (w - z₀)) :=
    ({ toFun := fun w => z₀ + Complex.I * (w - z₀)
       invFun := fun z => z₀ - Complex.I * (z - z₀)
       left_inv := fun w => by ring_nf; simp
       right_inv := fun z => by ring_nf; simp
       continuous_toFun := by fun_prop
       continuous_invFun := by fun_prop } : ℂ ≃ₜ ℂ).measurableEmbedding
  have h1 := hmp.setIntegral_image_emb hemb (dy f) (Metric.ball z₀ R)
  rw [him] at h1
  exact h1.trans h0

lemma integral_ball_mul_dx {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
    (hzero : ∀ z, z ∉ Metric.ball z₀ R → f z * g z = 0) :
    ∫ z in Metric.ball z₀ R, f z * dx g z = -∫ z in Metric.ball z₀ R, dx f z * g z := by
  have h0 := integral_ball_dx_eq_zero hR (hf.mul hg) hzero
  have hrew : dx (fun z => f z * g z) = fun z => dx f z * g z + f z * dx g z :=
    funext (dx_mul' hf hg)
  rw [hrew] at h0
  have h1 : IntegrableOn (fun z => dx f z * g z) (Metric.ball z₀ R) :=
    ((cont_of_sm ((contDiff_dx hf).mul hg)).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall
  have h2 : IntegrableOn (fun z => f z * dx g z) (Metric.ball z₀ R) :=
    ((cont_of_sm (hf.mul (contDiff_dx hg))).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall
  rw [integral_add h1 h2] at h0
  linarith

lemma integral_ball_mul_dy {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
    (hzero : ∀ z, z ∉ Metric.ball z₀ R → f z * g z = 0) :
    ∫ z in Metric.ball z₀ R, f z * dy g z = -∫ z in Metric.ball z₀ R, dy f z * g z := by
  have h0 := integral_ball_dy_eq_zero hR (hf.mul hg) hzero
  have hrew : dy (fun z => f z * g z) = fun z => dy f z * g z + f z * dy g z :=
    funext (dy_mul' hf hg)
  rw [hrew] at h0
  have h1 : IntegrableOn (fun z => dy f z * g z) (Metric.ball z₀ R) :=
    ((cont_of_sm ((contDiff_dy hf).mul hg)).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall
  have h2 : IntegrableOn (fun z => f z * dy g z) (Metric.ball z₀ R) :=
    ((cont_of_sm (hf.mul (contDiff_dy hg))).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall
  rw [integral_add h1 h2] at h0
  linarith

private lemma zero_deriv_outside_ball {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {f : ℂ → ℝ}
    (hf : ContDiff ℝ sm f) (hzero : ∀ z, z ∉ Metric.ball z₀ R → f z = 0) :
    (∀ z, z ∉ Metric.ball z₀ R → dx f z = 0) ∧
    (∀ z, z ∉ Metric.ball z₀ R → dy f z = 0) := by
  have hgen : ∀ (D : (ℂ → ℝ) → ℂ → ℝ), Continuous (D f) →
      (∀ z ∈ (closure (Metric.ball z₀ R))ᶜ, D f z = 0) →
      ∀ z, z ∉ Metric.ball z₀ R → D f z = 0 := fun D hcont hDout z hz => by
    by_cases hfr : z ∈ closure (Metric.ball z₀ R)
    · have hdist : R ≤ ‖z - z₀‖ := by
        rw [Metric.mem_ball, Complex.dist_eq, not_lt] at hz; exact hz
      let u := (‖z - z₀‖⁻¹ : ℝ) • (z - z₀)
      have htend : Tendsto (fun n : ℕ => z + ((n + 1 : ℝ)⁻¹) • u) atTop (𝓝 z) := by
        have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (h1.smul_const u).const_add z
      have hval : ∀ n : ℕ, D f (z + ((n + 1 : ℝ)⁻¹) • u) = 0 := fun n => by
        apply hDout
        rw [Set.mem_compl_iff, closure_ball z₀ hR.ne', Metric.mem_closedBall,
            Complex.dist_eq, not_le]
        have hsum : z + ((n + 1 : ℝ)⁻¹) • u - z₀ =
            (1 + (n + 1 : ℝ)⁻¹ / ‖z - z₀‖) • (z - z₀) := by
          dsimp [u]; push_cast; ring
        have hnp : 0 < (n + 1 : ℝ)⁻¹ / ‖z - z₀‖ :=
          div_pos (inv_pos.mpr (by positivity)) (by linarith)
        rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hpos_m : 0 < (n + 1 : ℝ)⁻¹ / ‖z - z₀‖ * ‖z - z₀‖ := mul_pos hnp (by linarith)
        nlinarith
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp htend)
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (hval n).symm)
    · exact hDout z hfr
  exact ⟨hgen dx (cont_of_sm (contDiff_dx hf)) fun w hw =>
      dx_eq_zero_of_zero_outside isClosed_closure.isOpen_compl
        (fun u hu => hzero u fun hb => hu (subset_closure hb)) hw,
    hgen dy (cont_of_sm (contDiff_dy hf)) fun w hw =>
      dy_eq_zero_of_zero_outside isClosed_closure.isOpen_compl
        (fun u hu => hzero u fun hb => hu (subset_closure hb)) hw⟩

/-- 2D Bochner identity: `∫ (v_xx² + 2 v_xy² + v_yy²) = ∫ (Δv)²` on any ball where `v` vanishes outside. -/
lemma integral_hess_sq_eq_lap_sq {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {v : ℂ → ℝ}
    (hv : ContDiff ℝ sm v) (hzero : ∀ z, z ∉ Metric.ball z₀ R → v z = 0) :
    ∫ z in Metric.ball z₀ R,
      (dx (dx v) z ^ 2 + 2 * dx (dy v) z ^ 2 + dy (dy v) z ^ 2) =
    ∫ z in Metric.ball z₀ R, lap v z ^ 2 := by
  have ⟨hx0, hy0⟩ := zero_deriv_outside_ball hR hv hzero
  have ⟨hxy0, hyy0⟩ := zero_deriv_outside_ball hR (contDiff_dy hv) hy0
  have hcross : ∫ z in Metric.ball z₀ R, dx (dx v) z * dy (dy v) z =
      ∫ z in Metric.ball z₀ R, dx (dy v) z ^ 2 := by
    have hstep1 : ∫ z in Metric.ball z₀ R, dx (dx v) z * dy (dy v) z =
        -∫ z in Metric.ball z₀ R, dx (dy (dy v)) z * dx v z := by
      have := integral_ball_mul_dx hR (contDiff_dy (contDiff_dy hv)) (contDiff_dx hv)
        (fun z hz => by rw [hyy0 z hz, zero_mul])
      have hc : (fun z => dy (dy v) z * dx (dx v) z) =
          fun z => dx (dx v) z * dy (dy v) z := funext fun _ => mul_comm _ _
      rw [hc] at this; exact this
    have hstep2 : ∫ z in Metric.ball z₀ R, dx (dy (dy v)) z * dx v z =
        -∫ z in Metric.ball z₀ R, dx (dy v) z * dy (dx v) z := by
      have hcm : (fun z => dx (dy (dy v)) z * dx v z) =
          fun z => dx v z * dy (dx (dy v)) z := funext fun z => by
        rw [dx_dy_comm (contDiff_dy hv) z, mul_comm]
      rw [hcm]
      have h2 := integral_ball_mul_dy hR (contDiff_dx hv) (contDiff_dx (contDiff_dy hv))
        (fun z hz => by rw [hx0 z hz, zero_mul])
      have hc : (fun z => dy (dx v) z * dx (dy v) z) =
          fun z => dx (dy v) z * dy (dx v) z := funext fun _ => mul_comm _ _
      rwa [hc] at h2
    have hstep3 : (fun z => dx (dy v) z * dy (dx v) z) = fun z => dx (dy v) z ^ 2 :=
      funext fun z => by rw [dx_dy_comm hv z, sq]
    rw [hstep1, hstep2, hstep3, neg_neg]
  have hint : ∀ g : ℂ → ℝ, ContDiff ℝ sm g → IntegrableOn g (Metric.ball z₀ R) := fun g hg =>
    ((cont_of_sm hg).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall
  have hL : (fun z => lap v z ^ 2) = fun z =>
      (dx (dx v) z ^ 2 + dy (dy v) z ^ 2) + 2 * (dx (dx v) z * dy (dy v) z) :=
    funext fun z => by unfold lap; ring
  have hH : (fun z => dx (dx v) z ^ 2 + 2 * dx (dy v) z ^ 2 + dy (dy v) z ^ 2) = fun z =>
      (dx (dx v) z ^ 2 + dy (dy v) z ^ 2) + 2 * dx (dy v) z ^ 2 := funext fun _ => by ring
  rw [hL, hH,
      integral_add (hint _ (((contDiff_dx (contDiff_dx hv)).pow 2).add ((contDiff_dy (contDiff_dy hv)).pow 2)))
        (hint _ (contDiff_const.mul ((contDiff_dx (contDiff_dx hv)).mul (contDiff_dy (contDiff_dy hv))))),
      integral_add (hint _ (((contDiff_dx (contDiff_dx hv)).pow 2).add ((contDiff_dy (contDiff_dy hv)).pow 2)))
        (hint _ (contDiff_const.mul ((contDiff_dx (contDiff_dy hv)).pow 2))),
      integral_const_mul, integral_const_mul, hcross]

/-- Universal bounds on first and second derivatives of `Real.smoothTransition`. -/
lemma exists_smoothTransition_bounds :
    ∃ M₁ M₂ : ℝ, 1 ≤ M₁ ∧ 1 ≤ M₂ ∧
      (∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M₁) ∧
      (∀ t : ℝ, |deriv (deriv Real.smoothTransition) t| ≤ M₂) := by
  have hcd : ContDiff ℝ sm Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le le_rfl
  have hd1_c : Continuous (deriv Real.smoothTransition) :=
    (hcd.of_le one_le_smTop).continuous_deriv le_rfl
  have hd2_cd : ContDiff ℝ 1 (deriv Real.smoothTransition) := by
    have heq : deriv Real.smoothTransition = fun t => fderiv ℝ Real.smoothTransition t 1 :=
      funext fun t => by
        have := ((hcd.differentiable smTop_ne_zero t).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_id t))
        exact this.deriv
    rw [heq]
    have hsm1 : (1 : WithTop ℕ∞) + 1 ≤ sm := two_le_smTop
    exact (hcd.fderiv_right hsm1).clm_apply contDiff_const
  have hd2_c : Continuous (deriv (deriv Real.smoothTransition)) :=
    hd2_cd.continuous_deriv le_rfl
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hd1_c.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hd2_c.continuousOn
  refine ⟨max 1 B₁, max 1 B₂, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · intro t
    by_cases h0 : t < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h0] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; linarith [le_max_left (1 : ℝ) B₁]
    · by_cases h1 : 1 < t
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds h1] with s hs
          exact Real.smoothTransition.one_of_one_le hs.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; linarith [le_max_left (1 : ℝ) B₁]
      · push Not at h0 h1
        have := hB₁ t ⟨h0, h1⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_right _ _)
  · intro t
    by_cases h0 : t < 0
    · have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h0] with s hs
        have hev2 : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hs] with u hu
          exact Real.smoothTransition.zero_of_nonpos hu.le
        rw [hev2.deriv_eq, deriv_const]
      rw [hev.deriv_eq, deriv_const, abs_zero]; linarith [le_max_left (1 : ℝ) B₂]
    · by_cases h1 : 1 < t
      · have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds h1] with s hs
          have hev2 : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp hs)] with u hu
            exact Real.smoothTransition.one_of_one_le hu.le
          rw [hev2.deriv_eq, deriv_const]
        rw [hev.deriv_eq, deriv_const, abs_zero]; linarith [le_max_left (1 : ℝ) B₂]
      · push Not at h0 h1
        have := hB₂ t ⟨h0, h1⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_right _ _)

/-- Explicit smooth radial cutoff equal to `1` on `closedBall z₀ ρ` and `0` outside `ball z₀ R`. -/
noncomputable def ballCut (z₀ : ℂ) (ρ R : ℝ) (z : ℂ) : ℝ :=
  let R' := ρ + 3 * (R - ρ) / 4
  Real.smoothTransition ((R' ^ 2 - ((z.re - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2)) / (R' ^ 2 - ρ ^ 2))

lemma contDiff_ballCut (z₀ : ℂ) (ρ R : ℝ) : ContDiff ℝ sm (ballCut z₀ ρ R) := by
  unfold ballCut
  have harg : ContDiff ℝ sm (fun z : ℂ =>
      ((ρ + 3 * (R - ρ) / 4) ^ 2 - ((z.re - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2)) /
      ((ρ + 3 * (R - ρ) / 4) ^ 2 - ρ ^ 2)) :=
    (contDiff_const.sub (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2))).div_const _
  exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le le_rfl).comp harg

lemma ballCut_bounds (z₀ : ℂ) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < R) :
    (∀ z, 0 ≤ ballCut z₀ ρ R z ∧ ballCut z₀ ρ R z ≤ 1) ∧
    (∀ z ∈ Metric.closedBall z₀ ρ, ballCut z₀ ρ R z = 1) ∧
    (∀ z, z ∉ Metric.ball z₀ R → ballCut z₀ ρ R z = 0) := by
  set R' := ρ + 3 * (R - ρ) / 4
  have hρR' : ρ < R' := by dsimp [R']; linarith
  have hR'R : R' < R := by dsimp [R']; linarith
  have hs_pos : 0 < R' ^ 2 - ρ ^ 2 := by nlinarith
  have hns : ∀ z : ℂ, (z.re - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2 = ‖z - z₀‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]; ring
  refine ⟨fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    unfold ballCut
    apply Real.smoothTransition.one_of_one_le
    rw [hns, le_div_iff₀ hs_pos]
    have hsq : ‖z - z₀‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg (z - z₀)]
    dsimp [R'] at *; linarith
  · intro z hz
    rw [Metric.mem_ball, Complex.dist_eq, not_lt] at hz
    unfold ballCut
    apply Real.smoothTransition.zero_of_nonpos
    rw [hns, div_nonpos_iff]; right
    exact ⟨by nlinarith, hs_pos.le⟩

private lemma radial_comp_derivs {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 : ℕ∞) φ)
    (z₀ : ℂ) (R' s : ℝ) (z : ℂ) :
    let arg : ℂ → ℝ := fun w => (R' ^ 2 - ((w.re - z₀.re) ^ 2 + (w.im - z₀.im) ^ 2)) / s
    let f : ℂ → ℝ := fun w => φ (arg w)
    dx f z = deriv φ (arg z) * (-(2 * (z.re - z₀.re)) / s) ∧
    dy f z = deriv φ (arg z) * (-(2 * (z.im - z₀.im)) / s) ∧
    dx (dx f) z = deriv (deriv φ) (arg z) * (-(2 * (z.re - z₀.re)) / s) ^ 2 +
      deriv φ (arg z) * (-2 / s) ∧
    dy (dy f) z = deriv (deriv φ) (arg z) * (-(2 * (z.im - z₀.im)) / s) ^ 2 +
      deriv φ (arg z) * (-2 / s) := by
  intro arg f
  have hd : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hdd : Differentiable ℝ (deriv φ) := by
    have hcd1 : ContDiff ℝ (1 : ℕ∞) (deriv φ) := by
      have heq : deriv φ = fun t => fderiv ℝ φ t 1 :=
        funext fun t => ((hd t).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).deriv
      rw [heq]
      exact (hφ.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ (2 : ℕ∞))).clm_apply contDiff_const
    exact hcd1.differentiable one_ne_zero
  have harg_x : HasDerivAt (fun t : ℝ => arg (z + (t : ℂ))) (-(2 * (z.re - z₀.re)) / s) 0 := by
    have ha : HasDerivAt (fun t : ℝ => z.re + t - z₀.re) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add z.re).sub_const z₀.re
    have h1 : HasDerivAt (fun t : ℝ => (z.re + t - z₀.re) ^ 2) (2 * (z.re - z₀.re)) 0 :=
      ((ha.mul ha).congr_of_eventuallyEq (Eventually.of_forall fun t => sq _)).congr_deriv (by ring)
    have h2 := ((hasDerivAt_const (0 : ℝ) (R' ^ 2)).sub (h1.add_const ((z.im - z₀.im) ^ 2))).div_const s
    exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [arg]; simp)).congr_deriv (by ring)
  have harg_y : HasDerivAt (fun t : ℝ => arg (z + Complex.I * (t : ℂ))) (-(2 * (z.im - z₀.im)) / s) 0 := by
    have ha : HasDerivAt (fun t : ℝ => z.im + t - z₀.im) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add z.im).sub_const z₀.im
    have h1 : HasDerivAt (fun t : ℝ => (z.im + t - z₀.im) ^ 2) (2 * (z.im - z₀.im)) 0 :=
      ((ha.mul ha).congr_of_eventuallyEq (Eventually.of_forall fun t => sq _)).congr_deriv (by ring)
    have h2 := ((hasDerivAt_const (0 : ℝ) (R' ^ 2)).sub (h1.const_add ((z.re - z₀.re) ^ 2))).div_const s
    exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [arg]; simp)).congr_deriv (by ring)
  have hdx_all : ∀ w : ℂ, dx f w = deriv φ (arg w) * (-(2 * (w.re - z₀.re)) / s) := fun w => by
    have hax : HasDerivAt (fun t : ℝ => arg (w + (t : ℂ))) (-(2 * (w.re - z₀.re)) / s) 0 := by
      have ha : HasDerivAt (fun t : ℝ => w.re + t - z₀.re) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add w.re).sub_const z₀.re
      have h1 : HasDerivAt (fun t : ℝ => (w.re + t - z₀.re) ^ 2) (2 * (w.re - z₀.re)) 0 :=
        ((ha.mul ha).congr_of_eventuallyEq (Eventually.of_forall fun t => sq _)).congr_deriv (by ring)
      have h2 := ((hasDerivAt_const (0 : ℝ) (R' ^ 2)).sub (h1.add_const ((w.im - z₀.im) ^ 2))).div_const s
      exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [arg]; simp)).congr_deriv (by ring)
    have h0 : arg (w + ((0 : ℝ) : ℂ)) = arg w := by simp
    have hder := (HasDerivAt.comp 0 (h0.symm ▸ (hd (arg w)).hasDerivAt) hax).deriv
    rw [h0] at hder; exact hder
  have hdy_all : ∀ w : ℂ, dy f w = deriv φ (arg w) * (-(2 * (w.im - z₀.im)) / s) := fun w => by
    have hay : HasDerivAt (fun t : ℝ => arg (w + Complex.I * (t : ℂ))) (-(2 * (w.im - z₀.im)) / s) 0 := by
      have ha : HasDerivAt (fun t : ℝ => w.im + t - z₀.im) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add w.im).sub_const z₀.im
      have h1 : HasDerivAt (fun t : ℝ => (w.im + t - z₀.im) ^ 2) (2 * (w.im - z₀.im)) 0 :=
        ((ha.mul ha).congr_of_eventuallyEq (Eventually.of_forall fun t => sq _)).congr_deriv (by ring)
      have h2 := ((hasDerivAt_const (0 : ℝ) (R' ^ 2)).sub (h1.const_add ((w.re - z₀.re) ^ 2))).div_const s
      exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [arg]; simp)).congr_deriv (by ring)
    have h0 : arg (w + Complex.I * ((0 : ℝ) : ℂ)) = arg w := by simp
    have hder := (HasDerivAt.comp 0 (h0.symm ▸ (hd (arg w)).hasDerivAt) hay).deriv
    rw [h0] at hder; exact hder
  refine ⟨hdx_all z, hdy_all z, ?_, ?_⟩
  · have h0 : arg (z + ((0 : ℝ) : ℂ)) = arg z := by simp
    have h1 := HasDerivAt.comp 0 (h0.symm ▸ (hdd (arg z)).hasDerivAt) harg_x
    have h2 : HasDerivAt (fun t : ℝ => -(2 * (z.re + t - z₀.re)) / s) (-2 / s) 0 := by
      have ha : HasDerivAt (fun t : ℝ => 2 * (z.re + t - z₀.re)) 2 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add z.re).sub_const z₀.re).const_mul 2
      exact ha.neg.div_const s
    have hder := (h1.mul h2).deriv
    have heq : (fun t : ℝ => dx f (z + (t : ℂ))) =
        (deriv φ ∘ fun u : ℝ => arg (z + (u : ℂ))) * (fun t : ℝ => -(2 * (z.re + t - z₀.re)) / s) :=
      funext fun t => by rw [hdx_all]; simp [Complex.add_re]
    change deriv (fun t : ℝ => dx f (z + (t : ℂ))) 0 = _
    rw [heq, hder]; simp [sq, mul_assoc]
  · have h0 : arg (z + Complex.I * ((0 : ℝ) : ℂ)) = arg z := by simp
    have h1 := HasDerivAt.comp 0 (h0.symm ▸ (hdd (arg z)).hasDerivAt) harg_y
    have h2 : HasDerivAt (fun t : ℝ => -(2 * (z.im + t - z₀.im)) / s) (-2 / s) 0 := by
      have ha : HasDerivAt (fun t : ℝ => 2 * (z.im + t - z₀.im)) 2 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add z.im).sub_const z₀.im).const_mul 2
      exact ha.neg.div_const s
    have hder := (h1.mul h2).deriv
    have heq : (fun t : ℝ => dy f (z + Complex.I * (t : ℂ))) =
        (deriv φ ∘ fun u : ℝ => arg (z + Complex.I * (u : ℂ))) * (fun t : ℝ => -(2 * (z.im + t - z₀.im)) / s) :=
      funext fun t => by rw [hdy_all]; simp [Complex.add_im]
    change deriv (fun t : ℝ => dy f (z + Complex.I * (t : ℂ))) 0 = _
    rw [heq, hder]; simp [sq, mul_assoc]

lemma exists_ballCut_deriv_bounds :
    ∃ C_cut : ℝ, 1 ≤ C_cut ∧ ∀ (z₀ : ℂ) {ρ R : ℝ}, 0 ≤ ρ → ρ < R →
      let δ := R - ρ
      (∀ z, |dx (ballCut z₀ ρ R) z| ≤ C_cut / δ ∧ |dy (ballCut z₀ ρ R) z| ≤ C_cut / δ) ∧
      (∀ z, |lap (ballCut z₀ ρ R) z| ≤ C_cut / δ ^ 2) := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hd1, hd2⟩ := exists_smoothTransition_bounds
  refine ⟨16 * (M₁ + M₂), by linarith, ?_⟩
  intro z₀ ρ R hρ hlt
  set δ := R - ρ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set R' := ρ + 3 * δ / 4
  have hR'_pos : 0 < R' := by dsimp [R']; linarith
  set s := R' ^ 2 - ρ ^ 2
  have hs_eq : s = (R' + ρ) * (3 * δ / 4) := by dsimp [s, R']; ring
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  have h2R'_s : 2 * R' / s ≤ 8 / (3 * δ) := by
    rw [div_le_div_iff₀ hs_pos (by positivity), hs_eq]; nlinarith
  have h2_s : 2 / s ≤ 32 / (9 * δ ^ 2) := by
    have hRρ : 3 * δ / 4 ≤ R' + ρ := by dsimp [R']; linarith
    rw [div_le_div_iff₀ hs_pos (by positivity), hs_eq]; nlinarith
  set arg : ℂ → ℝ := fun z => (R' ^ 2 - ((z.re - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2)) / s
  have hbc : ballCut z₀ ρ R = fun w => Real.smoothTransition (arg w) := by
    funext w; unfold ballCut; dsimp only [arg, s, R', δ]
  have hst2 : ContDiff ℝ (2 : ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff (n := (2 : ℕ∞))
  have hder := fun z => radial_comp_derivs hst2 z₀ R' s z
  have hdx_eq : ∀ z, dx (ballCut z₀ ρ R) z =
      deriv Real.smoothTransition (arg z) * (-(2 * (z.re - z₀.re)) / s) := fun z => by
    rw [hbc]; exact (hder z).1
  have hdy_eq : ∀ z, dy (ballCut z₀ ρ R) z =
      deriv Real.smoothTransition (arg z) * (-(2 * (z.im - z₀.im)) / s) := fun z => by
    rw [hbc]; exact (hder z).2.1
  have hdx2_eq : ∀ z, dx (dx (ballCut z₀ ρ R)) z =
      deriv (deriv Real.smoothTransition) (arg z) * (-(2 * (z.re - z₀.re)) / s) ^ 2 +
      deriv Real.smoothTransition (arg z) * (-2 / s) := fun z => by
    rw [hbc]; exact (hder z).2.2.1
  have hdy2_eq : ∀ z, dy (dy (ballCut z₀ ρ R)) z =
      deriv (deriv Real.smoothTransition) (arg z) * (-(2 * (z.im - z₀.im)) / s) ^ 2 +
      deriv Real.smoothTransition (arg z) * (-2 / s) := fun z => by
    rw [hbc]; exact (hder z).2.2.2
  have harg_out : ∀ z, R' < ‖z - z₀‖ →
      deriv Real.smoothTransition (arg z) = 0 ∧
      deriv (deriv Real.smoothTransition) (arg z) = 0 := fun z hz => by
    have hlt0 : arg z < 0 := by
      dsimp [arg]; rw [div_neg_iff]; right
      have : (z.re - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2 = ‖z - z₀‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im]; ring
      exact ⟨by rw [this]; nlinarith, hs_pos⟩
    have hev : Real.smoothTransition =ᶠ[𝓝 (arg z)] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt0] with t ht
      exact Real.smoothTransition.zero_of_nonpos ht.le
    have hev2 : deriv Real.smoothTransition =ᶠ[𝓝 (arg z)] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt0] with t ht
      have hev3 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with u hu
        exact Real.smoothTransition.zero_of_nonpos hu.le
      rw [hev3.deriv_eq, deriv_const]
    exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hev2.deriv_eq, deriv_const]⟩
  have hcoord : ∀ z, ‖z - z₀‖ ≤ R' →
      |z.re - z₀.re| ≤ R' ∧ |z.im - z₀.im| ≤ R' := fun z hz =>
    ⟨(Complex.abs_re_le_norm (z - z₀)).trans hz, (Complex.abs_im_le_norm (z - z₀)).trans hz⟩
  constructor
  · intro z
    by_cases hz : R' < ‖z - z₀‖
    · obtain ⟨h0, _⟩ := harg_out z hz
      rw [hdx_eq, hdy_eq, h0, zero_mul, zero_mul, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · push Not at hz
      obtain ⟨hre, him⟩ := hcoord z hz
      constructor
      · rw [hdx_eq, abs_mul, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hs_pos]
        calc |deriv Real.smoothTransition (arg z)| * (2 * |z.re - z₀.re| / s)
            ≤ M₁ * (2 * R' / s) := by gcongr; exact hd1 _
          _ ≤ M₁ * (8 / (3 * δ)) := by gcongr
          _ ≤ 16 * (M₁ + M₂) / δ := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hδ]; nlinarith
      · rw [hdy_eq, abs_mul, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hs_pos]
        calc |deriv Real.smoothTransition (arg z)| * (2 * |z.im - z₀.im| / s)
            ≤ M₁ * (2 * R' / s) := by gcongr; exact hd1 _
          _ ≤ M₁ * (8 / (3 * δ)) := by gcongr
          _ ≤ 16 * (M₁ + M₂) / δ := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hδ]; nlinarith
  · intro z
    by_cases hz : R' < ‖z - z₀‖
    · obtain ⟨h0, h00⟩ := harg_out z hz
      unfold lap; rw [hdx2_eq, hdy2_eq, h0, h00]; simp; positivity
    · push Not at hz
      obtain ⟨hre, him⟩ := hcoord z hz
      have hterm1 : |deriv (deriv Real.smoothTransition) (arg z)| *
          ((2 * |z.re - z₀.re| / s) ^ 2) ≤ M₂ * (8 / (3 * δ)) ^ 2 := by
        calc _ ≤ M₂ * (2 * R' / s) ^ 2 := by gcongr; exact hd2 _
          _ ≤ M₂ * (8 / (3 * δ)) ^ 2 := by gcongr
      have hterm2 : |deriv (deriv Real.smoothTransition) (arg z)| *
          ((2 * |z.im - z₀.im| / s) ^ 2) ≤ M₂ * (8 / (3 * δ)) ^ 2 := by
        calc _ ≤ M₂ * (2 * R' / s) ^ 2 := by gcongr; exact hd2 _
          _ ≤ M₂ * (8 / (3 * δ)) ^ 2 := by gcongr
      have hterm3 : |deriv Real.smoothTransition (arg z)| * (2 / s) ≤
          M₁ * (32 / (9 * δ ^ 2)) := by
        calc _ ≤ M₁ * (2 / s) := by gcongr; exact hd1 _
          _ ≤ M₁ * (32 / (9 * δ ^ 2)) := by gcongr
      have hbd1 : |dx (dx (ballCut z₀ ρ R)) z| ≤
          M₂ * (8 / (3 * δ)) ^ 2 + M₁ * (32 / (9 * δ ^ 2)) := by
        rw [hdx2_eq]
        calc _ ≤ |deriv (deriv Real.smoothTransition) (arg z) * (-(2 * (z.re - z₀.re)) / s) ^ 2| +
              |deriv Real.smoothTransition (arg z) * (-2 / s)| := abs_add_le _ _
          _ = |deriv (deriv Real.smoothTransition) (arg z)| * (2 * |z.re - z₀.re| / s) ^ 2 +
              |deriv Real.smoothTransition (arg z)| * (2 / s) := by
              rw [abs_mul, abs_pow, abs_div, abs_neg, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs_pos,
                  abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_pos hs_pos]
          _ ≤ _ := add_le_add hterm1 hterm3
      have hbd2 : |dy (dy (ballCut z₀ ρ R)) z| ≤
          M₂ * (8 / (3 * δ)) ^ 2 + M₁ * (32 / (9 * δ ^ 2)) := by
        rw [hdy2_eq]
        calc _ ≤ |deriv (deriv Real.smoothTransition) (arg z) * (-(2 * (z.im - z₀.im)) / s) ^ 2| +
              |deriv Real.smoothTransition (arg z) * (-2 / s)| := abs_add_le _ _
          _ = |deriv (deriv Real.smoothTransition) (arg z)| * (2 * |z.im - z₀.im| / s) ^ 2 +
              |deriv Real.smoothTransition (arg z)| * (2 / s) := by
              rw [abs_mul, abs_pow, abs_div, abs_neg, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs_pos,
                  abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_pos hs_pos]
          _ ≤ _ := add_le_add hterm2 hterm3
      unfold lap
      calc |dx (dx (ballCut z₀ ρ R)) z + dy (dy (ballCut z₀ ρ R)) z|
          ≤ |dx (dx (ballCut z₀ ρ R)) z| + |dy (dy (ballCut z₀ ρ R)) z| := abs_add_le _ _
        _ ≤ 2 * (M₂ * (8 / (3 * δ)) ^ 2 + M₁ * (32 / (9 * δ ^ 2))) := by linarith
        _ = (128 / 9 * M₂ + 64 / 9 * M₁) / δ ^ 2 := by ring
        _ ≤ 16 * (M₁ + M₂) / δ ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg δ)

/-- Caccioppoli `H¹` and `H²` interior elliptic estimates on concentric balls. -/
lemma exists_cacc_constants :
    ∃ C_c : ℝ, 1 ≤ C_c ∧ ∀ (z₀ : ℂ) {ρ R : ℝ}, 0 ≤ ρ → ρ < R →
      ∀ (v : ℂ → ℝ), ContDiff ℝ sm v →
      let δ := R - ρ
      (∫ z in Metric.ball z₀ ρ, (dx v z ^ 2 + dy v z ^ 2) ≤
        δ ^ 2 * (∫ z in Metric.ball z₀ R, lap v z ^ 2) +
        C_c / δ ^ 2 * (∫ z in Metric.ball z₀ R, v z ^ 2)) ∧
      (∫ z in Metric.ball z₀ ρ, (dx (dx v) z ^ 2 + 2 * dx (dy v) z ^ 2 + dy (dy v) z ^ 2) ≤
        4 * (∫ z in Metric.ball z₀ R, lap v z ^ 2) +
        C_c / δ ^ 2 * (∫ z in Metric.ball z₀ R, (dx v z ^ 2 + dy v z ^ 2)) +
        C_c / δ ^ 4 * (∫ z in Metric.ball z₀ R, v z ^ 2)) := by
  obtain ⟨K, hK1, hK⟩ := exists_ballCut_deriv_bounds
  refine ⟨1 + 16 * K ^ 2, by linarith [sq_nonneg K], ?_⟩
  intro z₀ ρ R hρ hlt v hv
  set δ := R - ρ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hR : 0 < R := by linarith
  set χ := ballCut z₀ ρ R
  have hχ : ContDiff ℝ sm χ := contDiff_ballCut z₀ ρ R
  obtain ⟨hχ01, hχ1, hχ0⟩ := ballCut_bounds z₀ hρ hlt
  obtain ⟨hχd1, hχd2⟩ := hK z₀ hρ hlt
  have hint : ∀ g : ℂ → ℝ, ContDiff ℝ sm g → IntegrableOn g (Metric.ball z₀ R) := fun g hg =>
    ((cont_of_sm hg).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall
  constructor
  · -- H¹ Caccioppoli: test `Δv` against `χ² v`
    have hzx : ∀ z, z ∉ Metric.ball z₀ R → (χ z ^ 2 * v z) * dx v z = 0 := fun z hz => by
      dsimp [χ]; rw [hχ0 z hz]; simp
    have hzy : ∀ z, z ∉ Metric.ball z₀ R → (χ z ^ 2 * v z) * dy v z = 0 := fun z hz => by
      dsimp [χ]; rw [hχ0 z hz]; simp
    have hibpx := integral_ball_mul_dx hR ((hχ.pow 2).mul hv) (contDiff_dx hv) hzx
    have hibpy := integral_ball_mul_dy hR ((hχ.pow 2).mul hv) (contDiff_dy hv) hzy
    have hprodx : ∀ z, dx (fun w => χ w ^ 2 * v w) z * dx v z =
        χ z ^ 2 * dx v z ^ 2 + 2 * χ z * v z * dx χ z * dx v z := fun z => by
      rw [dx_mul' (hχ.pow 2) hv z,
          show (fun w => χ w ^ 2) = fun w => χ w * χ w from funext fun _ => sq _,
          dx_mul' hχ hχ z]; ring
    have hprody : ∀ z, dy (fun w => χ w ^ 2 * v w) z * dy v z =
        χ z ^ 2 * dy v z ^ 2 + 2 * χ z * v z * dy χ z * dy v z := fun z => by
      rw [dy_mul' (hχ.pow 2) hv z,
          show (fun w => χ w ^ 2) = fun w => χ w * χ w from funext fun _ => sq _,
          dy_mul' hχ hχ z]; ring
    have hpt2 : ∀ z,
        χ z ^ 2 * (dx v z ^ 2 + dy v z ^ 2) ≤
        δ ^ 2 * lap v z ^ 2 + (1 + 8 * K ^ 2) / δ ^ 2 * v z ^ 2 +
        2 * (dx (fun w => χ w ^ 2 * v w) z * dx v z + dy (fun w => χ w ^ 2 * v w) z * dy v z +
             χ z ^ 2 * v z * lap v z) := fun z => by
      have h1 : -2 * (χ z ^ 2 * v z * lap v z) ≤
          δ ^ 2 * (χ z ^ 2 * lap v z ^ 2) + 1 / δ ^ 2 * (χ z ^ 2 * v z ^ 2) := by
        have hsq := sq_nonneg (δ * χ z * lap v z + χ z * v z / δ)
        have : (δ * χ z * lap v z + χ z * v z / δ) ^ 2 =
            δ ^ 2 * (χ z ^ 2 * lap v z ^ 2) + 2 * (χ z ^ 2 * v z * lap v z) +
            1 / δ ^ 2 * (χ z ^ 2 * v z ^ 2) := by field_simp [hδ.ne']; ring
        linarith
      have hχsq : χ z ^ 2 ≤ 1 := by
        have h0 := (hχ01 z).1; have h1' := (hχ01 z).2
        change χ z ^ 2 ≤ 1; nlinarith
      have hgradχ : dx χ z ^ 2 + dy χ z ^ 2 ≤ 2 * K ^ 2 / δ ^ 2 := by
        have hx1 : dx χ z ^ 2 ≤ (K / δ) ^ 2 := by
          rw [← sq_abs (dx χ z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hχd1 z).1 2
        have hy1 : dy χ z ^ 2 ≤ (K / δ) ^ 2 := by
          rw [← sq_abs (dy χ z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hχd1 z).2 2
        rw [div_pow] at hx1 hy1
        have h2 : K ^ 2 / δ ^ 2 + K ^ 2 / δ ^ 2 = 2 * K ^ 2 / δ ^ 2 := by ring
        linarith
      have hx_am : -4 * (χ z * v z * dx χ z * dx v z) ≤
          χ z ^ 2 * dx v z ^ 2 + 4 * dx χ z ^ 2 * v z ^ 2 := by
        have := sq_nonneg (χ z * dx v z + 2 * dx χ z * v z); linarith
      have hy_am : -4 * (χ z * v z * dy χ z * dy v z) ≤
          χ z ^ 2 * dy v z ^ 2 + 4 * dy χ z ^ 2 * v z ^ 2 := by
        have := sq_nonneg (χ z * dy v z + 2 * dy χ z * v z); linarith
      have hl : dx (fun w => χ w ^ 2 * v w) z * dx v z + dy (fun w => χ w ^ 2 * v w) z * dy v z =
          χ z ^ 2 * (dx v z ^ 2 + dy v z ^ 2) +
          2 * (χ z * v z * dx χ z * dx v z) + 2 * (χ z * v z * dy χ z * dy v z) := by
        rw [hprodx z, hprody z]; ring
      have h1' : δ ^ 2 * (χ z ^ 2 * lap v z ^ 2) ≤ δ ^ 2 * lap v z ^ 2 :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hχsq) (sq_nonneg δ)
      have h2' : 1 / δ ^ 2 * (χ z ^ 2 * v z ^ 2) ≤ 1 / δ ^ 2 * v z ^ 2 :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hχsq) (by positivity)
      have h3' : 4 * (dx χ z ^ 2 + dy χ z ^ 2) * v z ^ 2 ≤ 8 * K ^ 2 / δ ^ 2 * v z ^ 2 := by
        calc 4 * (dx χ z ^ 2 + dy χ z ^ 2) * v z ^ 2
            ≤ 4 * (2 * K ^ 2 / δ ^ 2) * v z ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgradχ (by norm_num)) (sq_nonneg _)
          _ = 8 * K ^ 2 / δ ^ 2 * v z ^ 2 := by ring
      have hsum : (1 : ℝ) / δ ^ 2 + 8 * K ^ 2 / δ ^ 2 = (1 + 8 * K ^ 2) / δ ^ 2 := by ring
      have hsum' : 1 / δ ^ 2 * v z ^ 2 + 8 * K ^ 2 / δ ^ 2 * v z ^ 2 =
          (1 + 8 * K ^ 2) / δ ^ 2 * v z ^ 2 := by rw [← add_mul, hsum]
      have hdist : χ z ^ 2 * (dx v z ^ 2 + dy v z ^ 2) =
          χ z ^ 2 * dx v z ^ 2 + χ z ^ 2 * dy v z ^ 2 := by ring
      have hdist2 : 4 * (dx χ z ^ 2 + dy χ z ^ 2) * v z ^ 2 =
          4 * dx χ z ^ 2 * v z ^ 2 + 4 * dy χ z ^ 2 * v z ^ 2 := by ring
      linarith only [hl, hdist, hdist2, h1, h1', h2', hx_am, hy_am, h3', hsum']
    have hzero_int : ∫ z in Metric.ball z₀ R,
        (dx (fun w => χ w ^ 2 * v w) z * dx v z + dy (fun w => χ w ^ 2 * v w) z * dy v z +
         χ z ^ 2 * v z * lap v z) = 0 := by
      have hix := hint _ ((contDiff_dx ((hχ.pow 2).mul hv)).mul (contDiff_dx hv))
      have hiy := hint _ ((contDiff_dy ((hχ.pow 2).mul hv)).mul (contDiff_dy hv))
      have hix2 := hint _ (((hχ.pow 2).mul hv).mul (contDiff_dx (contDiff_dx hv)))
      have hiy2 := hint _ (((hχ.pow 2).mul hv).mul (contDiff_dy (contDiff_dy hv)))
      have hre : (fun z => dx (fun w => χ w ^ 2 * v w) z * dx v z +
          dy (fun w => χ w ^ 2 * v w) z * dy v z + χ z ^ 2 * v z * lap v z) =
          fun z => (dx (fun w => χ w ^ 2 * v w) z * dx v z + (χ z ^ 2 * v z) * dx (dx v) z) +
          (dy (fun w => χ w ^ 2 * v w) z * dy v z + (χ z ^ 2 * v z) * dy (dy v) z) :=
        funext fun z => by unfold lap; ring
      have hres := integral_add (μ := volume.restrict (Metric.ball z₀ R)) (hix.add hix2) (hiy.add hiy2)
      have hrx := integral_add (μ := volume.restrict (Metric.ball z₀ R)) hix hix2
      have hry := integral_add (μ := volume.restrict (Metric.ball z₀ R)) hiy hiy2
      dsimp only [Pi.add_apply] at hres hrx hry
      rw [hre, hres, hrx, hry, hibpx, hibpy]; ring
    have hstep1 : ∫ z in Metric.ball z₀ ρ, (dx v z ^ 2 + dy v z ^ 2) ≤
        ∫ z in Metric.ball z₀ R, χ z ^ 2 * (dx v z ^ 2 + dy v z ^ 2) := by
      have hle_eq : ∫ z in Metric.ball z₀ ρ, (dx v z ^ 2 + dy v z ^ 2) =
          ∫ z in Metric.ball z₀ ρ, χ z ^ 2 * (dx v z ^ 2 + dy v z ^ 2) :=
        setIntegral_congr_fun measurableSet_ball fun z hz => by
          rw [show χ z = 1 from hχ1 z (Metric.ball_subset_closedBall hz)]; simp
      rw [hle_eq]
      exact setIntegral_mono_set (hint _ ((hχ.pow 2).mul (((contDiff_dx hv).pow 2).add ((contDiff_dy hv).pow 2))))
        (Eventually.of_forall fun z => by positivity)
        (Eventually.of_forall fun _ hz => Metric.ball_subset_ball hlt.le hz)
    have hstep2 : ∫ z in Metric.ball z₀ R, χ z ^ 2 * (dx v z ^ 2 + dy v z ^ 2) ≤
        δ ^ 2 * (∫ z in Metric.ball z₀ R, lap v z ^ 2) +
        (1 + 8 * K ^ 2) / δ ^ 2 * (∫ z in Metric.ball z₀ R, v z ^ 2) := by
      have hi1 : IntegrableOn (fun z => δ ^ 2 * lap v z ^ 2) (Metric.ball z₀ R) volume :=
        hint _ (contDiff_const.mul ((contDiff_lap hv).pow 2))
      have hi2 : IntegrableOn (fun z => (1 + 8 * K ^ 2) / δ ^ 2 * v z ^ 2) (Metric.ball z₀ R) volume :=
        hint _ (contDiff_const.mul (hv.pow 2))
      have hRHS_int : IntegrableOn
          (fun z => δ ^ 2 * lap v z ^ 2 + (1 + 8 * K ^ 2) / δ ^ 2 * v z ^ 2)
          (Metric.ball z₀ R) volume := hi1.add hi2
      have hZ_int : IntegrableOn (fun z => 2 *
          (dx (fun w => χ w ^ 2 * v w) z * dx v z + dy (fun w => χ w ^ 2 * v w) z * dy v z +
           χ z ^ 2 * v z * lap v z)) (Metric.ball z₀ R) volume :=
        hint _ (contDiff_const.mul
          ((((contDiff_dx ((hχ.pow 2).mul hv)).mul (contDiff_dx hv)).add
            ((contDiff_dy ((hχ.pow 2).mul hv)).mul (contDiff_dy hv))).add
           (((hχ.pow 2).mul hv).mul (contDiff_lap hv))))
      have hmono := setIntegral_mono_on
        (hint _ ((hχ.pow 2).mul (((contDiff_dx hv).pow 2).add ((contDiff_dy hv).pow 2))))
        (hRHS_int.add hZ_int) measurableSet_ball (fun z _ => hpt2 z)
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add hRHS_int hZ_int, integral_const_mul, hzero_int, mul_zero, add_zero,
          integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hmono
      exact hmono
    have hcoeff : (1 + 8 * K ^ 2) / δ ^ 2 ≤ (1 + 16 * K ^ 2) / δ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [sq_nonneg K]) (sq_nonneg δ)
    have hv_nn : 0 ≤ ∫ z in Metric.ball z₀ R, v z ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
    have hmul_c := mul_le_mul_of_nonneg_right hcoeff hv_nn
    linarith
  · -- H² Caccioppoli: apply Bochner identity to `χ * v`
    have hχv : ContDiff ℝ sm (fun z => χ z * v z) := hχ.mul hv
    have hboch := integral_hess_sq_eq_lap_sq hR hχv (fun z hz => by dsimp [χ]; rw [hχ0 z hz, zero_mul])
    have hstep1 : ∫ z in Metric.ball z₀ ρ,
        (dx (dx v) z ^ 2 + 2 * dx (dy v) z ^ 2 + dy (dy v) z ^ 2) =
        ∫ z in Metric.ball z₀ ρ,
        (dx (dx (fun w => χ w * v w)) z ^ 2 + 2 * dx (dy (fun w => χ w * v w)) z ^ 2 +
         dy (dy (fun w => χ w * v w)) z ^ 2) := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have heq_on : ∀ w ∈ Metric.ball z₀ ρ, χ w * v w = v w := fun w hw => by
        dsimp [χ]; rw [hχ1 w (Metric.ball_subset_closedBall hw), one_mul]
      have hx_on : ∀ w ∈ Metric.ball z₀ ρ, dx (fun u => χ u * v u) w = dx v w := fun w hw =>
        dx_eq_of_eqOn Metric.isOpen_ball heq_on hw
      have hy_on : ∀ w ∈ Metric.ball z₀ ρ, dy (fun u => χ u * v u) w = dy v w := fun w hw =>
        dy_eq_of_eqOn Metric.isOpen_ball heq_on hw
      rw [dx_eq_of_eqOn Metric.isOpen_ball hx_on hz,
          dx_eq_of_eqOn Metric.isOpen_ball hy_on hz,
          dy_eq_of_eqOn Metric.isOpen_ball hy_on hz]
    have hstep2 : ∫ z in Metric.ball z₀ ρ,
        (dx (dx (fun w => χ w * v w)) z ^ 2 + 2 * dx (dy (fun w => χ w * v w)) z ^ 2 +
         dy (dy (fun w => χ w * v w)) z ^ 2) ≤
        ∫ z in Metric.ball z₀ R,
        (dx (dx (fun w => χ w * v w)) z ^ 2 + 2 * dx (dy (fun w => χ w * v w)) z ^ 2 +
         dy (dy (fun w => χ w * v w)) z ^ 2) :=
      setIntegral_mono_set
        (hint _ ((((contDiff_dx (contDiff_dx hχv)).pow 2).add
          (contDiff_const.mul ((contDiff_dx (contDiff_dy hχv)).pow 2))).add
          ((contDiff_dy (contDiff_dy hχv)).pow 2)))
        (Eventually.of_forall fun z => by positivity)
        (Eventually.of_forall fun _ hz => Metric.ball_subset_ball hlt.le hz)
    have hpt : ∀ z, lap (fun w => χ w * v w) z ^ 2 ≤
        4 * lap v z ^ 2 +
        (1 + 16 * K ^ 2) / δ ^ 2 * (dx v z ^ 2 + dy v z ^ 2) +
        (1 + 16 * K ^ 2) / δ ^ 4 * v z ^ 2 := fun z => by
      rw [lap_mul χ v hχ hv z]
      have hχsq : χ z ^ 2 ≤ 1 := by nlinarith [(hχ01 z).1, (hχ01 z).2]
      have hgradχ : dx χ z ^ 2 + dy χ z ^ 2 ≤ 2 * K ^ 2 / δ ^ 2 := by
        have hx1 : dx χ z ^ 2 ≤ (K / δ) ^ 2 := by
          rw [← sq_abs (dx χ z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hχd1 z).1 2
        have hy1 : dy χ z ^ 2 ≤ (K / δ) ^ 2 := by
          rw [← sq_abs (dy χ z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hχd1 z).2 2
        rw [div_pow] at hx1 hy1
        have h2 : K ^ 2 / δ ^ 2 + K ^ 2 / δ ^ 2 = 2 * K ^ 2 / δ ^ 2 := by ring
        linarith
      have hlapχ : lap χ z ^ 2 ≤ K ^ 2 / δ ^ 4 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hχd2 z) 2
        rw [sq_abs, div_pow, show (δ ^ 2) ^ 2 = δ ^ 4 by ring] at h1; exact h1
      have hcs : (dx χ z * dx v z + dy χ z * dy v z) ^ 2 ≤
          (dx χ z ^ 2 + dy χ z ^ 2) * (dx v z ^ 2 + dy v z ^ 2) := by
        nlinarith [sq_nonneg (dx χ z * dy v z - dy χ z * dx v z)]
      have h3 : (χ z * lap v z + 2 * (dx χ z * dx v z + dy χ z * dy v z) + lap χ z * v z) ^ 2 ≤
          4 * (χ z * lap v z) ^ 2 +
          8 * (dx χ z * dx v z + dy χ z * dy v z) ^ 2 +
          4 * (lap χ z * v z) ^ 2 := by
        have s1 := sq_nonneg (χ z * lap v z - (dx χ z * dx v z + dy χ z * dy v z))
        have s2 := sq_nonneg (lap χ z * v z - (dx χ z * dx v z + dy χ z * dy v z))
        have s3 := sq_nonneg (χ z * lap v z - lap χ z * v z)
        linarith
      have ht1 : 4 * (χ z * lap v z) ^ 2 ≤ 4 * lap v z ^ 2 := by
        nlinarith [sq_nonneg (lap v z)]
      have ht2 : 8 * (dx χ z * dx v z + dy χ z * dy v z) ^ 2 ≤
          (1 + 16 * K ^ 2) / δ ^ 2 * (dx v z ^ 2 + dy v z ^ 2) := by
        have hc : 8 * (2 * K ^ 2 / δ ^ 2) ≤ (1 + 16 * K ^ 2) / δ ^ 2 := by
          rw [show 8 * (2 * K ^ 2 / δ ^ 2) = 16 * K ^ 2 / δ ^ 2 by ring]
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg δ)
        calc 8 * (dx χ z * dx v z + dy χ z * dy v z) ^ 2
            ≤ 8 * ((dx χ z ^ 2 + dy χ z ^ 2) * (dx v z ^ 2 + dy v z ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs (by norm_num)
          _ = 8 * (dx χ z ^ 2 + dy χ z ^ 2) * (dx v z ^ 2 + dy v z ^ 2) := by ring
          _ ≤ 8 * (2 * K ^ 2 / δ ^ 2) * (dx v z ^ 2 + dy v z ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgradχ (by norm_num)) (by positivity)
          _ ≤ (1 + 16 * K ^ 2) / δ ^ 2 * (dx v z ^ 2 + dy v z ^ 2) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
      have ht3 : 4 * (lap χ z * v z) ^ 2 ≤ (1 + 16 * K ^ 2) / δ ^ 4 * v z ^ 2 := by
        have : 4 * (K ^ 2 / δ ^ 4) ≤ (1 + 16 * K ^ 2) / δ ^ 4 := by
          rw [show 4 * (K ^ 2 / δ ^ 4) = 4 * K ^ 2 / δ ^ 4 by ring]
          exact div_le_div_of_nonneg_right (by linarith [sq_nonneg K]) (by positivity)
        nlinarith [sq_nonneg (v z)]
      linarith
    have hj1 : IntegrableOn (fun z => 4 * lap v z ^ 2) (Metric.ball z₀ R) volume :=
      hint _ (contDiff_const.mul ((contDiff_lap hv).pow 2))
    have hj2 : IntegrableOn (fun z => (1 + 16 * K ^ 2) / δ ^ 2 * (dx v z ^ 2 + dy v z ^ 2))
        (Metric.ball z₀ R) volume :=
      hint _ (contDiff_const.mul (((contDiff_dx hv).pow 2).add ((contDiff_dy hv).pow 2)))
    have hj3 : IntegrableOn (fun z => (1 + 16 * K ^ 2) / δ ^ 4 * v z ^ 2)
        (Metric.ball z₀ R) volume :=
      hint _ (contDiff_const.mul (hv.pow 2))
    have hj12 : IntegrableOn
        (fun z => 4 * lap v z ^ 2 + (1 + 16 * K ^ 2) / δ ^ 2 * (dx v z ^ 2 + dy v z ^ 2))
        (Metric.ball z₀ R) volume := hj1.add hj2
    have hRHS_int : IntegrableOn
        (fun z => 4 * lap v z ^ 2 + (1 + 16 * K ^ 2) / δ ^ 2 * (dx v z ^ 2 + dy v z ^ 2) +
          (1 + 16 * K ^ 2) / δ ^ 4 * v z ^ 2)
        (Metric.ball z₀ R) volume := hj12.add hj3
    have hmono := setIntegral_mono_on (hint _ ((contDiff_lap hχv).pow 2)) hRHS_int
      measurableSet_ball fun z _ => hpt z
    rw [integral_add hj12 hj3, integral_add hj1 hj2,
        integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    dsimp only [lap] at hboch; linarith

/-- Scaled 2D Sobolev `L^∞` estimate from `H²` on a ball. -/
lemma ball_sobolev_linf {w : ℂ} {s : ℝ} (hs : 0 < s) {v : ℂ → ℝ} (hv : ContDiff ℝ sm v) :
    v w ^ 2 ≤
      4 / s ^ 2 * (∫ z in Metric.ball w s, v z ^ 2) +
      2 * (∫ z in Metric.ball w s, (dx v z ^ 2 + dy v z ^ 2)) +
      s ^ 2 * (∫ z in Metric.ball w s, dx (dy v) z ^ 2) := by
  let f : ℝ × ℝ → ℝ := fun p => v (w + (s : ℂ) * ⟨p.1, p.2⟩)
  let fx : ℝ × ℝ → ℝ := fun p => s * dx v (w + (s : ℂ) * ⟨p.1, p.2⟩)
  let fy : ℝ × ℝ → ℝ := fun p => s * dy v (w + (s : ℂ) * ⟨p.1, p.2⟩)
  let fxy : ℝ × ℝ → ℝ := fun p => s ^ 2 * dy (dx v) (w + (s : ℂ) * ⟨p.1, p.2⟩)
  have harg_c : Continuous (fun p : ℝ × ℝ => w + (s : ℂ) * ⟨p.1, p.2⟩) :=
    continuous_const.add (continuous_const.mul Complex.equivRealProdCLM.symm.continuous)
  have hfc : ContinuousOn f (Set.Icc (-1 / 2) (1 / 2) ×ˢ Set.Icc (-1 / 2) (1 / 2)) :=
    ((cont_of_sm hv).comp harg_c).continuousOn
  have hfxc : ContinuousOn fx (Set.Icc (-1 / 2) (1 / 2) ×ˢ Set.Icc (-1 / 2) (1 / 2)) :=
    (continuous_const.mul ((cont_of_sm (contDiff_dx hv)).comp harg_c)).continuousOn
  have hfyc : ContinuousOn fy (Set.Icc (-1 / 2) (1 / 2) ×ˢ Set.Icc (-1 / 2) (1 / 2)) :=
    (continuous_const.mul ((cont_of_sm (contDiff_dy hv)).comp harg_c)).continuousOn
  have hfxyc : ContinuousOn fxy (Set.Icc (-1 / 2) (1 / 2) ×ˢ Set.Icc (-1 / 2) (1 / 2)) :=
    (continuous_const.mul ((cont_of_sm (contDiff_dy (contDiff_dx hv))).comp harg_c)).continuousOn
  have hdx : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun t => f (t, y)) (fx (x, y)) x := fun x _ y _ => by
    have h1 := hasDerivAt_x hv (w + (s : ℂ) * ⟨0, y⟩) (s * x)
    have h2 := h1.comp x ((hasDerivAt_id x).const_mul s)
    have heq_p : (w + (s : ℂ) * ⟨0, y⟩) + ((s * x : ℝ) : ℂ) = w + (s : ℂ) * ⟨x, y⟩ := by
      apply Complex.ext <;> simp
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      dsimp [f]; congr 1; apply Complex.ext <;> simp)).congr_deriv (by
      dsimp [fx]; rw [heq_p]; ring)
  have hdy : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun t => f (x, t)) (fy (x, y)) y := fun x _ y _ => by
    have h1 := hasDerivAt_y hv (w + (s : ℂ) * ⟨x, 0⟩) (s * y)
    have h2 := h1.comp y ((hasDerivAt_id y).const_mul s)
    have heq_p : (w + (s : ℂ) * ⟨x, 0⟩) + Complex.I * ((s * y : ℝ) : ℂ) = w + (s : ℂ) * ⟨x, y⟩ := by
      apply Complex.ext <;> simp
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      dsimp [f]; congr 1; apply Complex.ext <;> simp)).congr_deriv (by
      dsimp [fy]; rw [heq_p]; ring)
  have hdxy : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun t => fx (x, t)) (fxy (x, y)) y := fun x _ y _ => by
    have h1 := hasDerivAt_y (contDiff_dx hv) (w + (s : ℂ) * ⟨x, 0⟩) (s * y)
    have h2 := (h1.comp y ((hasDerivAt_id y).const_mul s)).const_mul s
    have heq_p : (w + (s : ℂ) * ⟨x, 0⟩) + Complex.I * ((s * y : ℝ) : ℂ) = w + (s : ℂ) * ⟨x, y⟩ := by
      apply Complex.ext <;> simp
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      dsimp [fx]; congr 2; apply Complex.ext <;> simp)).congr_deriv (by
      dsimp [fxy]; rw [heq_p]; ring)
  have hsob := GeoMovingDisc.rect_sobolev_linf (by norm_num : (1 : ℝ) ≤ 1 / 2 - (-1 / 2))
    (by norm_num : (1 : ℝ) ≤ 1 / 2 - (-1 / 2)) hfc hfxc hfyc hfxyc hdx hdy hdxy
    0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩
  have h0 : f (0, 0) = v w := by
    change v (w + (s : ℂ) * (⟨0, 0⟩ : ℂ)) = v w
    rw [show (⟨0, 0⟩ : ℂ) = 0 from rfl, mul_zero, add_zero]
  rw [h0] at hsob
  -- Bound each scaled square integral by `s⁻²` times the ball integral
  have hcov : ∀ g : ℂ → ℝ, ContDiff ℝ sm g →
      (∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
        g (w + (s : ℂ) * ⟨x, y⟩) ^ 2) ≤
      (1 / s ^ 2) * ∫ z in Metric.ball w s, g z ^ 2 := fun g hg => by
    let Q := Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
    have hprod_eq :
        (∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
          g (w + (s : ℂ) * ⟨x, y⟩) ^ 2) =
        ∫ p : ℝ × ℝ in Q, g (w + (s : ℂ) * ⟨p.1, p.2⟩) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      have hrew : (fun x => ∫ y in (-1 / 2 : ℝ)..(1 / 2), g (w + (s : ℂ) * ⟨x, y⟩) ^ 2) =
          fun x => ∫ y in Set.Ioc (-1 / 2 : ℝ) (1 / 2), g (w + (s : ℂ) * ⟨x, y⟩) ^ 2 :=
        funext fun _ => intervalIntegral.integral_of_le (by norm_num)
      rw [hrew]
      have hint_p : IntegrableOn (fun p : ℝ × ℝ => g (w + (s : ℂ) * ⟨p.1, p.2⟩) ^ 2)
          (Set.Icc (-1 / 2) (1 / 2) ×ˢ Set.Icc (-1 / 2) (1 / 2)) (volume.prod volume) :=
        (((cont_of_sm hg).comp harg_c).pow 2).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      exact (setIntegral_prod _ (hint_p.mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))).symm
    rw [hprod_eq]
    let φ : ℝ × ℝ → ℂ := fun p => w + (s : ℂ) * ⟨p.1, p.2⟩
    let Q' : Set ℂ := φ '' Q
    have hQ'_sub : Q' ⊆ Metric.ball w s := by
      rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      rw [Metric.mem_ball, Complex.dist_eq]
      have h1 : (φ (x, y)) - w = (s : ℂ) * ⟨x, y⟩ := by dsimp [φ]; ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      have hxy : ‖(⟨x, y⟩ : ℂ)‖ < 1 := by
        have hns : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 < 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
          have : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
          nlinarith
        nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]
      nlinarith
    have hcov_var : ∫ p in Q, g (φ p) ^ 2 = (1 / s ^ 2) * ∫ z in Q', g z ^ 2 := by
      have h1 : ∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
          g (w + (s : ℂ) * ⟨x, y⟩) ^ 2 =
          (1 / s ^ 2) * ∫ u in (w.re - s / 2)..(w.re + s / 2),
            ∫ v' in (w.im - s / 2)..(w.im + s / 2), g ⟨u, v'⟩ ^ 2 := by
        have hinner : ∀ x : ℝ, (∫ y in (-1 / 2 : ℝ)..(1 / 2), g (w + (s : ℂ) * ⟨x, y⟩) ^ 2) =
            s⁻¹ * ∫ v' in (w.im - s / 2)..(w.im + s / 2), g ⟨w.re + s * x, v'⟩ ^ 2 := fun x => by
          have := intervalIntegral.integral_comp_mul_add (f := fun v' : ℝ => g ⟨w.re + s * x, v'⟩ ^ 2)
            (a := -1 / 2) (b := 1 / 2) (c := s) hs.ne' (d := w.im)
          have hrew : (fun y : ℝ => g ⟨w.re + s * x, s * y + w.im⟩ ^ 2) =
              fun y : ℝ => g (w + (s : ℂ) * ⟨x, y⟩) ^ 2 := funext fun y => by
            congr 2; apply Complex.ext <;> simp [add_comm]
          rw [hrew] at this
          rw [this, smul_eq_mul]
          congr 1; congr 1 <;> ring
        simp_rw [hinner, intervalIntegral.integral_const_mul]
        have hout := intervalIntegral.integral_comp_mul_add
          (f := fun u : ℝ => ∫ v' in (w.im - s / 2)..(w.im + s / 2), g ⟨u, v'⟩ ^ 2)
          (a := -1 / 2) (b := 1 / 2) (c := s) hs.ne' (d := w.re)
        have hrew : (fun x : ℝ => ∫ v' in (w.im - s / 2)..(w.im + s / 2), g ⟨s * x + w.re, v'⟩ ^ 2) =
            fun x : ℝ => ∫ v' in (w.im - s / 2)..(w.im + s / 2), g ⟨w.re + s * x, v'⟩ ^ 2 :=
          funext fun x => by congr 1; ext v'; congr 2; apply Complex.ext <;> simp [add_comm]
        rw [hrew] at hout
        rw [hout, smul_eq_mul]
        have : s⁻¹ * (s⁻¹ * ∫ u in (w.re - s / 2)..(w.re + s / 2),
            ∫ v' in (w.im - s / 2)..(w.im + s / 2), g ⟨u, v'⟩ ^ 2) =
            (1 / s ^ 2) * ∫ u in (w.re - s / 2)..(w.re + s / 2),
            ∫ v' in (w.im - s / 2)..(w.im + s / 2), g ⟨u, v'⟩ ^ 2 := by ring
        have hlo : s * (-1 / 2) + w.re = w.re - s / 2 := by ring
        have hhi : s * (1 / 2) + w.re = w.re + s / 2 := by ring
        rw [hlo, hhi]; exact this
      rw [← hprod_eq, h1]
      congr 1
      let S := Set.Ioc (w.re - s / 2) (w.re + s / 2) ×ˢ Set.Ioc (w.im - s / 2) (w.im + s / 2)
      have hS_eq : ∫ u in (w.re - s / 2)..(w.re + s / 2),
          ∫ v' in (w.im - s / 2)..(w.im + s / 2), g ⟨u, v'⟩ ^ 2 =
          ∫ p : ℝ × ℝ in S, g ⟨p.1, p.2⟩ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hrew : (fun u => ∫ v' in (w.im - s / 2)..(w.im + s / 2), g ⟨u, v'⟩ ^ 2) =
            fun u => ∫ v' in Set.Ioc (w.im - s / 2) (w.im + s / 2), g ⟨u, v'⟩ ^ 2 :=
          funext fun _ => intervalIntegral.integral_of_le (by linarith)
        rw [hrew]
        have hint_s : IntegrableOn (fun p : ℝ × ℝ => g ⟨p.1, p.2⟩ ^ 2)
            (Set.Icc (w.re - s / 2) (w.re + s / 2) ×ˢ Set.Icc (w.im - s / 2) (w.im + s / 2))
            (volume.prod volume) :=
          (((cont_of_sm hg).comp Complex.equivRealProdCLM.symm.continuous).pow 2).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)
        exact (setIntegral_prod _ (hint_s.mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))).symm
      rw [hS_eq]
      let e := Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv
      have hmp : MeasurePreserving (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) (volume.prod volume) volume :=
        Complex.volume_preserving_equiv_real_prod.symm
      have h2 := hmp.setIntegral_image_emb e.measurableEmbedding (fun z => g z ^ 2) S
      have him : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) '' S = Q' := by
        ext z; constructor
        · rintro ⟨⟨u, v'⟩, ⟨hu, hv'⟩, rfl⟩
          refine ⟨((u - w.re) / s, (v' - w.im) / s), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
          · rw [lt_div_iff₀ hs]; linarith [hu.1]
          · rw [div_le_iff₀ hs]; linarith [hu.2]
          · rw [lt_div_iff₀ hs]; linarith [hv'.1]
          · rw [div_le_iff₀ hs]; linarith [hv'.2]
          · dsimp [φ]; apply Complex.ext <;> simp [mul_div_cancel₀ _ hs.ne']
        · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
          refine ⟨(w.re + s * x, w.im + s * y), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
          · nlinarith [hx.1]
          · nlinarith [hx.2]
          · nlinarith [hy.1]
          · nlinarith [hy.2]
          · dsimp [φ]; apply Complex.ext <;> simp
      rw [him] at h2; exact h2.symm
    rw [hcov_var]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_mono_set
      (((cont_of_sm hg).pow 2).continuousOn.integrableOn_compact (isCompact_closedBall w s)
        |>.mono_set Metric.ball_subset_closedBall)
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hz => hQ'_sub hz)
  have h1 := hcov v hv
  have h2 := hcov (dx v) (contDiff_dx hv)
  have h3 := hcov (dy v) (contDiff_dy hv)
  have h4 := hcov (dy (dx v)) (contDiff_dy (contDiff_dx hv))
  have hfx_eq : (fun x y : ℝ => fx (x, y) ^ 2) = fun x y => s ^ 2 * dx v (w + (s : ℂ) * ⟨x, y⟩) ^ 2 :=
    funext fun _ => funext fun _ => by dsimp [fx]; ring
  have hfy_eq : (fun x y : ℝ => fy (x, y) ^ 2) = fun x y => s ^ 2 * dy v (w + (s : ℂ) * ⟨x, y⟩) ^ 2 :=
    funext fun _ => funext fun _ => by dsimp [fy]; ring
  have hfxy_eq : (fun x y : ℝ => fxy (x, y) ^ 2) =
      fun x y => s ^ 4 * dy (dx v) (w + (s : ℂ) * ⟨x, y⟩) ^ 2 :=
    funext fun _ => funext fun _ => by dsimp [fxy]; ring
  have hI_fx : (∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2), fx (x, y) ^ 2) ≤
      ∫ z in Metric.ball w s, dx v z ^ 2 := by
    have hrew : (fun x : ℝ => ∫ y in (-1 / 2 : ℝ)..(1 / 2), fx (x, y) ^ 2) =
        fun x : ℝ => s ^ 2 * ∫ y in (-1 / 2 : ℝ)..(1 / 2), dx v (w + (s : ℂ) * ⟨x, y⟩) ^ 2 :=
      funext fun x => by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext y; dsimp [fx]; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    calc s ^ 2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
            dx v (w + (s : ℂ) * ⟨x, y⟩) ^ 2
        ≤ s ^ 2 * ((1 / s ^ 2) * ∫ z in Metric.ball w s, dx v z ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
      _ = ∫ z in Metric.ball w s, dx v z ^ 2 := by field_simp [hs.ne']
  have hI_fy : (∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2), fy (x, y) ^ 2) ≤
      ∫ z in Metric.ball w s, dy v z ^ 2 := by
    have hrew : (fun x : ℝ => ∫ y in (-1 / 2 : ℝ)..(1 / 2), fy (x, y) ^ 2) =
        fun x : ℝ => s ^ 2 * ∫ y in (-1 / 2 : ℝ)..(1 / 2), dy v (w + (s : ℂ) * ⟨x, y⟩) ^ 2 :=
      funext fun x => by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext y; dsimp [fy]; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    calc s ^ 2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
            dy v (w + (s : ℂ) * ⟨x, y⟩) ^ 2
        ≤ s ^ 2 * ((1 / s ^ 2) * ∫ z in Metric.ball w s, dy v z ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg s)
      _ = ∫ z in Metric.ball w s, dy v z ^ 2 := by field_simp [hs.ne']
  have hI_fxy : (∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2), fxy (x, y) ^ 2) ≤
      s ^ 2 * ∫ z in Metric.ball w s, dx (dy v) z ^ 2 := by
    have hrew : (fun x : ℝ => ∫ y in (-1 / 2 : ℝ)..(1 / 2), fxy (x, y) ^ 2) =
        fun x : ℝ => s ^ 4 * ∫ y in (-1 / 2 : ℝ)..(1 / 2), dy (dx v) (w + (s : ℂ) * ⟨x, y⟩) ^ 2 :=
      funext fun x => by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext y; dsimp [fxy]; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    have hcomm : (fun z => dy (dx v) z ^ 2) = fun z => dx (dy v) z ^ 2 :=
      funext fun z => by rw [dx_dy_comm hv z]
    calc s ^ 4 * ∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2),
            dy (dx v) (w + (s : ℂ) * ⟨x, y⟩) ^ 2
        ≤ s ^ 4 * ((1 / s ^ 2) * ∫ z in Metric.ball w s, dy (dx v) z ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = s ^ 2 * ∫ z in Metric.ball w s, dx (dy v) z ^ 2 := by rw [hcomm]; field_simp [hs.ne']
  have hgrad_add : (∫ z in Metric.ball w s, dx v z ^ 2) + (∫ z in Metric.ball w s, dy v z ^ 2) =
      ∫ z in Metric.ball w s, (dx v z ^ 2 + dy v z ^ 2) :=
    (integral_add
      (((cont_of_sm (contDiff_dx hv)).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall w s) |>.mono_set Metric.ball_subset_closedBall)
      (((cont_of_sm (contDiff_dy hv)).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall w s) |>.mono_set Metric.ball_subset_closedBall)).symm
  have h0' : 4 * (1 / s ^ 2 * ∫ z in Metric.ball w s, v z ^ 2) =
      4 / s ^ 2 * ∫ z in Metric.ball w s, v z ^ 2 := by ring
  change v w ^ 2 ≤ (((4 * ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ t in (-1 / 2 : ℝ)..(1 / 2), v (w + (s : ℂ) * ⟨u, t⟩) ^ 2) +
      2 * ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ t in (-1 / 2 : ℝ)..(1 / 2), fy (u, t) ^ 2) +
      2 * ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ t in (-1 / 2 : ℝ)..(1 / 2), fx (u, t) ^ 2) +
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ t in (-1 / 2 : ℝ)..(1 / 2), fxy (u, t) ^ 2 at hsob
  linarith

/-- Uniform `L^∞` bound on `ball z₀ ρ` from `H²` on `ball z₀ R` (`s = R - ρ`). -/
lemma disc_sobolev_linf {z₀ : ℂ} {ρ R : ℝ} (hlt : ρ < R) {v : ℂ → ℝ} (hv : ContDiff ℝ sm v) :
    let s := R - ρ
    ∀ w ∈ Metric.ball z₀ ρ,
      v w ^ 2 ≤
        4 / s ^ 2 * (∫ z in Metric.ball z₀ R, v z ^ 2) +
        2 * (∫ z in Metric.ball z₀ R, (dx v z ^ 2 + dy v z ^ 2)) +
        s ^ 2 * (∫ z in Metric.ball z₀ R, dx (dy v) z ^ 2) := by
  intro s w hw
  have hs : 0 < s := by dsimp [s]; linarith
  have hsub : Metric.ball w s ⊆ Metric.ball z₀ R := fun z hz => by
    rw [Metric.mem_ball] at hw hz ⊢
    linarith [dist_triangle z w z₀]
  have h0 := ball_sobolev_linf hs hv (w := w)
  have hint : ∀ g : ℂ → ℝ, ContDiff ℝ sm g → IntegrableOn g (Metric.ball z₀ R) := fun g hg =>
    ((cont_of_sm hg).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ R)).mono_set Metric.ball_subset_closedBall
  have h1 := setIntegral_mono_set (hint _ (hv.pow 2))
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hz => hsub hz)
  have h2 := setIntegral_mono_set (hint _ (((contDiff_dx hv).pow 2).add ((contDiff_dy hv).pow 2)))
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ hz => hsub hz)
  have h3 := setIntegral_mono_set (hint _ ((contDiff_dx (contDiff_dy hv)).pow 2))
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hz => hsub hz)
  have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / s ^ 2)
  have h3' := mul_le_mul_of_nonneg_left h3 (sq_nonneg s)
  linarith

/-- Iterated coordinate derivative `∂_x^p ∂_y^q f`. -/
noncomputable def iterD (p q : ℕ) (f : ℂ → ℝ) : ℂ → ℝ :=
  Nat.rec (Nat.rec f (fun _ g => dy g) q) (fun _ g => dx g) p

lemma contDiff_iterD (p q : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    ContDiff ℝ sm (iterD p q f) := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => exact hf
    | succ q ih => exact contDiff_dy ih
  | succ p ih => exact contDiff_dx (ih q)

lemma iterD_dx_comm (p q : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    iterD (p + 1) q f = iterD p q (dx f) := by
  induction p with
  | zero =>
    induction q with
    | zero => rfl
    | succ q ih =>
      funext z
      change dx (dy (iterD 0 q f)) z = dy (iterD 0 q (dx f)) z
      rw [dx_dy_comm (contDiff_iterD 0 q hf) z, ← ih]
      rfl
  | succ p ih =>
    funext z
    change dx (iterD (p + 1) q f) z = dx (iterD p q (dx f)) z
    rw [ih]

lemma iterD_dy_comm (p q : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    dy (iterD p q f) = iterD p (q + 1) f := by
  induction p with
  | zero => rfl
  | succ p ih =>
    funext z
    change dy (dx (iterD p q f)) z = dx (iterD p (q + 1) f) z
    rw [← dx_dy_comm (contDiff_iterD p q hf) z, ih]

lemma iterD_dx (p q : ℕ) {f : ℂ → ℝ} (_hf : ContDiff ℝ sm f) :
    dx (iterD p q f) = iterD (p + 1) q f := rfl

lemma iterD_lap_comm (p q : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    lap (iterD p q f) = iterD p q (lap f) := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rfl
    | succ q ih =>
      funext z
      change dx (dx (dy (iterD 0 q f))) z + dy (dy (dy (iterD 0 q f))) z =
        dy (iterD 0 q (lap f)) z
      rw [← ih]
      have hg := contDiff_iterD 0 q hf
      have h1 : dx (dx (dy (iterD 0 q f))) z = dy (dx (dx (iterD 0 q f))) z := by
        rw [show dx (dy (iterD 0 q f)) = dy (dx (iterD 0 q f)) from funext (dx_dy_comm hg)]
        exact dx_dy_comm (contDiff_dx hg) z
      rw [h1, ← dy_add (contDiff_dx (contDiff_dx hg)) (contDiff_dy (contDiff_dy hg))]
      rfl
  | succ p ih =>
    funext z
    change dx (dx (dx (iterD p q f))) z + dy (dy (dx (iterD p q f))) z =
      dx (iterD p q (lap f)) z
    rw [← ih]
    have hg := contDiff_iterD p q hf
    have h1 : dy (dy (dx (iterD p q f))) z = dx (dy (dy (iterD p q f))) z := by
      rw [show dy (dx (iterD p q f)) = dx (dy (iterD p q f)) from
          funext fun w => (dx_dy_comm hg w).symm]
      exact (dx_dy_comm (contDiff_dy hg) z).symm
    rw [h1, ← dx_add (contDiff_dx (contDiff_dx hg)) (contDiff_dy (contDiff_dy hg))]
    rfl

lemma iterD_add (p q : ℕ) {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) :
    iterD p q (fun z => f z + g z) = fun z => iterD p q f z + iterD p q g z := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rfl
    | succ q ih =>
      funext z; change dy (iterD 0 q (fun w => f w + g w)) z = _
      rw [ih]; exact dy_add (contDiff_iterD 0 q hf) (contDiff_iterD 0 q hg) z
  | succ p ih =>
    funext z; change dx (iterD p q (fun w => f w + g w)) z = _
    rw [ih]; exact dx_add (contDiff_iterD p q hf) (contDiff_iterD p q hg) z

lemma iterD_sub (p q : ℕ) {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) :
    iterD p q (fun z => f z - g z) = fun z => iterD p q f z - iterD p q g z := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rfl
    | succ q ih =>
      funext z; change dy (iterD 0 q (fun w => f w - g w)) z = _
      rw [ih]; exact dy_sub (contDiff_iterD 0 q hf) (contDiff_iterD 0 q hg) z
  | succ p ih =>
    funext z; change dx (iterD p q (fun w => f w - g w)) z = _
    rw [ih]; exact dx_sub (contDiff_iterD p q hf) (contDiff_iterD p q hg) z

lemma iterD_const_mul (p q : ℕ) (c : ℝ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    iterD p q (fun z => c * f z) = fun z => c * iterD p q f z := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rfl
    | succ q ih =>
      funext z; change dy (iterD 0 q (fun w => c * f w)) z = _
      rw [ih]; exact dy_const_mul c (contDiff_iterD 0 q hf) z
  | succ p ih =>
    funext z; change dx (iterD p q (fun w => c * f w)) z = _
    rw [ih]; exact dx_const_mul c (contDiff_iterD p q hf) z

lemma iterD_neg (p q : ℕ) {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) :
    iterD p q (fun z => -f z) = fun z => -iterD p q f z := by
  have := iterD_const_mul p q (-1) hf; simpa using this

/-- Leibniz rule for `iterD`. -/
lemma iterD_mul (p q : ℕ) {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (z : ℂ) :
    iterD p q (fun w => f w * g w) z =
      ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
        (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
        iterD i j f z * iterD (p - i) (q - j) g z := by
  induction p generalizing q z with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.sub_zero]
    induction q generalizing z with
    | zero => simp [iterD]
    | succ q ih =>
      change dy (iterD 0 q (fun w => f w * g w)) z = _
      rw [funext ih]
      have hterm : ∀ j, ContDiff ℝ sm (fun w =>
          (Nat.choose q j : ℝ) * iterD 0 j f w * iterD 0 (q - j) g w) := fun j =>
        (contDiff_const.mul (contDiff_iterD 0 j hf)).mul (contDiff_iterD 0 (q - j) hg)
      have hsum_dy : ∀ (s : Finset ℕ),
          dy (fun w => ∑ j ∈ s, (Nat.choose q j : ℝ) * iterD 0 j f w * iterD 0 (q - j) g w) z =
          ∑ j ∈ s, dy (fun w => (Nat.choose q j : ℝ) * iterD 0 j f w * iterD 0 (q - j) g w) z := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [dy, deriv_const]
        | @insert a s ha ihs =>
          simp_rw [Finset.sum_insert ha]
          rw [dy_add (hterm a) (ContDiff.sum fun j _ => hterm j), ihs]
      rw [hsum_dy]
      have hdy_t : ∀ j ∈ Finset.range (q + 1),
          dy (fun w => (Nat.choose q j : ℝ) * iterD 0 j f w * iterD 0 (q - j) g w) z =
          (Nat.choose q j : ℝ) * iterD 0 (j + 1) f z * iterD 0 (q - j) g z +
          (Nat.choose q j : ℝ) * iterD 0 j f z * iterD 0 (q - j + 1) g z := fun j _ => by
        rw [dy_mul' (contDiff_const.mul (contDiff_iterD 0 j hf)) (contDiff_iterD 0 (q - j) hg),
            dy_const_mul _ (contDiff_iterD 0 j hf)]
        change ((Nat.choose q j : ℝ) * iterD 0 (j + 1) f z) * iterD 0 (q - j) g z +
          ((Nat.choose q j : ℝ) * iterD 0 j f z) * iterD 0 (q - j + 1) g z = _
        ring
      rw [Finset.sum_congr rfl hdy_t, Finset.sum_add_distrib]
      have h1 : ∑ j ∈ Finset.range (q + 1),
          (Nat.choose q j : ℝ) * iterD 0 (j + 1) f z * iterD 0 (q - j) g z =
          ∑ j ∈ Finset.range (q + 1),
          (Nat.choose q j : ℝ) * iterD 0 (j + 1) f z * iterD 0 (q + 1 - (j + 1)) g z := by
        refine Finset.sum_congr rfl fun j _ => by
          rw [show q + 1 - (j + 1) = q - j by omega]
      rw [h1, Finset.sum_range_succ' (fun j =>
          (Nat.choose (q + 1) j : ℝ) * iterD 0 j f z * iterD 0 (q + 1 - j) g z) (q + 1)]
      rw [Finset.sum_range_succ' (fun j =>
          (Nat.choose q j : ℝ) * iterD 0 j f z * iterD 0 (q - j + 1) g z) q]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have h2 : ∑ j ∈ Finset.range q,
          (Nat.choose q (j + 1) : ℝ) * iterD 0 (j + 1) f z * iterD 0 (q - (j + 1) + 1) g z +
          ∑ j ∈ Finset.range (q + 1),
          (Nat.choose q j : ℝ) * iterD 0 (j + 1) f z * iterD 0 (q + 1 - (j + 1)) g z =
          ∑ j ∈ Finset.range (q + 1),
          (Nat.choose (q + 1) (j + 1) : ℝ) * iterD 0 (j + 1) f z * iterD 0 (q + 1 - (j + 1)) g z := by
        rw [Finset.sum_range_succ (fun j =>
            (Nat.choose q j : ℝ) * iterD 0 (j + 1) f z * iterD 0 (q + 1 - (j + 1)) g z) q,
            Finset.sum_range_succ (fun j =>
            (Nat.choose (q + 1) (j + 1) : ℝ) * iterD 0 (j + 1) f z * iterD 0 (q + 1 - (j + 1)) g z) q]
        simp only [Nat.choose_self, Nat.cast_one, one_mul]
        rw [← add_assoc, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < q := Finset.mem_range.mp hj
        have hsub : q - (j + 1) + 1 = q - j := by omega
        have hsub2 : q + 1 - (j + 1) = q - j := by omega
        rw [hsub, hsub2, Nat.choose_succ_succ q j]; push_cast; ring
      linarith
  | succ p ih =>
    change dx (iterD p q (fun w => f w * g w)) z = _
    rw [funext (fun w => ih q w)]
    have hterm : ∀ i j, ContDiff ℝ sm (fun w =>
        (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
        iterD i j f w * iterD (p - i) (q - j) g w) := fun i j =>
      (contDiff_const.mul (contDiff_iterD i j hf)).mul (contDiff_iterD (p - i) (q - j) hg)
    have hsum_dx : ∀ (s : Finset ℕ) (φ : ℕ → ℂ → ℝ), (∀ a ∈ s, ContDiff ℝ sm (φ a)) →
        dx (fun w => ∑ a ∈ s, φ a w) z = ∑ a ∈ s, dx (φ a) z := by
      intro s φ hφ; induction s using Finset.induction_on with
      | empty => simp [dx, deriv_const]
      | @insert a s ha ihs =>
        simp_rw [Finset.sum_insert ha]
        rw [dx_add (hφ a (Finset.mem_insert_self _ _))
            (ContDiff.sum fun b hb => hφ b (Finset.mem_insert_of_mem hb)),
            ihs fun b hb => hφ b (Finset.mem_insert_of_mem hb)]
    rw [hsum_dx _ _ fun i _ => ContDiff.sum fun j _ => hterm i j]
    have hinner : ∀ i ∈ Finset.range (p + 1),
        dx (fun w => ∑ j ∈ Finset.range (q + 1),
          (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
          iterD i j f w * iterD (p - i) (q - j) g w) z =
        ∑ j ∈ Finset.range (q + 1),
          ((Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
            iterD (i + 1) j f z * iterD (p - i) (q - j) g z +
           (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
            iterD i j f z * iterD (p - i + 1) (q - j) g z) := fun i _ => by
      rw [hsum_dx _ _ fun j _ => hterm i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dx_mul' (contDiff_const.mul (contDiff_iterD i j hf)) (contDiff_iterD (p - i) (q - j) hg),
          dx_const_mul _ (contDiff_iterD i j hf)]
      change ((Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * iterD (i + 1) j f z) *
        iterD (p - i) (q - j) g z +
        ((Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) * iterD i j f z) *
        iterD (p - i + 1) (q - j) g z = _
      ring
    rw [Finset.sum_congr rfl hinner]
    have hsplit : ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          ((Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
            iterD (i + 1) j f z * iterD (p - i) (q - j) g z +
           (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
            iterD i j f z * iterD (p - i + 1) (q - j) g z) =
        ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
            iterD (i + 1) j f z * iterD (p - i) (q - j) g z +
        ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
            iterD i j f z * iterD (p - i + 1) (q - j) g z := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib
    rw [hsplit]
    have h1 : ∀ i, ∑ j ∈ Finset.range (q + 1),
        (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
        iterD (i + 1) j f z * iterD (p - i) (q - j) g z =
        ∑ j ∈ Finset.range (q + 1),
        (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
        iterD (i + 1) j f z * iterD (p + 1 - (i + 1)) (q - j) g z :=
      fun i => Finset.sum_congr rfl fun j _ => by rw [Nat.succ_sub_succ_eq_sub]
    simp_rw [h1]
    rw [Finset.sum_range_succ' (fun i => ∑ j ∈ Finset.range (q + 1),
        (Nat.choose (p + 1) i : ℝ) * (Nat.choose q j : ℝ) *
        iterD i j f z * iterD (p + 1 - i) (q - j) g z) (p + 1)]
    rw [Finset.sum_range_succ' (fun i => ∑ j ∈ Finset.range (q + 1),
        (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
        iterD i j f z * iterD (p - i + 1) (q - j) g z) p]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    have h2 : ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range (q + 1),
          (Nat.choose p (i + 1) : ℝ) * (Nat.choose q j : ℝ) *
          iterD (i + 1) j f z * iterD (p - (i + 1) + 1) (q - j) g z +
        ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
          iterD (i + 1) j f z * iterD (p + 1 - (i + 1)) (q - j) g z =
        ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
          (Nat.choose (p + 1) (i + 1) : ℝ) * (Nat.choose q j : ℝ) *
          iterD (i + 1) j f z * iterD (p + 1 - (i + 1)) (q - j) g z := by
      rw [Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (q + 1),
          (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
          iterD (i + 1) j f z * iterD (p + 1 - (i + 1)) (q - j) g z) p,
          Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (q + 1),
          (Nat.choose (p + 1) (i + 1) : ℝ) * (Nat.choose q j : ℝ) *
          iterD (i + 1) j f z * iterD (p + 1 - (i + 1)) (q - j) g z) p]
      simp only [Nat.choose_self, Nat.cast_one, one_mul]
      rw [← add_assoc, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : i < p := Finset.mem_range.mp hi
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : p - (i + 1) + 1 = p - i := by omega
      have hsub2 : p + 1 - (i + 1) = p - i := by omega
      rw [hsub, hsub2, Nat.choose_succ_succ p i]; push_cast; ring
    linarith

end GeoMV1
