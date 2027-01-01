import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Transverse
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridCohomology
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXBasis
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjSub

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace IntProj

open WeightedX EL Transverse GridCohom

/-! ### Phase 1-form `α(P) = Im(P̄ dP) / |P|²` and Schwarz symmetry -/

noncomputable def phaseX (P : ℂ → ℂ) (z : ℂ) : ℝ :=
  ((P z).re * dx (fun w => (P w).im) z - (P z).im * dx (fun w => (P w).re) z) /
    ((P z).re ^ 2 + (P z).im ^ 2)

noncomputable def phaseY (P : ℂ → ℂ) (z : ℂ) : ℝ :=
  ((P z).re * dy (fun w => (P w).im) z - (P z).im * dy (fun w => (P w).re) z) /
    ((P z).re ^ 2 + (P z).im ^ 2)

lemma dx_dy_comm {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (z : ℂ) :
    dx (dy f) z = dy (dx f) z := by
  have hsymm := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact two_le_smTop)
  have hd_f : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := smTop)
      (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).differentiable smTop_ne_zero
  have hcomp : ∀ e₁ e₂ : ℂ, fderiv ℝ (fderiv ℝ f) z e₁ e₂ =
      fderiv ℝ (fun w => fderiv ℝ f w e₂) z e₁ := fun e₁ e₂ => by
    have h := ((ContinuousLinearMap.apply ℝ ℝ e₂).hasFDerivAt.comp z (hd_f z).hasFDerivAt).fderiv
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L e₁) h
    simpa [Function.comp_def] using this.symm
  have h1x : ∀ w, fderiv ℝ f w (1 : ℂ) = dx f w := fun w =>
    (dx_eq_fderiv (hf.differentiable smTop_ne_zero w)).symm
  have h1y : ∀ w, fderiv ℝ f w Complex.I = dy f w := fun w =>
    (dy_eq_fderiv (hf.differentiable smTop_ne_zero w)).symm
  have hxy : dx (dy f) z = fderiv ℝ (fderiv ℝ f) z 1 Complex.I := by
    rw [hcomp]; simp_rw [h1y]; exact dx_eq_fderiv ((contDiff_dy hf).differentiable smTop_ne_zero z)
  have hyx : dy (dx f) z = fderiv ℝ (fderiv ℝ f) z Complex.I 1 := by
    rw [hcomp]; simp_rw [h1x]; exact dy_eq_fderiv ((contDiff_dx hf).differentiable smTop_ne_zero z)
  rw [hxy, hyx]; exact hsymm.eq 1 Complex.I

lemma contDiff_re {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) : ContDiff ℝ smTop (fun w => (P w).re) :=
  Complex.reCLM.contDiff.comp hP

lemma contDiff_im {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) : ContDiff ℝ smTop (fun w => (P w).im) :=
  Complex.imCLM.contDiff.comp hP

lemma normSq_ne_zero_of_ne {z : ℂ} (hz : z ≠ 0) : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
  have : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  rw [Complex.normSq_apply] at this; linarith

lemma phaseX_contDiffAt {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) {z : ℂ} (hPz : P z ≠ 0) :
    ContDiffAt ℝ smTop (phaseX P) z := by
  have hu := contDiff_re hP
  have hv := contDiff_im hP
  exact ((hu.mul (contDiff_dx hv)).sub (hv.mul (contDiff_dx hu))).contDiffAt.div
    ((hu.pow 2).add (hv.pow 2)).contDiffAt (normSq_ne_zero_of_ne hPz)

lemma phaseY_contDiffAt {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) {z : ℂ} (hPz : P z ≠ 0) :
    ContDiffAt ℝ smTop (phaseY P) z := by
  have hu := contDiff_re hP
  have hv := contDiff_im hP
  exact ((hu.mul (contDiff_dy hv)).sub (hv.mul (contDiff_dy hu))).contDiffAt.div
    ((hu.pow 2).add (hv.pow 2)).contDiffAt (normSq_ne_zero_of_ne hPz)

private lemma dx_div_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    dx (fun w => f w / g w) z = (dx f z * g z - f z * dx g z) / g z ^ 2 := by
  have h1 : HasFDerivAt (fun w => (g w)⁻¹) ((-(g z ^ 2)⁻¹) • fderiv ℝ g z) z :=
    (hasDerivAt_inv hgz).comp_hasFDerivAt z hg.hasFDerivAt
  have h2 : HasFDerivAt (fun w => f w / g w) (f z • (-(g z ^ 2)⁻¹) • fderiv ℝ g z + (g z)⁻¹ • fderiv ℝ f z) z :=
    (hf.hasFDerivAt.mul h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by dsimp [Pi.mul_apply]; exact div_eq_mul_inv _ _)
  rw [dx_eq_fderiv h2.differentiableAt, h2.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← dx_eq_fderiv hf, ← dx_eq_fderiv hg]
  field_simp [hgz]; ring

private lemma dy_div_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    dy (fun w => f w / g w) z = (dy f z * g z - f z * dy g z) / g z ^ 2 := by
  have h1 : HasFDerivAt (fun w => (g w)⁻¹) ((-(g z ^ 2)⁻¹) • fderiv ℝ g z) z :=
    (hasDerivAt_inv hgz).comp_hasFDerivAt z hg.hasFDerivAt
  have h2 : HasFDerivAt (fun w => f w / g w) (f z • (-(g z ^ 2)⁻¹) • fderiv ℝ g z + (g z)⁻¹ • fderiv ℝ f z) z :=
    (hf.hasFDerivAt.mul h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by dsimp [Pi.mul_apply]; exact div_eq_mul_inv _ _)
  rw [dy_eq_fderiv h2.differentiableAt, h2.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← dy_eq_fderiv hf, ← dy_eq_fderiv hg]
  field_simp [hgz]; ring

lemma dx_sub_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun w => f w - g w) z = dx f z - dx g z := by
  have h : HasFDerivAt (fun w => f w - g w) (fderiv ℝ f z - fderiv ℝ g z) z :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rw [dx_eq_fderiv h.differentiableAt, h.fderiv, sub_apply, ← dx_eq_fderiv hf, ← dx_eq_fderiv hg]

lemma dy_sub_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dy (fun w => f w - g w) z = dy f z - dy g z := by
  have h : HasFDerivAt (fun w => f w - g w) (fderiv ℝ f z - fderiv ℝ g z) z :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rw [dy_eq_fderiv h.differentiableAt, h.fderiv, sub_apply, ← dy_eq_fderiv hf, ← dy_eq_fderiv hg]

private lemma dx_add_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun w => f w + g w) z = dx f z + dx g z := by
  have h : HasFDerivAt (fun w => f w + g w) (fderiv ℝ f z + fderiv ℝ g z) z :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rw [dx_eq_fderiv h.differentiableAt, h.fderiv, add_apply, ← dx_eq_fderiv hf, ← dx_eq_fderiv hg]

private lemma dy_add_at {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dy (fun w => f w + g w) z = dy f z + dy g z := by
  have h : HasFDerivAt (fun w => f w + g w) (fderiv ℝ f z + fderiv ℝ g z) z :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rw [dy_eq_fderiv h.differentiableAt, h.fderiv, add_apply, ← dy_eq_fderiv hf, ← dy_eq_fderiv hg]

lemma phase_closed {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) {z : ℂ} (hPz : P z ≠ 0) :
    dx (phaseY P) z = dy (phaseX P) z := by
  let u : ℂ → ℝ := fun w => (P w).re
  let v : ℂ → ℝ := fun w => (P w).im
  have hu : ContDiff ℝ smTop u := contDiff_re hP
  have hv : ContDiff ℝ smTop v := contDiff_im hP
  have hr2 : (u z) ^ 2 + (v z) ^ 2 ≠ 0 := normSq_ne_zero_of_ne hPz
  have hny : ContDiff ℝ smTop (fun w => u w * dy v w - v w * dy u w) :=
    (hu.mul (contDiff_dy hv)).sub (hv.mul (contDiff_dy hu))
  have hnx : ContDiff ℝ smTop (fun w => u w * dx v w - v w * dx u w) :=
    (hu.mul (contDiff_dx hv)).sub (hv.mul (contDiff_dx hu))
  have hd : ContDiff ℝ smTop (fun w => u w ^ 2 + v w ^ 2) := (hu.pow 2).add (hv.pow 2)
  change dx (fun w => (u w * dy v w - v w * dy u w) / (u w ^ 2 + v w ^ 2)) z =
    dy (fun w => (u w * dx v w - v w * dx u w) / (u w ^ 2 + v w ^ 2)) z
  rw [dx_div_at (hny.differentiable smTop_ne_zero z) (hd.differentiable smTop_ne_zero z) hr2,
      dy_div_at (hnx.differentiable smTop_ne_zero z) (hd.differentiable smTop_ne_zero z) hr2]
  have hd_ny : dx (fun w => u w * dy v w - v w * dy u w) z =
      dx u z * dy v z + u z * dx (dy v) z - (dx v z * dy u z + v z * dx (dy u) z) := by
    rw [dx_sub_at ((hu.mul (contDiff_dy hv)).differentiable smTop_ne_zero z)
          ((hv.mul (contDiff_dy hu)).differentiable smTop_ne_zero z),
        dx_mul hu (contDiff_dy hv), dx_mul hv (contDiff_dy hu)]
  have hd_nx : dy (fun w => u w * dx v w - v w * dx u w) z =
      dy u z * dx v z + u z * dy (dx v) z - (dy v z * dx u z + v z * dy (dx u) z) := by
    rw [dy_sub_at ((hu.mul (contDiff_dx hv)).differentiable smTop_ne_zero z)
          ((hv.mul (contDiff_dx hu)).differentiable smTop_ne_zero z),
        dy_mul hu (contDiff_dx hv), dy_mul hv (contDiff_dx hu)]
  have hsq_dx : ∀ f : ℂ → ℝ, ContDiff ℝ smTop f → dx (fun w => f w ^ 2) z = 2 * f z * dx f z := fun f hf => by
    have : (fun w => f w ^ 2) = fun w => f w * f w := funext fun w => sq (f w)
    rw [this, dx_mul hf hf]; ring
  have hsq_dy : ∀ f : ℂ → ℝ, ContDiff ℝ smTop f → dy (fun w => f w ^ 2) z = 2 * f z * dy f z := fun f hf => by
    have : (fun w => f w ^ 2) = fun w => f w * f w := funext fun w => sq (f w)
    rw [this, dy_mul hf hf]; ring
  have hd_dx : dx (fun w => u w ^ 2 + v w ^ 2) z = 2 * u z * dx u z + 2 * v z * dx v z := by
    rw [dx_add_at ((hu.pow 2).differentiable smTop_ne_zero z) ((hv.pow 2).differentiable smTop_ne_zero z),
        hsq_dx u hu, hsq_dx v hv]
  have hd_dy : dy (fun w => u w ^ 2 + v w ^ 2) z = 2 * u z * dy u z + 2 * v z * dy v z := by
    rw [dy_add_at ((hu.pow 2).differentiable smTop_ne_zero z) ((hv.pow 2).differentiable smTop_ne_zero z),
        hsq_dy u hu, hsq_dy v hv]
  rw [hd_ny, hd_nx, hd_dx, hd_dy, dx_dy_comm hv z, dx_dy_comm hu z]
  field_simp [hr2]; ring

/-! ### Integration by parts on `ℂ` for compactly supported smooth functions -/

lemma smoothDom_ball (z₀ : ℂ) {R : ℝ} (hR : 0 < R) : SmoothDom (Metric.ball z₀ R) := by
  refine ⟨Metric.isOpen_ball, (convex_ball z₀ R).isConnected (Metric.nonempty_ball.mpr hR),
    by rw [closure_ball z₀ hR.ne']; exact isCompact_closedBall z₀ R, ?_⟩
  intro z hz
  have hdist : ‖z - z₀‖ = R := by
    have : z ∈ Metric.sphere z₀ R := by rwa [frontier_ball z₀ hR.ne'] at hz
    simpa [Metric.mem_sphere, dist_eq_norm] using this
  let f : ℂ → ℝ := fun w => (w.re - z₀.re) ^ 2 + (w.im - z₀.im) ^ 2 - R ^ 2
  have hf_cd : ContDiff ℝ smTop f :=
    (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)).sub contDiff_const
  have hf_nsq : ∀ w, f w = ‖w - z₀‖ ^ 2 - R ^ 2 := fun w => by
    dsimp [f]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  refine ⟨f, R, hR, hf_cd, by rw [hf_nsq, hdist, sub_self], ?_, ?_⟩
  · have hdx_q : dx f z = 2 * (z.re - z₀.re) := by
      unfold dx
      have hd : HasDerivAt (fun t : ℝ => (z.re + t - z₀.re) ^ 2 + (z.im - z₀.im) ^ 2 - R ^ 2)
          (2 * (z.re - z₀.re)) 0 := by
        simpa using (((((hasDerivAt_id (0 : ℝ)).const_add z.re).sub_const z₀.re).pow 2).add_const
          ((z.im - z₀.im) ^ 2)).sub_const (R ^ 2)
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [f])).deriv
    have hdy_q : dy f z = 2 * (z.im - z₀.im) := by
      unfold dy
      have hd : HasDerivAt (fun t : ℝ => (z.re - z₀.re) ^ 2 + (z.im + t - z₀.im) ^ 2 - R ^ 2)
          (2 * (z.im - z₀.im)) 0 := by
        simpa using (((((hasDerivAt_id (0 : ℝ)).const_add z.im).sub_const z₀.im).pow 2).const_add
          ((z.re - z₀.re) ^ 2)).sub_const (R ^ 2)
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [f])).deriv
    rw [hdx_q, hdy_q]; by_contra h; push Not at h
    have : ‖z - z₀‖ ^ 2 = 0 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith [h.1, h.2]
    rw [hdist] at this; nlinarith
  · intro w _; rw [Metric.mem_ball, dist_eq_norm, hf_nsq]
    constructor <;> intro hh <;> nlinarith [norm_nonneg (w - z₀)]

lemma integral_mul_dx_univ {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    (hgc : HasCompactSupport g) :
    ∫ z, f z * dx g z = -(∫ z, dx f z * g z) := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  have hsub : tsupport g ⊆ Metric.ball (0 : ℂ) R' :=
    hR.trans (Metric.closedBall_subset_ball (by dsimp [R']; linarith [le_max_left R 0]))
  have h0_dx : ∀ z ∉ Metric.ball (0 : ℂ) R', dx g z = 0 := fun z hz => by
    have hno : z ∉ tsupport g := fun hm => hz (hsub hm)
    have hev : g =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hno
    rw [dx_eq_fderiv (hg.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
  have h0_g : ∀ z ∉ Metric.ball (0 : ℂ) R', g z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => hz (hsub hm)
  have h1 : ∫ z, f z * dx g z = ∫ z in Metric.ball (0 : ℂ) R', f z * dx g z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [h0_dx z hz]).symm
  have h2 : ∫ z, dx f z * g z = ∫ z in Metric.ball (0 : ℂ) R', dx f z * g z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [h0_g z hz]).symm
  rw [h1, h2]
  exact integral_mul_dx_eq_neg (smoothDom_ball 0 hR') hf hg (fun z hz => by
    have hno : z ∉ Metric.ball (0 : ℂ) R' := fun hm => hz.2 (by rwa [Metric.isOpen_ball.interior_eq])
    simp [h0_g z hno])

lemma integral_mul_dy_univ {f g : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    (hgc : HasCompactSupport g) :
    ∫ z, f z * dy g z = -(∫ z, dy f z * g z) := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  have hsub : tsupport g ⊆ Metric.ball (0 : ℂ) R' :=
    hR.trans (Metric.closedBall_subset_ball (by dsimp [R']; linarith [le_max_left R 0]))
  have h0_dy : ∀ z ∉ Metric.ball (0 : ℂ) R', dy g z = 0 := fun z hz => by
    have hno : z ∉ tsupport g := fun hm => hz (hsub hm)
    have hev : g =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hno
    rw [dy_eq_fderiv (hg.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
  have h0_g : ∀ z ∉ Metric.ball (0 : ℂ) R', g z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => hz (hsub hm)
  have h1 : ∫ z, f z * dy g z = ∫ z in Metric.ball (0 : ℂ) R', f z * dy g z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [h0_dy z hz]).symm
  have h2 : ∫ z, dy f z * g z = ∫ z in Metric.ball (0 : ℂ) R', dy f z * g z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [h0_g z hz]).symm
  rw [h1, h2]
  exact integral_mul_dy_eq_neg (smoothDom_ball 0 hR') hf hg (fun z hz => by
    have hno : z ∉ Metric.ball (0 : ℂ) R' := fun hm => hz.2 (by rwa [Metric.isOpen_ball.interior_eq])
    simp [h0_g z hno])

/-- For a closed 1-form `(α₁, α₂)` on an open set `O` and `g ∈ C_c^∞(O)`, `∫ (-α₂ dx g + α₁ dy g) = 0`. -/
lemma closed_form_pair_zero {O : Set ℂ} (hOo : IsOpen O) {α₁ α₂ g : ℂ → ℝ}
    (hα₁ : ContDiffOn ℝ smTop α₁ O) (hα₂ : ContDiffOn ℝ smTop α₂ O)
    (hclosed : ∀ z ∈ O, dx α₂ z = dy α₁ z)
    (hg : ContDiff ℝ smTop g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ O) :
    ∫ z, (-(α₂ z) * dx g z + α₁ z * dy g z) = 0 := by
  classical
  have hts_ne_or : tsupport g = ∅ ∨ (tsupport g).Nonempty := by
    by_cases h : tsupport g = ∅
    · exact Or.inl h
    · exact Or.inr (Set.nonempty_iff_ne_empty.mpr h)
  rcases hts_ne_or with hemp | hne
  · have hg0 : g = 0 := funext fun z => image_eq_zero_of_notMem_tsupport (by simp [hemp])
    subst hg0; simp [dx, dy]
  obtain ⟨d, hd_pos, hd⟩ : ∃ d > 0, ∀ z ∈ tsupport g, Metric.closedBall z d ⊆ O := by
    by_cases hOc : Oᶜ.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hgc.isCompact.exists_isMinOn hne (Metric.continuous_infDist_pt Oᶜ).continuousOn
      have hpos : 0 < Metric.infDist z₀ Oᶜ :=
        (isClosed_compl_iff.mpr hOo).notMem_iff_infDist_pos hOc |>.mp (not_not.mpr (hgs hz₀))
      refine ⟨Metric.infDist z₀ Oᶜ / 2, half_pos hpos, fun z hz w hw => ?_⟩
      by_contra hno
      have := Metric.infDist_le_dist_of_mem (x := z) (show w ∈ Oᶜ from hno)
      have h1 : Metric.infDist z₀ Oᶜ ≤ Metric.infDist z Oᶜ := hmin hz
      have h2 : dist z w ≤ Metric.infDist z₀ Oᶜ / 2 := by rw [dist_comm]; exact Metric.mem_closedBall.mp hw
      linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hOc
      exact ⟨1, one_pos, fun _ _ _ _ => hOc ▸ Set.mem_univ _⟩
  let U_in : Set ℂ := ⋃ z ∈ tsupport g, Metric.ball z (d / 2)
  have hU_o : IsOpen U_in := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let K_cl : Set ℂ := {w : ℂ | Metric.infDist w (tsupport g) ≤ d / 2}
  have hK_cl_sub : K_cl ⊆ O := fun w hw => by
    obtain ⟨z, hz, hdw⟩ := hgc.isCompact.exists_infDist_eq_dist hne w
    have hwd : Metric.infDist w (tsupport g) ≤ d / 2 := hw
    exact hd z hz (Metric.mem_closedBall.mpr (by rw [← hdw]; linarith))
  have hK_cl_cpct : IsCompact K_cl := by
    obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℂ)
    exact (isCompact_closedBall (0 : ℂ) (max R 0 + d)).of_isClosed_subset
      (isClosed_le (Metric.continuous_infDist_pt _) continuous_const) fun w hw => by
        obtain ⟨z, hz, hdw⟩ := hgc.isCompact.exists_infDist_eq_dist hne w
        have hzR := Metric.mem_closedBall.mp (hR hz)
        exact Metric.mem_closedBall.mpr ((dist_triangle w z 0).trans (by
          rw [← hdw]; linarith [show Metric.infDist w (tsupport g) ≤ d / 2 from hw, le_max_left R 0]))
  let U_out : Set ℂ := {w : ℂ | Metric.infDist w (tsupport g) < d / 2}
  have hU_out_o : IsOpen U_out := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  let K_in : Set ℂ := {w : ℂ | Metric.infDist w (tsupport g) ≤ d / 4}
  have hK_in_cpct : IsCompact K_in := hK_cl_cpct.of_isClosed_subset
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const) fun w hw => by
      change Metric.infDist w (tsupport g) ≤ d / 4 at hw; change Metric.infDist w (tsupport g) ≤ d / 2; linarith
  obtain ⟨β, hβ_cd, _, hβ_one, _, hβ_zero⟩ :=
    Mollify.exists_smooth_cutoff hK_in_cpct hU_out_o fun w hw => by
      change Metric.infDist w (tsupport g) ≤ d / 4 at hw; change Metric.infDist w (tsupport g) < d / 2; linarith
  let b₁ : ℂ → ℝ := fun z => if z ∈ O then β z * α₁ z else 0
  let b₂ : ℂ → ℝ := fun z => if z ∈ O then β z * α₂ z else 0
  have hb_cd : ∀ {α : ℂ → ℝ}, ContDiffOn ℝ smTop α O → ContDiff ℝ smTop (fun z => if z ∈ O then β z * α z else 0) :=
    fun {α} hα => by
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hz : Metric.infDist z (tsupport g) < 3 * d / 4
      · have hzO : z ∈ O := by
          obtain ⟨z₀, hz₀, hdw⟩ := hgc.isCompact.exists_infDist_eq_dist hne z
          exact hd z₀ hz₀ (Metric.mem_closedBall.mpr (by rw [← hdw]; linarith))
        have hev : (fun w => if w ∈ O then β w * α w else 0) =ᶠ[nhds z] fun w => β w * α w :=
          Filter.eventually_of_mem (hOo.mem_nhds hzO) fun w hw => ite_eq_left hw
        exact (hβ_cd.contDiffAt.mul (hα.contDiffAt (hOo.mem_nhds hzO))).congr_of_eventuallyEq hev
      · have hgt : d / 2 < Metric.infDist z (tsupport g) := by linarith
        have hev : (fun w => if w ∈ O then β w * α w else 0) =ᶠ[nhds z] 0 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const (Metric.continuous_infDist_pt _)).mem_nhds hgt)
            fun w hw => by
              have hnw : w ∉ U_out := by
                change ¬Metric.infDist w (tsupport g) < d / 2
                have hw' : d / 2 < Metric.infDist w (tsupport g) := hw; linarith
              change (if w ∈ O then β w * α w else 0) = 0
              split_ifs <;> simp [hβ_zero w hnw]
        exact contDiffAt_const.congr_of_eventuallyEq hev
  have hb₁_cd : ContDiff ℝ smTop b₁ := hb_cd hα₁
  have hb₂_cd : ContDiff ℝ smTop b₂ := hb_cd hα₂
  have hβ_ev : ∀ z ∈ tsupport g, β =ᶠ[nhds z] 1 := fun z hz => by
    have hlt : Metric.infDist z (tsupport g) < d / 4 := by rw [Metric.infDist_zero_of_mem hz]; linarith
    exact Filter.eventually_of_mem ((isOpen_lt (Metric.continuous_infDist_pt _) continuous_const).mem_nhds hlt)
      fun w hw => hβ_one w (by have hw' : Metric.infDist w (tsupport g) < d / 4 := hw; exact hw'.le)
  have hb_eq_on : ∀ z ∈ tsupport g, b₁ z = α₁ z ∧ b₂ z = α₂ z ∧ dx b₂ z = dy b₁ z := fun z hz => by
    have hzO := hgs hz
    have h1 : b₁ =ᶠ[nhds z] α₁ := by
      filter_upwards [hOo.mem_nhds hzO, hβ_ev z hz] with w hw hb; dsimp [b₁]; rw [ite_eq_left hw, hb, Pi.one_apply, one_mul]
    have h2 : b₂ =ᶠ[nhds z] α₂ := by
      filter_upwards [hOo.mem_nhds hzO, hβ_ev z hz] with w hw hb; dsimp [b₂]; rw [ite_eq_left hw, hb, Pi.one_apply, one_mul]
    refine ⟨h1.self_of_nhds, h2.self_of_nhds, ?_⟩
    rw [dx_eq_fderiv (hb₂_cd.differentiable smTop_ne_zero z), h2.fderiv_eq,
        ← dx_eq_fderiv ((hα₂.contDiffAt (hOo.mem_nhds hzO)).differentiableAt smTop_ne_zero),
        hclosed z hzO,
        dy_eq_fderiv ((hα₁.contDiffAt (hOo.mem_nhds hzO)).differentiableAt smTop_ne_zero), ← h1.fderiv_eq,
        ← dy_eq_fderiv (hb₁_cd.differentiable smTop_ne_zero z)]
  have hrew : ∫ z, (-(α₂ z) * dx g z + α₁ z * dy g z) =
      ∫ z, (-(b₂ z) * dx g z + b₁ z * dy g z) := by
    congr 1; funext z
    by_cases hz : z ∈ tsupport g
    · rw [(hb_eq_on z hz).1, (hb_eq_on z hz).2.1]
    · have hev : g =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      have hdx0 : dx g z = 0 := by rw [dx_eq_fderiv (hg.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
      have hdy0 : dy g z = 0 := by rw [dy_eq_fderiv (hg.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
      simp [hdx0, hdy0]
  rw [hrew]
  have hdx_c : HasCompactSupport (dx g) :=
    HasCompactSupport.of_support_subset_isCompact hgc.isCompact fun z hz => by
      by_contra hno
      have hev : g =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hno
      exact hz (by rw [dx_eq_fderiv (hg.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp)
  have hdy_c : HasCompactSupport (dy g) :=
    HasCompactSupport.of_support_subset_isCompact hgc.isCompact fun z hz => by
      by_contra hno
      have hev : g =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hno
      exact hz (by rw [dy_eq_fderiv (hg.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp)
  have hi1 : Integrable (fun z => -(b₂ z * dx g z)) volume :=
    ((hb₂_cd.continuous.mul (contDiff_dx hg).continuous).neg).integrable_of_hasCompactSupport hdx_c.mul_left.neg
  have hi2 : Integrable (fun z => b₁ z * dy g z) volume :=
    (hb₁_cd.continuous.mul (contDiff_dy hg).continuous).integrable_of_hasCompactSupport hdy_c.mul_left
  have hsp : ∫ z, (-(b₂ z) * dx g z + b₁ z * dy g z) =
      -(∫ z, b₂ z * dx g z) + ∫ z, b₁ z * dy g z := by
    rw [show (fun z => -(b₂ z) * dx g z + b₁ z * dy g z) = fun z => -(b₂ z * dx g z) + b₁ z * dy g z from
      funext fun _ => by ring, integral_add hi1 hi2, integral_neg]
  rw [hsp, integral_mul_dx_univ hb₂_cd hg hgc, integral_mul_dy_univ hb₁_cd hg hgc, neg_neg]
  have hi_dx : Integrable (fun z => dx b₂ z * g z) volume :=
    ((contDiff_dx hb₂_cd).continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hi_dy : Integrable (fun z => -(dy b₁ z * g z)) volume :=
    (((contDiff_dy hb₁_cd).continuous.mul hg.continuous).neg).integrable_of_hasCompactSupport hgc.mul_left.neg
  rw [show (∫ z, dx b₂ z * g z) + -(∫ z, dy b₁ z * g z) =
      ∫ z, (dx b₂ z * g z + -(dy b₁ z * g z)) by rw [integral_add hi_dx hi_dy, integral_neg]]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport g
  · change dx b₂ z * g z + -(dy b₁ z * g z) = 0; rw [(hb_eq_on z hz).2.2]; ring
  · change dx b₂ z * g z + -(dy b₁ z * g z) = 0; rw [image_eq_zero_of_notMem_tsupport hz]; ring

/-! ### Homotopy invariance of the winding integral around an annulus -/

private lemma phase_homotopy_dir_id {P : ℝ → ℂ → ℂ}
    (hu_cd : ContDiff ℝ smTop (fun p : ℝ × ℂ => (P p.1 p.2).re))
    (hv_cd : ContDiff ℝ smTop (fun p : ℝ × ℂ => (P p.1 p.2).im))
    (t : ℝ) (z e : ℂ) (hPne : P t z ≠ 0) :
    let u := fun p : ℝ × ℂ => (P p.1 p.2).re
    let v := fun p : ℝ × ℂ => (P p.1 p.2).im
    let ut := fun p : ℝ × ℂ => fderiv ℝ u p (1, 0)
    let vt := fun p : ℝ × ℂ => fderiv ℝ v p (1, 0)
    let du_e := fun p : ℝ × ℂ => fderiv ℝ u p (0, e)
    let dv_e := fun p : ℝ × ℂ => fderiv ℝ v p (0, e)
    let pq := fun p : ℝ × ℂ => (u p * dv_e p - v p * du_e p) / (u p ^ 2 + v p ^ 2)
    let ψ := fun w : ℂ => (u (t, w) * vt (t, w) - v (t, w) * ut (t, w)) / (u (t, w) ^ 2 + v (t, w) ^ 2)
    fderiv ℝ pq (t, z) (1, 0) = fderiv ℝ ψ z e := by
  intro u v ut vt du_e dv_e pq ψ
  have hden : u (t, z) ^ 2 + v (t, z) ^ 2 ≠ 0 := normSq_ne_zero_of_ne hPne
  have hcd_dir : ∀ (g : ℝ × ℂ → ℝ) (dir : ℝ × ℂ), ContDiff ℝ smTop g →
      ContDiff ℝ smTop (fun p : ℝ × ℂ => fderiv ℝ g p dir) := fun g dir hg =>
    (hg.fderiv_right (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).clm_apply contDiff_const
  have hcomm_dir : ∀ (g : ℝ × ℂ → ℝ), ContDiff ℝ smTop g →
      fderiv ℝ (fun p => fderiv ℝ g p (0, e)) (t, z) (1, 0) =
      fderiv ℝ (fun p => fderiv ℝ g p (1, 0)) (t, z) (0, e) := fun g hg => by
    have hsymm := (hg.contDiffAt (x := (t, z))).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact two_le_smTop)
    have hd_g : Differentiable ℝ (fderiv ℝ g) :=
      (hg.fderiv_right (m := smTop)
        (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).differentiable smTop_ne_zero
    have hc : ∀ a b : ℝ × ℂ, fderiv ℝ (fun p => fderiv ℝ g p b) (t, z) a =
        fderiv ℝ (fderiv ℝ g) (t, z) a b := fun a b => by
      have h := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp (t, z) (hd_g (t, z)).hasFDerivAt).fderiv
      simpa [Function.comp_def] using congrArg (fun L : (ℝ × ℂ) →L[ℝ] ℝ => L a) h
    rw [hc, hc]; exact hsymm.eq (1, 0) (0, e)
  have hdu_c : ContDiff ℝ smTop du_e := hcd_dir u (0, e) hu_cd
  have hdv_c : ContDiff ℝ smTop dv_e := hcd_dir v (0, e) hv_cd
  have hut_c : ContDiff ℝ smTop ut := hcd_dir u (1, 0) hu_cd
  have hvt_c : ContDiff ℝ smTop vt := hcd_dir v (1, 0) hv_cd
  have hlt : HasDerivAt (fun τ : ℝ => (τ, z)) ((1 : ℝ), (0 : ℂ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have hdd_t : ∀ (g : ℝ × ℂ → ℝ), ContDiffAt ℝ smTop g (t, z) →
      HasDerivAt (fun τ : ℝ => g (τ, z)) (fderiv ℝ g (t, z) (1, 0)) t := fun g hg =>
    ((hg.differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt t hlt : HasDerivAt (g ∘ fun τ => (τ, z)) _ t)
  have hlin_t : HasDerivAt (fun τ : ℝ => pq (τ, z)) (fderiv ℝ pq (t, z) (1, 0)) t :=
    hdd_t pq (((hu_cd.mul hdv_c).sub (hv_cd.mul hdu_c)).contDiffAt.div
      ((hu_cd.pow 2).add (hv_cd.pow 2)).contDiffAt hden)
  have hu_dt : HasDerivAt (fun τ => u (τ, z)) (ut (t, z)) t := hdd_t u hu_cd.contDiffAt
  have hv_dt : HasDerivAt (fun τ => v (τ, z)) (vt (t, z)) t := hdd_t v hv_cd.contDiffAt
  have hdu_dt : HasDerivAt (fun τ => du_e (τ, z)) (fderiv ℝ du_e (t, z) (1, 0)) t := hdd_t du_e hdu_c.contDiffAt
  have hdv_dt : HasDerivAt (fun τ => dv_e (τ, z)) (fderiv ℝ dv_e (t, z) (1, 0)) t := hdd_t dv_e hdv_c.contDiffAt
  have hq_t := ((hu_dt.mul hdv_dt).sub (hv_dt.mul hdu_dt)).div ((hu_dt.pow 2).add (hv_dt.pow 2)) hden
  have hval_t : fderiv ℝ pq (t, z) (1, 0) =
      ((ut (t, z) * dv_e (t, z) + u (t, z) * fderiv ℝ dv_e (t, z) (1, 0) -
        (vt (t, z) * du_e (t, z) + v (t, z) * fderiv ℝ du_e (t, z) (1, 0))) * (u (t, z) ^ 2 + v (t, z) ^ 2) -
       (u (t, z) * dv_e (t, z) - v (t, z) * du_e (t, z)) * (2 * u (t, z) * ut (t, z) + 2 * v (t, z) * vt (t, z))) /
      (u (t, z) ^ 2 + v (t, z) ^ 2) ^ 2 := by
    have := hlin_t.unique hq_t
    simpa [pow_one] using this
  have hlp : HasDerivAt (fun τ : ℝ => (t, z + τ • e)) ((0 : ℝ), e) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => τ • e) ((1 : ℝ) • e) 0 := (hasDerivAt_id (0 : ℝ)).smul_const e
    rw [one_smul] at h1
    exact (hasDerivAt_const 0 t).prodMk (h1.const_add z)
  have hpt0 : (t, z + (0 : ℝ) • e) = (t, z) := by rw [zero_smul, add_zero]
  have hdd_e : ∀ (g : ℝ × ℂ → ℝ), Differentiable ℝ g →
      HasDerivAt (fun τ : ℝ => g (t, z + τ • e)) (fderiv ℝ g (t, z) (0, e)) 0 := fun g hg => by
    have h1 : HasFDerivAt g (fderiv ℝ g (t, z)) (t, z + (0 : ℝ) • e) := hpt0.symm ▸ (hg (t, z)).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) h1 hlp : HasDerivAt (g ∘ fun τ : ℝ => (t, z + τ • e)) _ 0)
  have hlin_e : HasDerivAt (fun τ : ℝ => ψ (z + τ • e)) (fderiv ℝ ψ z e) 0 := by
    have hψ_slice : ContDiff ℝ smTop (fun w : ℂ => (t, w)) := contDiff_const.prodMk contDiff_id
    have hu_s := hu_cd.comp hψ_slice
    have hv_s := hv_cd.comp hψ_slice
    have hψd : DifferentiableAt ℝ ψ z :=
      (((hu_s.mul (hvt_c.comp hψ_slice)).sub (hv_s.mul (hut_c.comp hψ_slice))).contDiffAt.div
        ((hu_s.pow 2).add (hv_s.pow 2)).contDiffAt hden).differentiableAt smTop_ne_zero
    have hl : HasDerivAt (fun τ : ℝ => z + τ • e) e 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => τ • e) ((1 : ℝ) • e) 0 := (hasDerivAt_id (0 : ℝ)).smul_const e
      rw [one_smul] at h1
      exact h1.const_add z
    have hfd : HasFDerivAt ψ (fderiv ℝ ψ z) (z + (0 : ℝ) • e) := by rw [zero_smul, add_zero]; exact hψd.hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd hl : HasDerivAt (ψ ∘ fun τ : ℝ => z + τ • e) _ 0)
  have hu_de : HasDerivAt (fun τ : ℝ => u (t, z + τ • e)) (du_e (t, z)) 0 := hdd_e u (hu_cd.differentiable smTop_ne_zero)
  have hv_de : HasDerivAt (fun τ : ℝ => v (t, z + τ • e)) (dv_e (t, z)) 0 := hdd_e v (hv_cd.differentiable smTop_ne_zero)
  have hut_de : HasDerivAt (fun τ : ℝ => ut (t, z + τ • e)) (fderiv ℝ ut (t, z) (0, e)) 0 := hdd_e ut (hut_c.differentiable smTop_ne_zero)
  have hvt_de : HasDerivAt (fun τ : ℝ => vt (t, z + τ • e)) (fderiv ℝ vt (t, z) (0, e)) 0 := hdd_e vt (hvt_c.differentiable smTop_ne_zero)
  have hq_e := ((hu_de.mul hvt_de).sub (hv_de.mul hut_de)).div ((hu_de.pow 2).add (hv_de.pow 2)) (by simpa using hden)
  have hval_e : fderiv ℝ ψ z e =
      ((du_e (t, z) * vt (t, z) + u (t, z) * fderiv ℝ vt (t, z) (0, e) -
        (dv_e (t, z) * ut (t, z) + v (t, z) * fderiv ℝ ut (t, z) (0, e))) * (u (t, z) ^ 2 + v (t, z) ^ 2) -
       (u (t, z) * vt (t, z) - v (t, z) * ut (t, z)) * (2 * u (t, z) * du_e (t, z) + 2 * v (t, z) * dv_e (t, z))) /
      (u (t, z) ^ 2 + v (t, z) ^ 2) ^ 2 := by
    have := hlin_e.unique hq_e
    simpa [pow_one] using this
  rw [hval_t, hval_e, hcomm_dir u hu_cd, hcomm_dir v hv_cd]
  field_simp [hden]; ring

private lemma phase_homotopy_pair_zero {P : ℝ → ℂ → ℂ}
    (hu_cd : ContDiff ℝ smTop (fun p : ℝ × ℂ => (P p.1 p.2).re))
    (hv_cd : ContDiff ℝ smTop (fun p : ℝ × ℂ => (P p.1 p.2).im))
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {t : ℝ}
    (hne_t : ∀ z : ℂ, r / 4 ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ r → P t z ≠ 0)
    {ζ : ℂ → ℝ} (hζ : ContDiff ℝ smTop ζ)
    (hζ_in : ∀ z : ℂ, ‖z - z₀‖ ≤ r / 2 → dx ζ z = 0 ∧ dy ζ z = 0)
    (hζ_out : ∀ z : ℂ, 3 * r / 4 ≤ ‖z - z₀‖ → ζ z = 0) :
    let u := fun p : ℝ × ℂ => (P p.1 p.2).re
    let v := fun p : ℝ × ℂ => (P p.1 p.2).im
    let pX := fun p : ℝ × ℂ => (u p * fderiv ℝ v p (0, 1) - v p * fderiv ℝ u p (0, 1)) / (u p ^ 2 + v p ^ 2)
    let pY := fun p : ℝ × ℂ => (u p * fderiv ℝ v p (0, Complex.I) - v p * fderiv ℝ u p (0, Complex.I)) / (u p ^ 2 + v p ^ 2)
    ∫ z, (-(fderiv ℝ pY (t, z) (1, 0)) * dx ζ z + fderiv ℝ pX (t, z) (1, 0) * dy ζ z) = 0 := by
  intro u v pX pY
  let K_supp : Set ℂ := {w : ℂ | r / 2 ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ 3 * r / 4}
  have hsupp_dx : ∀ z : ℂ, z ∉ K_supp → dx ζ z = 0 ∧ dy ζ z = 0 := fun z hz => by
    by_cases h1 : ‖z - z₀‖ < r / 2
    · exact hζ_in z h1.le
    · have h2 : 3 * r / 4 < ‖z - z₀‖ := by by_contra hle; exact hz ⟨le_of_not_gt h1, le_of_not_gt hle⟩
      have hev : ζ =ᶠ[nhds z] 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds h2)
          fun w hw => hζ_out w (le_of_lt hw)
      exact ⟨by rw [dx_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
             by rw [dy_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
  let O_ann : Set ℂ := {z : ℂ | r / 4 < ‖z - z₀‖ ∧ ‖z - z₀‖ < r}
  have hO_ann : IsOpen O_ann :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hts_sub : tsupport ζ ⊆ Metric.ball z₀ (7 * r / 8) := fun z hz => by
    by_contra hno
    have hgt : 3 * r / 4 < ‖z - z₀‖ := by
      have : 7 * r / 8 ≤ ‖z - z₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hno
      linarith
    exact (notMem_tsupport_iff_eventuallyEq.mpr (Filter.eventually_of_mem
      ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt)
      fun w hw => hζ_out w (le_of_lt hw))) hz
  have hζ_c : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (7 * r / 8))
      (subset_tsupport ζ |>.trans (hts_sub.trans Metric.ball_subset_closedBall))
  let ut := fun p : ℝ × ℂ => fderiv ℝ u p (1, 0)
  let vt := fun p : ℝ × ℂ => fderiv ℝ v p (1, 0)
  let ψ : ℂ → ℝ := fun z => (u (t, z) * vt (t, z) - v (t, z) * ut (t, z)) / (u (t, z) ^ 2 + v (t, z) ^ 2)
  let K_m : Set ℂ := {w : ℂ | 3 * r / 8 ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ 7 * r / 8}
  have hK_m_cpct : IsCompact K_m :=
    (isCompact_closedBall z₀ r).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
      fun w hw => by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hw.2]
  obtain ⟨β, hβ_cd, _, hβ_one, _, hβ_zero⟩ := Mollify.exists_smooth_cutoff hK_m_cpct
    ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const) :
        IsOpen {w : ℂ | 5 * r / 16 < ‖w - z₀‖ ∧ ‖w - z₀‖ < 15 * r / 16})
    fun w hw => ⟨show 5 * r / 16 < ‖w - z₀‖ by linarith [hw.1], show ‖w - z₀‖ < 15 * r / 16 by linarith [hw.2]⟩
  let ψb : ℂ → ℝ := fun z => if z ∈ O_ann then β z * ψ z else 0
  have hcd_dir : ∀ (g : ℝ × ℂ → ℝ) (dir : ℝ × ℂ), ContDiff ℝ smTop g →
      ContDiff ℝ smTop (fun p : ℝ × ℂ => fderiv ℝ g p dir) := fun g dir hg =>
    (hg.fderiv_right (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).clm_apply contDiff_const
  have hψb_cd : ContDiff ℝ smTop ψb := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ O_ann
    · have hPne := hne_t z hz.1.le hz.2.le
      have hev : ψb =ᶠ[nhds z] fun w => β w * ψ w :=
        Filter.eventually_of_mem (hO_ann.mem_nhds hz) fun w hw => ite_eq_left hw
      have hslice : ContDiff ℝ smTop (fun w : ℂ => (t, w)) := contDiff_const.prodMk contDiff_id
      have hut := hu_cd.comp hslice
      have hvt := hv_cd.comp hslice
      have hut' := (hcd_dir u (1, 0) hu_cd).comp hslice
      have hvt' := (hcd_dir v (1, 0) hv_cd).comp hslice
      exact (hβ_cd.contDiffAt.mul (((hut.mul hvt').sub (hvt.mul hut')).contDiffAt.div
        ((hut.pow 2).add (hvt.pow 2)).contDiffAt (normSq_ne_zero_of_ne hPne))).congr_of_eventuallyEq hev
    · have hopen_out : IsOpen {w : ℂ | ‖w - z₀‖ < 5 * r / 16 ∨ 15 * r / 16 < ‖w - z₀‖} :=
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).union
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      have hz_out : z ∈ {w : ℂ | ‖w - z₀‖ < 5 * r / 16 ∨ 15 * r / 16 < ‖w - z₀‖} := by
        by_cases h1 : ‖z - z₀‖ ≤ r / 4
        · exact Or.inl (by linarith)
        · have : r ≤ ‖z - z₀‖ := by by_contra hl; exact hz ⟨lt_of_not_ge h1, lt_of_not_ge hl⟩
          exact Or.inr (by linarith)
      have hev : ψb =ᶠ[nhds z] 0 := Filter.eventually_of_mem (hopen_out.mem_nhds hz_out) fun w hw => by
        have hnw : w ∉ {y : ℂ | 5 * r / 16 < ‖y - z₀‖ ∧ ‖y - z₀‖ < 15 * r / 16} := fun hm => by
          rcases hw with h | h <;> linarith [hm.1, hm.2]
        dsimp [ψb]; split_ifs <;> simp [hβ_zero w hnw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hrew : ∫ z, (-(fderiv ℝ pY (t, z) (1, 0)) * dx ζ z + fderiv ℝ pX (t, z) (1, 0) * dy ζ z) =
      ∫ z, (-(dy ψb z) * dx ζ z + dx ψb z * dy ζ z) := by
    congr 1; funext z
    by_cases hz : z ∈ K_supp
    · have hPne := hne_t z (by linarith [hz.1]) (by linarith [hz.2])
      have hβ_ev : ψb =ᶠ[nhds z] ψ := by
        have ho : IsOpen {w : ℂ | 3 * r / 8 < ‖w - z₀‖ ∧ ‖w - z₀‖ < 7 * r / 8} :=
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
            (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
        filter_upwards [ho.mem_nhds ⟨by linarith [hz.1], by linarith [hz.2]⟩] with w hw
        dsimp [ψb]; rw [ite_eq_left ⟨by linarith [hw.1], by linarith [hw.2]⟩, hβ_one w ⟨hw.1.le, hw.2.le⟩, one_mul]
      have hd_ψb : DifferentiableAt ℝ ψb z := hψb_cd.differentiable smTop_ne_zero z
      rw [dx_eq_fderiv hd_ψb, dy_eq_fderiv hd_ψb, hβ_ev.fderiv_eq,
          phase_homotopy_dir_id hu_cd hv_cd t z 1 hPne,
          phase_homotopy_dir_id hu_cd hv_cd t z Complex.I hPne]
    · have h0 := hsupp_dx z hz; simp [h0.1, h0.2]
  rw [hrew]
  exact closed_form_pair_zero isOpen_univ (contDiff_dx hψb_cd).contDiffOn (contDiff_dy hψb_cd).contDiffOn
    (fun z _ => dx_dy_comm hψb_cd z) hζ hζ_c (Set.subset_univ _)

private lemma hasDerivAt_integral_zero_of_box {G G' : ℝ → ℂ → ℝ} {bound : ℂ → ℝ}
    {t δ : ℝ} (hδ : 0 < δ)
    (hG_int : ∀ s ∈ Metric.ball t (δ / 2), Integrable (G s) volume)
    (hG'_meas : AEStronglyMeasurable (G' t) volume)
    (hbd_le : ∀ z, ∀ s ∈ Metric.ball t (δ / 2), ‖G' s z‖ ≤ bound z)
    (hbd_int : Integrable bound volume)
    (hG_hd : ∀ z, ∀ s ∈ Metric.ball t (δ / 2), HasDerivAt (fun τ => G τ z) (G' s z) s)
    (hzero : ∫ z, G' t z = 0) :
    HasDerivAt (fun s => ∫ z, G s z) 0 t := by
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t (half_pos hδ))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t (half_pos hδ)) fun s hs => (hG_int s hs).aestronglyMeasurable)
    (hG_int t (Metric.mem_ball_self (half_pos hδ)))
    hG'_meas
    (Filter.Eventually.of_forall hbd_le)
    hbd_int
    (Filter.Eventually.of_forall hG_hd)).2
  rwa [hzero] at hdiff

private lemma phase_homotopy_hasDerivAt_zero {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {P : ℝ → ℂ → ℂ} (hP_open : IsOpen {p : ℝ × ℂ | P p.1 p.2 ≠ 0})
    {pX pY dpx dpy : ℝ × ℂ → ℝ}
    (hcd_pX : ContDiffOn ℝ smTop pX {p | P p.1 p.2 ≠ 0})
    (hcd_pY : ContDiffOn ℝ smTop pY {p | P p.1 p.2 ≠ 0})
    (hdpx_eq : ∀ p, dpx p = fderiv ℝ pX p (1, 0))
    (hdpy_eq : ∀ p, dpy p = fderiv ℝ pY p (1, 0))
    (hc_dpx : ContinuousOn dpx {p | P p.1 p.2 ≠ 0})
    (hc_dpy : ContinuousOn dpy {p | P p.1 p.2 ≠ 0})
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, r / 4 ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ r → P t z ≠ 0)
    {ζ : ℂ → ℝ} (hζ : ContDiff ℝ smTop ζ)
    (hsupp_dx : ∀ z : ℂ, z ∉ {w : ℂ | r / 2 ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ 3 * r / 4} → dx ζ z = 0 ∧ dy ζ z = 0)
    (hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ z, (-(dpy (t, z)) * dx ζ z + dpx (t, z) * dy ζ z) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => ∫ z, (-(pY (s, z)) * dx ζ z + pX (s, z) * dy ζ z)) 0 t := by
  let ann : Set ℂ := {z : ℂ | r / 4 ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r}
  have hann_cpct : IsCompact ann :=
    (isCompact_closedBall z₀ r).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
      fun z hz => by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
  let K_supp : Set ℂ := {w : ℂ | r / 2 ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ 3 * r / 4}
  have hK_supp_cpct : IsCompact K_supp :=
    (isCompact_closedBall z₀ r).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
      fun w hw => by rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hw.2, hr]
  have hsub : ({t} : Set ℝ) ×ˢ ann ⊆ {p : ℝ × ℂ | P p.1 p.2 ≠ 0} := fun ⟨s, z⟩ ⟨hs, hz⟩ => by
    rw [Set.mem_singleton_iff] at hs; subst hs; exact hne s ht z hz.1 hz.2
  obtain ⟨U, V, hUo, _, htU, hannV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hann_cpct hP_open hsub
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hUo t (htU (Set.mem_singleton t))
  have hne_loc : ∀ s ∈ Metric.ball t δ, ∀ z ∈ ann, P s z ≠ 0 := fun s hs z hz =>
    hUV (Set.mk_mem_prod (hδU hs) (hannV hz) : (s, z) ∈ U ×ˢ V)
  let G : ℝ → ℂ → ℝ := fun s z => -(pY (s, z)) * dx ζ z + pX (s, z) * dy ζ z
  let G' : ℝ → ℂ → ℝ := fun s z => -(dpy (s, z)) * dx ζ z + dpx (s, z) * dy ζ z
  have hsub_K : ∀ p ∈ Metric.closedBall t (δ / 2) ×ˢ K_supp, P p.1 p.2 ≠ 0 := fun ⟨s, z⟩ ⟨hs, hz⟩ =>
    hne_loc s (Metric.closedBall_subset_ball (by linarith only [hδ]) hs) z
      ⟨by linarith only [hz.1, hr], by linarith only [hz.2, hr]⟩
  have hc_G' : ContinuousOn (fun p : ℝ × ℂ => G' p.1 p.2) (Metric.closedBall t (δ / 2) ×ˢ K_supp) :=
    ((hc_dpy.mono hsub_K).neg.mul ((contDiff_dx hζ).continuous.comp continuous_snd).continuousOn).add
      ((hc_dpx.mono hsub_K).mul ((contDiff_dy hζ).continuous.comp continuous_snd).continuousOn)
  obtain ⟨M_bd, hM_bd⟩ := ((isCompact_closedBall t (δ / 2)).prod hK_supp_cpct).exists_bound_of_continuousOn hc_G'
  let bound : ℂ → ℝ := K_supp.indicator (fun _ => max M_bd 0)
  have hbd_int : Integrable bound volume :=
    (integrableOn_const (hs := hK_supp_cpct.measure_lt_top.ne)).integrable_indicator
      hK_supp_cpct.isClosed.measurableSet
  have hG_int : ∀ s ∈ Metric.ball t (δ / 2), Integrable (G s) volume := fun s hs => by
    have heq_ind : G s = K_supp.indicator (G s) := funext fun z => by
      by_cases hz : z ∈ K_supp
      · simp [hz]
      · simp [hz, G, (hsupp_dx z hz).1, (hsupp_dx z hz).2]
    rw [heq_ind]
    have hcs : ContinuousOn (G s) K_supp := fun z hz => by
      have hPne := hne_loc s (Metric.ball_subset_ball (by linarith only [hδ]) hs) z
        ⟨by linarith only [hz.1, hr], by linarith only [hz.2, hr]⟩
      exact (((hcd_pY.contDiffAt (hP_open.mem_nhds hPne)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).neg.mul
          (contDiff_dx hζ).continuous.continuousAt |>.add
        (((hcd_pX.contDiffAt (hP_open.mem_nhds hPne)).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).mul
          (contDiff_dy hζ).continuous.continuousAt)).continuousWithinAt
    exact (hcs.integrableOn_compact hK_supp_cpct).integrable_indicator hK_supp_cpct.isClosed.measurableSet
  have hG_hd : ∀ z, ∀ s ∈ Metric.ball t (δ / 2), HasDerivAt (fun τ => G τ z) (G' s z) s := fun z s hs => by
    by_cases hz : z ∈ K_supp
    · have hPne := hne_loc s (Metric.ball_subset_ball (by linarith only [hδ]) hs) z
        ⟨by linarith only [hz.1, hr], by linarith only [hz.2, hr]⟩
      have hlin : HasDerivAt (fun τ : ℝ => (τ, z)) ((1 : ℝ), (0 : ℂ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
      have hdX : HasDerivAt (fun τ : ℝ => pX (τ, z)) (dpx (s, z)) s := by
        rw [hdpx_eq]
        exact ((hcd_pX.contDiffAt (hP_open.mem_nhds hPne)).differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt s hlin
      have hdY : HasDerivAt (fun τ : ℝ => pY (τ, z)) (dpy (s, z)) s := by
        rw [hdpy_eq]
        exact ((hcd_pY.contDiffAt (hP_open.mem_nhds hPne)).differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt s hlin
      exact (hdY.neg.mul_const (dx ζ z)).add (hdX.mul_const (dy ζ z))
    · have h0 := hsupp_dx z hz; simp only [G, G', h0.1, h0.2, mul_zero, add_zero]; exact hasDerivAt_const s 0
  have hG'_meas : AEStronglyMeasurable (G' t) volume := by
    have heq_ind : G' t = K_supp.indicator (G' t) := funext fun z => by
      by_cases hz : z ∈ K_supp
      · simp [hz]
      · simp [hz, G', (hsupp_dx z hz).1, (hsupp_dx z hz).2]
    rw [heq_ind]
    have hc_z : ContinuousOn (fun z : ℂ => G' t z) K_supp :=
      ContinuousOn.comp (f := fun z : ℂ => (t, z)) hc_G'
        (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => ⟨Metric.mem_closedBall_self (half_pos hδ).le, hz⟩)
    exact (aestronglyMeasurable_indicator_iff hK_supp_cpct.isClosed.measurableSet).mpr
      (hc_z.aestronglyMeasurable hK_supp_cpct.isClosed.measurableSet)
  have hbd_le : ∀ z, ∀ s ∈ Metric.ball t (δ / 2), ‖G' s z‖ ≤ bound z := fun z s hs => by
    by_cases hz : z ∈ K_supp
    · simp only [bound, Set.indicator_of_mem hz]
      exact (hM_bd (s, z) ⟨Metric.ball_subset_closedBall hs, hz⟩).trans (le_max_left _ _)
    · simp only [bound, Set.indicator_of_notMem hz, G', (hsupp_dx z hz).1, (hsupp_dx z hz).2, mul_zero, add_zero,
        norm_zero, le_rfl]
  exact hasDerivAt_integral_zero_of_box hδ hG_int hG'_meas hbd_le hbd_int hG_hd (hzero t ht)

lemma phase_homotopy_inv {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {P : ℝ → ℂ → ℂ} (hP : ContDiff ℝ smTop (Function.uncurry P))
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, r / 4 ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ r → P t z ≠ 0)
    {ζ : ℂ → ℝ} (hζ : ContDiff ℝ smTop ζ)
    (hζ_in : ∀ z : ℂ, ‖z - z₀‖ ≤ r / 2 → dx ζ z = 0 ∧ dy ζ z = 0)
    (hζ_out : ∀ z : ℂ, 3 * r / 4 ≤ ‖z - z₀‖ → ζ z = 0) :
    ∫ z, (-(phaseY (P 1) z) * dx ζ z + phaseX (P 1) z * dy ζ z) =
    ∫ z, (-(phaseY (P 0) z) * dx ζ z + phaseX (P 0) z * dy ζ z) := by
  have hP_open : IsOpen {p : ℝ × ℂ | P p.1 p.2 ≠ 0} := isOpen_ne.preimage hP.continuous
  have hsupp_dx : ∀ z : ℂ, z ∉ {w : ℂ | r / 2 ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ 3 * r / 4} → dx ζ z = 0 ∧ dy ζ z = 0 :=
    fun z hz => by
      by_cases h1 : ‖z - z₀‖ < r / 2
      · exact hζ_in z h1.le
      · have h2 : 3 * r / 4 < ‖z - z₀‖ := by by_contra hle; exact hz ⟨le_of_not_gt h1, le_of_not_gt hle⟩
        have hev : ζ =ᶠ[nhds z] 0 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds h2)
            fun w hw => hζ_out w (le_of_lt hw)
        exact ⟨by rw [dx_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
               by rw [dy_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
  let u : ℝ × ℂ → ℝ := fun p => (P p.1 p.2).re
  let v : ℝ × ℂ → ℝ := fun p => (P p.1 p.2).im
  have hu_cd : ContDiff ℝ smTop u := Complex.reCLM.contDiff.comp hP
  have hv_cd : ContDiff ℝ smTop v := Complex.imCLM.contDiff.comp hP
  have hdx_eq : ∀ (g : ℝ × ℂ → ℝ), ContDiff ℝ smTop g → ∀ s w,
      dx (fun z => g (s, z)) w = fderiv ℝ g (s, w) (0, 1) := fun g hg s w => by
    unfold dx
    have hlin : HasDerivAt (fun τ : ℝ => (s, w + (τ : ℂ))) ((0 : ℝ), (1 : ℂ)) 0 :=
      (hasDerivAt_const 0 s).prodMk (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w)
    have hfd : HasFDerivAt g (fderiv ℝ g (s, w)) (s, w + ((0 : ℝ) : ℂ)) := by
      simpa using (hg.differentiable smTop_ne_zero (s, w)).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hlin).deriv
  have hdy_eq : ∀ (g : ℝ × ℂ → ℝ), ContDiff ℝ smTop g → ∀ s w,
      dy (fun z => g (s, z)) w = fderiv ℝ g (s, w) (0, Complex.I) := fun g hg s w => by
    unfold dy
    have hlin : HasDerivAt (fun τ : ℝ => (s, w + Complex.I * (τ : ℂ))) ((0 : ℝ), Complex.I) 0 :=
      (hasDerivAt_const 0 s).prodMk
        (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w)
    have hfd : HasFDerivAt g (fderiv ℝ g (s, w)) (s, w + Complex.I * ((0 : ℝ) : ℂ)) := by
      simpa using (hg.differentiable smTop_ne_zero (s, w)).hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hlin).deriv
  have hcd_dir : ∀ (g : ℝ × ℂ → ℝ) (e : ℝ × ℂ), ContDiff ℝ smTop g →
      ContDiff ℝ smTop (fun p : ℝ × ℂ => fderiv ℝ g p e) := fun g e hg =>
    (hg.fderiv_right (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).clm_apply contDiff_const
  let pX : ℝ × ℂ → ℝ := fun p => (u p * fderiv ℝ v p (0, 1) - v p * fderiv ℝ u p (0, 1)) / (u p ^ 2 + v p ^ 2)
  let pY : ℝ × ℂ → ℝ := fun p => (u p * fderiv ℝ v p (0, Complex.I) - v p * fderiv ℝ u p (0, Complex.I)) / (u p ^ 2 + v p ^ 2)
  have hcd_pX : ContDiffOn ℝ smTop pX {p | P p.1 p.2 ≠ 0} := fun p hp =>
    (((hu_cd.mul (hcd_dir v (0, 1) hv_cd)).sub (hv_cd.mul (hcd_dir u (0, 1) hu_cd))).contDiffAt.div
      ((hu_cd.pow 2).add (hv_cd.pow 2)).contDiffAt (normSq_ne_zero_of_ne hp)).contDiffWithinAt
  have hcd_pY : ContDiffOn ℝ smTop pY {p | P p.1 p.2 ≠ 0} := fun p hp =>
    (((hu_cd.mul (hcd_dir v (0, Complex.I) hv_cd)).sub (hv_cd.mul (hcd_dir u (0, Complex.I) hu_cd))).contDiffAt.div
      ((hu_cd.pow 2).add (hv_cd.pow 2)).contDiffAt (normSq_ne_zero_of_ne hp)).contDiffWithinAt
  let dpx : ℝ × ℂ → ℝ := fun p => fderiv ℝ pX p (1, 0)
  let dpy : ℝ × ℂ → ℝ := fun p => fderiv ℝ pY p (1, 0)
  have hc_dpx : ContinuousOn dpx {p | P p.1 p.2 ≠ 0} := fun p hp =>
    (((hcd_pX.contDiffAt (hP_open.mem_nhds hp)).fderiv_right
      (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
  have hc_dpy : ContinuousOn dpy {p | P p.1 p.2 ≠ 0} := fun p hp =>
    (((hcd_pY.contDiffAt (hP_open.mem_nhds hp)).fderiv_right
      (by change WithTop.some (⊤ : WithTop ℕ) + 1 ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
  have hF_eq : ∀ s : ℝ,
      (∫ z, (-(phaseY (P s) z) * dx ζ z + phaseX (P s) z * dy ζ z)) =
      ∫ z, (-(pY (s, z)) * dx ζ z + pX (s, z) * dy ζ z) := fun s => by
    congr 1; funext z
    dsimp only [pX, pY, phaseX, phaseY]
    rw [hdx_eq v hv_cd s z, hdx_eq u hu_cd s z, hdy_eq v hv_cd s z, hdy_eq u hu_cd s z]
  rw [hF_eq 1, hF_eq 0]
  have hhd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => ∫ z, (-(pY (s, z)) * dx ζ z + pX (s, z) * dy ζ z)) 0 t := fun t ht =>
    phase_homotopy_hasDerivAt_zero hr hP_open hcd_pX hcd_pY (fun _ => rfl) (fun _ => rfl)
      hc_dpx hc_dpy hne hζ hsupp_dx
      (fun s hs => phase_homotopy_pair_zero hu_cd hv_cd hr (hne s hs) hζ hζ_in hζ_out) ht
  exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hhd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have hd := (hhd t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 1)
      have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht
      rw [hd.fderivWithin huniq]; simp)
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

/-! ### Winding integral for `(etaX p, etaY p)` and nondegenerate linear maps -/

private lemma hasDerivAt_neg_comp_sq {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ smTop φ) (ρ : ℝ) :
    HasDerivAt (fun t : ℝ => -(φ (t ^ 2))) (-2 * ρ * deriv φ (ρ ^ 2)) ρ := by
  have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * ρ) ρ := by
    have h := hasDerivAt_pow 2 ρ
    convert h using 1; norm_num
  have hd : HasDerivAt φ (deriv φ (ρ ^ 2)) (ρ ^ 2) :=
    ((hφ_cd.of_le (one_le_smTop)).differentiable one_ne_zero (ρ ^ 2)).hasDerivAt
  have hn : HasDerivAt (fun t : ℝ => -(φ (t ^ 2))) (-(deriv φ (ρ ^ 2) * (2 * ρ))) ρ :=
    (hd.comp ρ hp).neg
  simpa [mul_comm, mul_left_comm, mul_assoc] using hn

private lemma radial_bump_integral (p : ℂ) {a b r : ℝ} (ha_pos : 0 < a) (hr : 0 < r)
    (hb_le : b ≤ r ^ 2) {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ smTop φ)
    (hφ_lo : ∀ t ≤ a, φ t = 1) (hφ_hi : ∀ t ≥ b, φ t = 0) :
    ∫ z : ℂ, -2 * deriv φ (‖z - p‖ ^ 2) = 2 * Real.pi := by
  have htr : ∫ z : ℂ, -2 * deriv φ (‖z - p‖ ^ 2) = ∫ z : ℂ, -2 * deriv φ (‖z‖ ^ 2) :=
    MeasureTheory.integral_sub_right_eq_self (fun z : ℂ => -2 * deriv φ (‖z‖ ^ 2)) p
  rw [htr, ← Complex.integral_comp_polarCoord_symm (fun z : ℂ => -2 * deriv φ (‖z‖ ^ 2))]
  have hset_eq2 : ∫ p in polarCoord.target, p.1 • (-2 * deriv φ (‖Complex.polarCoord.symm p‖ ^ 2)) =
      ∫ x in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, (-2 * x.1 * deriv φ (x.1 ^ 2)) * (1 : ℝ) := by
    rw [polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun x hx => ?_
    have hnorm : ‖Complex.polarCoord.symm x‖ = x.1 := by
      rw [Complex.polarCoord_symm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      have hu : ‖(↑(Real.cos x.2) + ↑(Real.sin x.2) * Complex.I : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
        rw [← sq, zero_add, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      rw [hu, mul_one]
    rw [hnorm, smul_eq_mul, mul_one]; ring
  rw [hset_eq2, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun ρ : ℝ => -2 * ρ * deriv φ (ρ ^ 2)) (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 0) (Set.Ioo (-Real.pi) Real.pi)]
  have hang : ∫ _y in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [hang]
  have hrad : ∫ ρ in Set.Ioi (0 : ℝ), -2 * ρ * deriv φ (ρ ^ 2) = 1 := by
    have hsplit : ∫ ρ in Set.Ioi (0 : ℝ), -2 * ρ * deriv φ (ρ ^ 2) =
        ∫ ρ in Set.Ioc (0 : ℝ) r, -2 * ρ * deriv φ (ρ ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1; funext x
      by_cases hx0 : 0 < x
      · by_cases hxr : x ≤ r
        · simp [Set.mem_Ioi.mpr hx0, Set.mem_Ioc.mpr ⟨hx0, hxr⟩]
        · push Not at hxr
          have hd0 : deriv φ (x ^ 2) = 0 :=
            ((hasDerivAt_const (x ^ 2) (0 : ℝ)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioi_mem_nhds (lt_of_le_of_lt hb_le (by nlinarith only [hxr, hr])))
                fun t ht => hφ_hi t (le_of_lt ht))).deriv
          simp [Set.mem_Ioi.mpr hx0, show x ∉ Set.Ioc (0 : ℝ) r from fun h => by linarith only [hxr, h.2], hd0]
      · simp [show x ∉ Set.Ioi (0 : ℝ) from hx0, show x ∉ Set.Ioc (0 : ℝ) r from fun h => hx0 h.1]
    rw [hsplit, ← intervalIntegral.integral_of_le hr.le]
    have hF_hd : ∀ ρ ∈ Set.uIcc (0 : ℝ) r, HasDerivAt (fun t : ℝ => -(φ (t ^ 2))) (-2 * ρ * deriv φ (ρ ^ 2)) ρ :=
      fun ρ _ => hasDerivAt_neg_comp_sq hφ_cd ρ
    have hc_int : Continuous (fun ρ : ℝ => -2 * ρ * deriv φ (ρ ^ 2)) :=
      (continuous_const.mul continuous_id).mul
        (((hφ_cd.continuous_deriv one_le_smTop)).comp (continuous_id.pow 2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_hd (hc_int.intervalIntegrable 0 r)]
    rw [hφ_hi (r ^ 2) hb_le, hφ_lo (0 ^ 2) (by norm_num; exact ha_pos.le)]
    ring
  rw [hrad, one_mul]

private lemma radial_bump_dx (p : ℂ) {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ smTop φ) (z : ℂ) :
    dx (fun w : ℂ => φ ((w.re - p.re) ^ 2 + (w.im - p.im) ^ 2)) z =
      2 * (z.re - p.re) * deriv φ (‖z - p‖ ^ 2) := by
  let g : ℂ → ℝ := fun w => (w.re - p.re) ^ 2 + (w.im - p.im) ^ 2
  have hg_val : g z = ‖z - p‖ ^ 2 := by dsimp [g]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hre : HasFDerivAt (fun w : ℂ => w.re - p.re) Complex.reCLM z :=
    Complex.reCLM.hasFDerivAt.sub_const p.re
  have him : HasFDerivAt (fun w : ℂ => w.im - p.im) Complex.imCLM z :=
    Complex.imCLM.hasFDerivAt.sub_const p.im
  have hg : HasFDerivAt g
      ((2 * (z.re - p.re)) • Complex.reCLM + (2 * (z.im - p.im)) • Complex.imCLM) z := by
    have h1 : HasFDerivAt (fun w : ℂ => (w.re - p.re) ^ 2) ((2 * (z.re - p.re)) • Complex.reCLM) z := by
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using hre.pow 2
    have h2 : HasFDerivAt (fun w : ℂ => (w.im - p.im) ^ 2) ((2 * (z.im - p.im)) • Complex.imCLM) z := by
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using him.pow 2
    exact h1.add h2
  have hφg := (hφ_cd.differentiable smTop_ne_zero (g z)).hasDerivAt.comp_hasFDerivAt z hg
  change dx (φ ∘ g) z = _
  rw [dx_eq_fderiv hφg.differentiableAt, hφg.fderiv, hg_val]
  simp [smul_apply, add_apply, smul_eq_mul]; ring

private lemma radial_bump_dy (p : ℂ) {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ smTop φ) (z : ℂ) :
    dy (fun w : ℂ => φ ((w.re - p.re) ^ 2 + (w.im - p.im) ^ 2)) z =
      2 * (z.im - p.im) * deriv φ (‖z - p‖ ^ 2) := by
  let g : ℂ → ℝ := fun w => (w.re - p.re) ^ 2 + (w.im - p.im) ^ 2
  have hg_val : g z = ‖z - p‖ ^ 2 := by dsimp [g]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hre : HasFDerivAt (fun w : ℂ => w.re - p.re) Complex.reCLM z :=
    Complex.reCLM.hasFDerivAt.sub_const p.re
  have him : HasFDerivAt (fun w : ℂ => w.im - p.im) Complex.imCLM z :=
    Complex.imCLM.hasFDerivAt.sub_const p.im
  have hg : HasFDerivAt g
      ((2 * (z.re - p.re)) • Complex.reCLM + (2 * (z.im - p.im)) • Complex.imCLM) z := by
    have h1 : HasFDerivAt (fun w : ℂ => (w.re - p.re) ^ 2) ((2 * (z.re - p.re)) • Complex.reCLM) z := by
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using hre.pow 2
    have h2 : HasFDerivAt (fun w : ℂ => (w.im - p.im) ^ 2) ((2 * (z.im - p.im)) • Complex.imCLM) z := by
      simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using him.pow 2
    exact h1.add h2
  have hφg := (hφ_cd.differentiable smTop_ne_zero (g z)).hasDerivAt.comp_hasFDerivAt z hg
  change dy (φ ∘ g) z = _
  rw [dy_eq_fderiv hφg.differentiableAt, hφg.fderiv, hg_val]
  simp [smul_apply, add_apply, smul_eq_mul]; ring

private lemma radial_bump_pointwise (p : ℂ) {a : ℝ} (ha_pos : 0 < a) {φ : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ smTop φ) (hφ_lo : ∀ t ≤ a, φ t = 1) (z : ℂ) :
    let ζ₀ : ℂ → ℝ := fun w => φ ((w.re - p.re) ^ 2 + (w.im - p.im) ^ 2)
    (-(etaY p z) * dx ζ₀ z + etaX p z * dy ζ₀ z) = -2 * deriv φ (‖z - p‖ ^ 2) := by
  intro ζ₀
  rw [radial_bump_dx p hφ_cd z, radial_bump_dy p hφ_cd z]
  by_cases hz : z = p
  · subst hz; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, add_zero]
    have hd0 : deriv φ 0 = 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iic_mem_nhds ha_pos) fun t ht => hφ_lo t ht)).deriv
    simp [hd0]
  · have hsq : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 = ‖z - p‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    dsimp [etaX, etaY]
    have hns := normSq_ne_zero_of_ne (sub_ne_zero.mpr hz)
    simp only [Complex.sub_re, Complex.sub_im] at hns
    rw [← hsq]; field_simp [hns]; ring

lemma eta_cutoff_integral (p : ℂ) {r : ℝ} (hr : 0 < r) {ζ : ℂ → ℝ} (hζ : ContDiff ℝ smTop ζ)
    (hζ_in : ∀ z : ℂ, ‖z - p‖ ≤ r / 2 → ζ z = 1)
    (hζ_out : ∀ z : ℂ, 3 * r / 4 ≤ ‖z - p‖ → ζ z = 0) :
    ∫ z, (-(etaY p z) * dx ζ z + etaX p z * dy ζ z) = 2 * Real.pi := by
  let a : ℝ := r ^ 2 / 4
  let b : ℝ := r ^ 2 / 2
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by dsimp [a, b]; nlinarith
  let φ : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t - a) / (b - a))
  have hφ_cd : ContDiff ℝ smTop φ :=
    contDiff_const.sub (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le
      (by change WithTop.some (⊤ : WithTop ℕ) ≤ WithTop.some (⊤ : WithTop ℕ); rfl)).comp
      ((contDiff_id.sub contDiff_const).div_const (b - a)))
  have hφ_lo : ∀ t ≤ a, φ t = 1 := fun t ht => by
    dsimp [φ]; rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]
  have hφ_hi : ∀ t ≥ b, φ t = 0 := fun t ht => by
    dsimp [φ]; rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith), sub_self]
  let ζ₀ : ℂ → ℝ := fun z => φ ((z.re - p.re) ^ 2 + (z.im - p.im) ^ 2)
  have hζ₀_nsq : ∀ z, ζ₀ z = φ (‖z - p‖ ^ 2) := fun z => by
    dsimp [ζ₀]; congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hζ₀_cd : ContDiff ℝ smTop ζ₀ :=
    hφ_cd.comp (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2))
  have hdiff_eq : ∫ z, (-(etaY p z) * dx ζ z + etaX p z * dy ζ z) =
      ∫ z, (-(etaY p z) * dx ζ₀ z + etaX p z * dy ζ₀ z) := by
    let g : ℂ → ℝ := ζ - ζ₀
    have hg_cd : ContDiff ℝ smTop g := hζ.sub hζ₀_cd
    have hg_in : ∀ z, ‖z - p‖ < r / 2 → g z = 0 := fun z hz => by
      dsimp [g]; rw [hζ_in z hz.le, hζ₀_nsq, hφ_lo _ (by dsimp [a]; nlinarith [norm_nonneg (z - p)]), sub_self]
    have hg_out : ∀ z, 3 * r / 4 < ‖z - p‖ → g z = 0 := fun z hz => by
      dsimp [g]; rw [hζ_out z hz.le, hζ₀_nsq, hφ_hi _ (by dsimp [b]; nlinarith [norm_nonneg (z - p)]), sub_self]
    have hg_ts : tsupport g ⊆ ({p}ᶜ : Set ℂ) := fun z hz => by
      intro heq; subst heq
      have hev : g =ᶠ[nhds z] 0 := Filter.eventually_of_mem (Metric.ball_mem_nhds z (half_pos hr)) fun w hw =>
        hg_in w (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz
    have hg_c : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p r) fun z hz => by
        by_contra hno
        have hgt : 3 * r / 4 < ‖z - p‖ := by
          have : r < ‖z - p‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hno
          linarith
        exact hz (hg_out z hgt)
    have h0 := closed_form_pair_zero isOpen_compl_singleton
      (fun z hz => (eta_contDiffAt (by simpa using hz)).1.contDiffWithinAt)
      (fun z hz => (eta_contDiffAt (by simpa using hz)).2.contDiffWithinAt)
      (fun z hz => (eta_closed (by simpa using hz)).symm) hg_cd hg_c hg_ts
    have hdx_s : ∀ z, dx g z = dx ζ z - dx ζ₀ z := fun z => by
      rw [dx_eq_fderiv (hg_cd.differentiable smTop_ne_zero z),
          fderiv_sub (hζ.differentiable smTop_ne_zero z) (hζ₀_cd.differentiable smTop_ne_zero z),
          sub_apply, ← dx_eq_fderiv (hζ.differentiable smTop_ne_zero z), ← dx_eq_fderiv (hζ₀_cd.differentiable smTop_ne_zero z)]
    have hdy_s : ∀ z, dy g z = dy ζ z - dy ζ₀ z := fun z => by
      rw [dy_eq_fderiv (hg_cd.differentiable smTop_ne_zero z),
          fderiv_sub (hζ.differentiable smTop_ne_zero z) (hζ₀_cd.differentiable smTop_ne_zero z),
          sub_apply, ← dy_eq_fderiv (hζ.differentiable smTop_ne_zero z), ← dy_eq_fderiv (hζ₀_cd.differentiable smTop_ne_zero z)]
    have hsupp_k : ∀ (f : ℂ → ℝ), ContDiff ℝ smTop f →
        (∀ z, ‖z - p‖ ≤ r / 2 → f z = 1) → (∀ z, 3 * r / 4 ≤ ‖z - p‖ → f z = 0) →
        Integrable (fun z => -(etaY p z) * dx f z + etaX p z * dy f z) volume := fun f hf hfin hfout => by
      let K := {z : ℂ | r / 2 ≤ ‖z - p‖ ∧ ‖z - p‖ ≤ 3 * r / 4}
      have hKc : IsCompact K := (isCompact_closedBall p r).of_isClosed_subset
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
        fun z hz => by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hz.2]
      have heq_i : (fun z => -(etaY p z) * dx f z + etaX p z * dy f z) =
          K.indicator (fun z => -(etaY p z) * dx f z + etaX p z * dy f z) := funext fun z => by
        by_cases hz : z ∈ K
        · simp [hz]
        · have h0' : dx f z = 0 ∧ dy f z = 0 := by
            by_cases h1 : ‖z - p‖ < r / 2
            · have hev : f =ᶠ[nhds z] fun _ => (1 : ℝ) :=
                Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds h1)
                  fun w hw => hfin w hw.le
              exact ⟨by rw [dx_eq_fderiv (hf.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
                     by rw [dy_eq_fderiv (hf.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
            · have h2 : 3 * r / 4 < ‖z - p‖ := by by_contra hl; exact hz ⟨le_of_not_gt h1, le_of_not_gt hl⟩
              have hev : f =ᶠ[nhds z] 0 :=
                Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds h2)
                  fun w hw => hfout w hw.le
              exact ⟨by rw [dx_eq_fderiv (hf.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
                     by rw [dy_eq_fderiv (hf.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
          simp [hz, h0'.1, h0'.2]
      rw [heq_i]
      have hc : ContinuousOn (fun z => -(etaY p z) * dx f z + etaX p z * dy f z) K := fun z hz => by
        have hne : z ≠ p := fun heq => by subst heq; have h1 := hz.1; rw [sub_self, norm_zero] at h1; linarith
        exact (((eta_contDiffAt hne).2.continuousAt.neg.mul (contDiff_dx hf).continuous.continuousAt).add
          ((eta_contDiffAt hne).1.continuousAt.mul (contDiff_dy hf).continuous.continuousAt)).continuousWithinAt
      exact (hc.integrableOn_compact hKc).integrable_indicator hKc.isClosed.measurableSet
    have hiζ := hsupp_k ζ hζ hζ_in hζ_out
    have hiζ₀ := hsupp_k ζ₀ hζ₀_cd
      (fun z hz => by rw [hζ₀_nsq, hφ_lo _ (by dsimp [a]; nlinarith [norm_nonneg (z - p)])])
      (fun z hz => by rw [hζ₀_nsq, hφ_hi _ (by dsimp [b]; nlinarith [norm_nonneg (z - p)])])
    have hsub_eq : (fun z => -(etaY p z) * dx g z + etaX p z * dy g z) =
        fun z => (-(etaY p z) * dx ζ z + etaX p z * dy ζ z) - (-(etaY p z) * dx ζ₀ z + etaX p z * dy ζ₀ z) :=
      funext fun z => by rw [hdx_s, hdy_s]; ring
    rw [hsub_eq, integral_sub hiζ hiζ₀] at h0; linarith
  rw [hdiff_eq]
  rw [show (fun z => -(etaY p z) * dx ζ₀ z + etaX p z * dy ζ₀ z) = fun z => -2 * deriv φ (‖z - p‖ ^ 2) from
    funext fun z => radial_bump_pointwise p ha_pos hφ_cd hφ_lo z]
  exact radial_bump_integral p ha_pos hr (by dsimp [b]; nlinarith) hφ_cd hφ_lo hφ_hi

/-- Every `ℝ`-linear map `L : ℂ →L[ℝ] ℂ` decomposes as `c₁ * w + c₂ * conj w` with
    `‖c₁‖² - ‖c₂‖² = (L 1).re * (L I).im - (L 1).im * (L I).re`. -/
lemma clm_complex_decomp (L : ℂ →L[ℝ] ℂ) :
    let c₁ := (L 1 - Complex.I * L Complex.I) / 2
    let c₂ := (L 1 + Complex.I * L Complex.I) / 2
    (∀ w : ℂ, L w = c₁ * w + c₂ * starRingEnd ℂ w) ∧
    (‖c₁‖ ^ 2 - ‖c₂‖ ^ 2 = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re) := by
  intro c₁ c₂
  constructor
  · intro w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    apply Complex.ext <;> simp [c₁, c₂, Complex.real_smul] <;> ring
  · have hns : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [hns c₁, hns c₂]; simp [c₁, c₂]; ring

lemma phase_linear_winding (L : ℂ →L[ℝ] ℂ)
    (hdet : (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re ≠ 0)
    {r : ℝ} (hr : 0 < r) {ζ : ℂ → ℝ} (hζ : ContDiff ℝ smTop ζ)
    (hζ_in : ∀ z : ℂ, ‖z‖ ≤ r / 2 → ζ z = 1)
    (hζ_out : ∀ z : ℂ, 3 * r / 4 ≤ ‖z‖ → ζ z = 0) :
    ∫ z, (-(phaseY L z) * dx ζ z + phaseX L z * dy ζ z) =
      2 * Real.pi * if 0 < (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re then 1 else -1 := by
  obtain ⟨hdec, hns_diff⟩ := clm_complex_decomp L
  set c₁ := (L 1 - Complex.I * L Complex.I) / 2
  set c₂ := (L 1 + Complex.I * L Complex.I) / 2
  have hζ_d0 : ∀ z : ℂ, ‖z‖ ≤ r / 2 → dx ζ z = 0 ∧ dy ζ z = 0 := fun z hz => by
    by_cases hlt : ‖z‖ < r / 2
    · have hev : ζ =ᶠ[nhds z] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun w hw => hζ_in w hw.le
      exact ⟨by rw [dx_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
             by rw [dy_eq_fderiv (hζ.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
    · -- continuity of `dx ζ` / `dy ζ` from inside `{‖w‖ < r / 2}`!
      have hseq : ∀ n : ℕ, ‖((1 - 1 / (n + 2 : ℝ)) • z)‖ < r / 2 := fun n => by
        have hnn : 0 ≤ (1 : ℝ) - 1 / (n + 2 : ℝ) := by
          have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          linarith
        rw [norm_smul, Real.norm_of_nonneg hnn]
        have : 1 - 1 / (n + 2 : ℝ) < 1 := by linarith [show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity]
        nlinarith [norm_nonneg z]
      have htend : Tendsto (fun n : ℕ => (1 - 1 / (n + 2 : ℝ)) • z) atTop (nhds z) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
          have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          have h3 : (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) = fun n : ℕ => 1 / ((n : ℝ) + 2) :=
            funext fun n => by push_cast; ring
          rw [h3] at h2; simpa using tendsto_const_nhds.sub h2
        simpa using h1.smul_const z
      have hdx_n : ∀ n : ℕ, dx ζ ((1 - 1 / (n + 2 : ℝ)) • z) = 0 := fun n => by
        have hev : ζ =ᶠ[nhds ((1 - 1 / (n + 2 : ℝ)) • z)] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds (hseq n))
            fun w hw => hζ_in w hw.le
        rw [dx_eq_fderiv (hζ.differentiable smTop_ne_zero _), hev.fderiv_eq]; simp
      have hdy_n : ∀ n : ℕ, dy ζ ((1 - 1 / (n + 2 : ℝ)) • z) = 0 := fun n => by
        have hev : ζ =ᶠ[nhds ((1 - 1 / (n + 2 : ℝ)) • z)] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds (hseq n))
            fun w hw => hζ_in w hw.le
        rw [dy_eq_fderiv (hζ.differentiable smTop_ne_zero _), hev.fderiv_eq]; simp
      exact ⟨tendsto_nhds_unique (((contDiff_dx hζ).continuous.tendsto z).comp htend) (tendsto_const_nhds.congr fun n => (hdx_n n).symm),
             tendsto_nhds_unique (((contDiff_dy hζ).continuous.tendsto z).comp htend) (tendsto_const_nhds.congr fun n => (hdy_n n).symm)⟩
  have hphase_mul : ∀ {c : ℂ} (hc : c ≠ 0) {Q : ℂ → ℂ} (hQ : ContDiff ℝ smTop Q) (z : ℂ),
      phaseX (fun w => c * Q w) z = phaseX Q z ∧ phaseY (fun w => c * Q w) z = phaseY Q z := fun {c} hc {Q} hQ z => by
    have hu := contDiff_re hQ; have hv := contDiff_im hQ
    have hdx_lin : ∀ a b : ℝ, dx (fun w => a * (Q w).re + b * (Q w).im) z =
        a * dx (fun w => (Q w).re) z + b * dx (fun w => (Q w).im) z := fun a b => by
      have ha : DifferentiableAt ℝ (fun w => a * (Q w).re) z := (hu.differentiable smTop_ne_zero z).const_mul a
      have hb : DifferentiableAt ℝ (fun w => b * (Q w).im) z := (hv.differentiable smTop_ne_zero z).const_mul b
      rw [dx_add_at ha hb, dx_eq_fderiv ha, dx_eq_fderiv hb,
          fderiv_const_mul (hu.differentiable smTop_ne_zero z), fderiv_const_mul (hv.differentiable smTop_ne_zero z),
          smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          ← dx_eq_fderiv (hu.differentiable smTop_ne_zero z), ← dx_eq_fderiv (hv.differentiable smTop_ne_zero z)]
    have hdy_lin : ∀ a b : ℝ, dy (fun w => a * (Q w).re + b * (Q w).im) z =
        a * dy (fun w => (Q w).re) z + b * dy (fun w => (Q w).im) z := fun a b => by
      have ha : DifferentiableAt ℝ (fun w => a * (Q w).re) z := (hu.differentiable smTop_ne_zero z).const_mul a
      have hb : DifferentiableAt ℝ (fun w => b * (Q w).im) z := (hv.differentiable smTop_ne_zero z).const_mul b
      rw [dy_add_at ha hb, dy_eq_fderiv ha, dy_eq_fderiv hb,
          fderiv_const_mul (hu.differentiable smTop_ne_zero z), fderiv_const_mul (hv.differentiable smTop_ne_zero z),
          smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          ← dy_eq_fderiv (hu.differentiable smTop_ne_zero z), ← dy_eq_fderiv (hv.differentiable smTop_ne_zero z)]
    have hc_ns : c.re ^ 2 + c.im ^ 2 ≠ 0 := normSq_ne_zero_of_ne hc
    constructor
    · dsimp [phaseX]
      rw [show (fun w => (c * Q w).im) = fun w => c.im * (Q w).re + c.re * (Q w).im from funext fun w => by simp; ring,
          show (fun w => (c * Q w).re) = fun w => c.re * (Q w).re + (-c.im) * (Q w).im from funext fun w => by simp; ring,
          hdx_lin, hdx_lin]
      simp only [Complex.mul_re, Complex.mul_im]
      by_cases hqz : (Q z).re ^ 2 + (Q z).im ^ 2 = 0
      · have h0 : c.re * (Q z).re - c.im * (Q z).im = 0 ∧ c.re * (Q z).im + c.im * (Q z).re = 0 := by
          have hr : (Q z).re = 0 := by nlinarith [sq_nonneg (Q z).re, sq_nonneg (Q z).im]
          have hi : (Q z).im = 0 := by nlinarith [sq_nonneg (Q z).re, sq_nonneg (Q z).im]
          simp [hr, hi]
        simp [hqz, h0.1, h0.2]
      · have hden : (c.re * (Q z).re - c.im * (Q z).im) ^ 2 + (c.re * (Q z).im + c.im * (Q z).re) ^ 2 =
            (c.re ^ 2 + c.im ^ 2) * ((Q z).re ^ 2 + (Q z).im ^ 2) := by ring
        rw [hden]; field_simp [hc_ns, hqz]; ring
    · dsimp [phaseY]
      rw [show (fun w => (c * Q w).im) = fun w => c.im * (Q w).re + c.re * (Q w).im from funext fun w => by simp; ring,
          show (fun w => (c * Q w).re) = fun w => c.re * (Q w).re + (-c.im) * (Q w).im from funext fun w => by simp; ring,
          hdy_lin, hdy_lin]
      simp only [Complex.mul_re, Complex.mul_im]
      by_cases hqz : (Q z).re ^ 2 + (Q z).im ^ 2 = 0
      · have hr : (Q z).re = 0 := by nlinarith [sq_nonneg (Q z).re, sq_nonneg (Q z).im]
        have hi : (Q z).im = 0 := by nlinarith [sq_nonneg (Q z).re, sq_nonneg (Q z).im]
        simp [hr, hi]
      · have hden : (c.re * (Q z).re - c.im * (Q z).im) ^ 2 + (c.re * (Q z).im + c.im * (Q z).re) ^ 2 =
            (c.re ^ 2 + c.im ^ 2) * ((Q z).re ^ 2 + (Q z).im ^ 2) := by ring
        rw [hden]; field_simp [hc_ns, hqz]; ring
  have hphase_id : ∀ z : ℂ, phaseX id z = etaX 0 z ∧ phaseY id z = etaY 0 z := fun z => by
    have hdx_r : dx (fun w : ℂ => w.re) z = 1 := by
      unfold dx; exact ((hasDerivAt_id (0 : ℝ)).const_add z.re |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp)).deriv
    have hdx_i : dx (fun w : ℂ => w.im) z = 0 := by
      unfold dx; exact ((hasDerivAt_const (0 : ℝ) z.im).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp)).deriv
    have hdy_r : dy (fun w : ℂ => w.re) z = 0 := by
      unfold dy; exact ((hasDerivAt_const (0 : ℝ) z.re).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp)).deriv
    have hdy_i : dy (fun w : ℂ => w.im) z = 1 := by
      unfold dy; exact ((hasDerivAt_id (0 : ℝ)).const_add z.im |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp)).deriv
    have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    constructor <;> simp [phaseX, phaseY, etaX, etaY, hdx_r, hdx_i, hdy_r, hdy_i, hns]
  have hphase_conj : ∀ z : ℂ, phaseX (starRingEnd ℂ) z = -(etaX 0 z) ∧ phaseY (starRingEnd ℂ) z = -(etaY 0 z) := fun z => by
    have hdx_r : dx (fun w : ℂ => w.re) z = 1 := by
      unfold dx; exact ((hasDerivAt_id (0 : ℝ)).const_add z.re |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp)).deriv
    have hdx_i : dx (fun w : ℂ => -w.im) z = 0 := by
      unfold dx; exact ((hasDerivAt_const (0 : ℝ) (-z.im)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp)).deriv
    have hdy_r : dy (fun w : ℂ => w.re) z = 0 := by
      unfold dy; exact ((hasDerivAt_const (0 : ℝ) z.re).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp)).deriv
    have hdy_i : dy (fun w : ℂ => -w.im) z = -1 := by
      unfold dy; exact (((hasDerivAt_id (0 : ℝ)).const_add z.im).neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp)).deriv
    have hns : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    constructor <;> simp [phaseX, phaseY, etaX, etaY, hdx_r, hdx_i, hdy_r, hdy_i, neg_div, hns]
  by_cases hpos : 0 < (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re
  · rw [ite_eq_left hpos, mul_one]
    have hlt : ‖c₂‖ < ‖c₁‖ := by nlinarith [norm_nonneg c₁, norm_nonneg c₂, hns_diff]
    have hc₁_ne : c₁ ≠ 0 := fun h => by rw [h, norm_zero] at hlt; linarith [norm_nonneg c₂]
    let H : ℝ → ℂ → ℂ := fun t w => c₁ * w + (t : ℂ) * c₂ * starRingEnd ℂ w
    have hH_cd : ContDiff ℝ smTop (Function.uncurry H) :=
      (contDiff_const.mul contDiff_snd).add
        (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).mul
          (Complex.conjCLE.contDiff.comp contDiff_snd))
    have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, r / 4 ≤ ‖z - 0‖ → ‖z - 0‖ ≤ r → H t z ≠ 0 :=
      fun t ht z hz _ h0 => by
        have h1 : ‖c₁ * z‖ = ‖-((t : ℂ) * c₂ * starRingEnd ℂ z)‖ := congrArg norm (eq_neg_of_add_eq_zero_left h0)
        simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, Complex.norm_conj] at h1
        have hz_pos : 0 < ‖z‖ := by rw [sub_zero] at hz; linarith
        have ht_le : t * ‖c₂‖ ≤ ‖c₂‖ := by nlinarith [ht.2, norm_nonneg c₂]
        have : ‖c₁‖ ≤ ‖c₂‖ := le_of_mul_le_mul_right
          ((h1.trans_le (mul_le_mul_of_nonneg_right ht_le hz_pos.le))) hz_pos
        linarith
    have hinv := phase_homotopy_inv hr hH_cd hne hζ (by simpa using hζ_d0) (by simpa using hζ_out)
    have hH1 : H 1 = L := funext fun w => by dsimp [H]; rw [one_mul, hdec w]
    have hH0 : H 0 = fun w => c₁ * w := funext fun w => by dsimp [H]; simp
    rw [hH1, hH0] at hinv
    rw [hinv]
    have heq_i : (fun z => -(phaseY (fun w => c₁ * w) z) * dx ζ z + phaseX (fun w => c₁ * w) z * dy ζ z) =
        fun z => -(etaY 0 z) * dx ζ z + etaX 0 z * dy ζ z := funext fun z => by
      change -(phaseY (fun w => c₁ * id w) z) * dx ζ z + phaseX (fun w => c₁ * id w) z * dy ζ z = _
      rw [(hphase_mul hc₁_ne contDiff_id z).1, (hphase_mul hc₁_ne contDiff_id z).2,
          (hphase_id z).1, (hphase_id z).2]
    rw [heq_i]
    exact eta_cutoff_integral 0 hr hζ (by simpa using hζ_in) (by simpa using hζ_out)
  · rw [ite_eq_right hpos]
    have hneg : (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hdet
    have hlt : ‖c₁‖ < ‖c₂‖ := by nlinarith [norm_nonneg c₁, norm_nonneg c₂, hns_diff]
    have hc₂_ne : c₂ ≠ 0 := fun h => by rw [h, norm_zero] at hlt; linarith [norm_nonneg c₁]
    let H : ℝ → ℂ → ℂ := fun t w => (t : ℂ) * c₁ * w + c₂ * starRingEnd ℂ w
    have hH_cd : ContDiff ℝ smTop (Function.uncurry H) :=
      (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).mul contDiff_snd).add
        (contDiff_const.mul (Complex.conjCLE.contDiff.comp contDiff_snd))
    have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, r / 4 ≤ ‖z - 0‖ → ‖z - 0‖ ≤ r → H t z ≠ 0 :=
      fun t ht z hz _ h0 => by
        have h1 : ‖c₂ * starRingEnd ℂ z‖ = ‖-((t : ℂ) * c₁ * z)‖ := congrArg norm (eq_neg_of_add_eq_zero_right h0)
        simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, Complex.norm_conj] at h1
        have hz_pos : 0 < ‖z‖ := by rw [sub_zero] at hz; linarith
        have ht_le : t * ‖c₁‖ ≤ ‖c₁‖ := by nlinarith [ht.2, norm_nonneg c₁]
        have : ‖c₂‖ ≤ ‖c₁‖ := le_of_mul_le_mul_right
          ((h1.trans_le (mul_le_mul_of_nonneg_right ht_le hz_pos.le))) hz_pos
        linarith
    have hinv := phase_homotopy_inv hr hH_cd hne hζ (by simpa using hζ_d0) (by simpa using hζ_out)
    have hH1 : H 1 = L := funext fun w => by dsimp [H]; rw [one_mul, hdec w]
    have hH0 : H 0 = fun w => c₂ * starRingEnd ℂ w := funext fun w => by dsimp [H]; simp
    rw [hH1, hH0] at hinv
    rw [hinv]
    have heq_i : (fun z => -(phaseY (fun w => c₂ * starRingEnd ℂ w) z) * dx ζ z +
        phaseX (fun w => c₂ * starRingEnd ℂ w) z * dy ζ z) =
        fun z => -(-(etaY 0 z) * dx ζ z + etaX 0 z * dy ζ z) := funext fun z => by
      change -(phaseY (fun w => c₂ * Complex.conjCLE w) z) * dx ζ z +
        phaseX (fun w => c₂ * Complex.conjCLE w) z * dy ζ z = _
      rw [(hphase_mul hc₂_ne Complex.conjCLE.contDiff z).1, (hphase_mul hc₂_ne Complex.conjCLE.contDiff z).2]
      change -(phaseY (starRingEnd ℂ) z) * dx ζ z + phaseX (starRingEnd ℂ) z * dy ζ z = _
      rw [(hphase_conj z).1, (hphase_conj z).2]; ring
    rw [heq_i, integral_neg, eta_cutoff_integral 0 hr hζ (by simpa using hζ_in) (by simpa using hζ_out)]
    ring

/-! ### Nondegeneracy and local vortex pairing for `D : WeightData Ω` -/


end IntProj
end GeoFreeBdy
