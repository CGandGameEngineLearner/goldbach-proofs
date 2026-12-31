import Mathlib
import Conjectures.EdgePublic.GeoAnnularReconstruction.SepCover

open Finset Filter Topology Set Real
open scoped Classical

noncomputable section

namespace GeoAnnular

/-! ### Helper: `iteratedFDeriv` of `f ∘ L` for `ContDiffAt` and a `ContinuousLinearMap` -/

lemma iteratedFDeriv_comp_clm_right_at {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) {f : F → G} (L : E →L[ℝ] F) {x : E} (hf : ContDiffAt ℝ (k : ℕ) f (L x)) :
    iteratedFDeriv ℝ k (f ∘ L) x = (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ => L) := by
  induction k generalizing x with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    have hf_nhds : ∀ᶠ y in 𝓝 (L x), ContDiffAt ℝ (n : ℕ) f y := by
      have h1 : ContDiffAt ℝ (n : ℕ) f (L x) := hf.of_le (by exact_mod_cast Nat.le_succ n)
      exact h1.eventually (by simp)
    have hev : (fun y => iteratedFDeriv ℝ n (f ∘ L) y) =ᶠ[𝓝 x]
        fun y => (iteratedFDeriv ℝ n f (L y)).compContinuousLinearMap (fun _ => L) := by
      filter_upwards [L.continuous.continuousAt.eventually hf_nhds] with y hy
      exact ih hy
    let hcomp_clm : ContinuousMultilinearMap ℝ (fun _ : Fin n => F) G →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
    have hfd_f : HasFDerivAt (iteratedFDeriv ℝ n f)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => F) G)
          (iteratedFDeriv ℝ (n + 1) f (L x))) (L x) := by
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) (L x) :=
        hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
      have hfd := hdiff.hasFDerivAt
      convert hfd using 1
      ext v m
      rw [continuousMultilinearCurryLeftEquiv_apply, iteratedFDeriv_succ_apply_left]
      rfl
    have hfd_comp : HasFDerivAt (fun y => hcomp_clm (iteratedFDeriv ℝ n f (L y)))
        (hcomp_clm.comp (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => F) G)
          (iteratedFDeriv ℝ (n + 1) f (L x))).comp L)) x :=
      hcomp_clm.hasFDerivAt.comp x (hfd_f.comp x L.hasFDerivAt)
    have hfd_eq : fderiv ℝ (iteratedFDeriv ℝ n (f ∘ L)) x =
        hcomp_clm.comp (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => F) G)
          (iteratedFDeriv ℝ (n + 1) f (L x))).comp L) := by
      rw [hev.fderiv_eq]
      exact hfd_comp.fderiv
    ext m
    rw [iteratedFDeriv_succ_apply_left, hfd_eq]
    simp [hcomp_clm, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
    rfl

/-! ### 2D gradient via `ℂ` and uniform kernel scaling -/

/-- Continuous linear map identifying `ℂ →L[ℝ] ℝ` with a gradient vector in `ℂ`. -/
def gradCLM : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) +
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.apply ℝ ℝ Complex.I) Complex.I)

lemma gradCLM_apply (φ : ℂ →L[ℝ] ℝ) : gradCLM φ = ⟨φ 1, φ Complex.I⟩ := by
  apply Complex.ext <;> simp [gradCLM]

lemma norm_gradCLM_le : ‖gradCLM‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun φ => ?_
  rw [gradCLM_apply]
  have h1 : |φ 1| ≤ ‖φ‖ := by simpa using φ.le_opNorm (1 : ℂ)
  have h2 : |φ Complex.I| ≤ ‖φ‖ := by simpa using φ.le_opNorm Complex.I
  have hsq : ‖(⟨φ 1, φ Complex.I⟩ : ℂ)‖ ^ 2 ≤ (2 * ‖φ‖) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hs1 : φ 1 * φ 1 ≤ ‖φ‖ ^ 2 := by nlinarith [sq_abs (φ 1), abs_nonneg (φ 1), norm_nonneg φ]
    have hs2 : φ Complex.I * φ Complex.I ≤ ‖φ‖ ^ 2 := by
      nlinarith [sq_abs (φ Complex.I), abs_nonneg (φ Complex.I), norm_nonneg φ]
    nlinarith [norm_nonneg φ]
  nlinarith [norm_nonneg (⟨φ 1, φ Complex.I⟩ : ℂ), norm_nonneg φ]

def gradC (f : ℂ → ℝ) (z : ℂ) : ℂ := gradCLM (fderiv ℝ f z)

lemma gradC_eq (f : ℂ → ℝ) (z : ℂ) : gradC f z = ⟨fderiv ℝ f z 1, fderiv ℝ f z Complex.I⟩ :=
  gradCLM_apply _

lemma norm_gradC_le (f : ℂ → ℝ) (z : ℂ) : ‖gradC f z‖ ≤ 2 * ‖fderiv ℝ f z‖ := by
  calc ‖gradC f z‖
      = ‖gradCLM (fderiv ℝ f z)‖ := rfl
    _ ≤ ‖gradCLM‖ * ‖fderiv ℝ f z‖ := gradCLM.le_opNorm _
    _ ≤ 2 * ‖fderiv ℝ f z‖ := by gcongr; exact norm_gradCLM_le

lemma norm_fderiv_le_two_gradC (f : ℂ → ℝ) (z : ℂ) : ‖fderiv ℝ f z‖ ≤ 2 * ‖gradC f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [hv, map_add, map_smul, map_smul]
  have hre : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
  have him : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
  have hg1 : |fderiv ℝ f z 1| ≤ ‖gradC f z‖ := by
    simpa [gradC_eq] using Complex.abs_re_le_norm (gradC f z)
  have hg2 : |fderiv ℝ f z Complex.I| ≤ ‖gradC f z‖ := by
    simpa [gradC_eq] using Complex.abs_im_le_norm (gradC f z)
  calc ‖v.re • fderiv ℝ f z 1 + v.im • fderiv ℝ f z Complex.I‖
      ≤ ‖v.re • fderiv ℝ f z 1‖ + ‖v.im • fderiv ℝ f z Complex.I‖ := norm_add_le _ _
    _ = |v.re| * |fderiv ℝ f z 1| + |v.im| * |fderiv ℝ f z Complex.I| := by
        simp [Real.norm_eq_abs]
    _ ≤ ‖v‖ * ‖gradC f z‖ + ‖v‖ * ‖gradC f z‖ := by
        nlinarith [norm_nonneg v, norm_nonneg (gradC f z), abs_nonneg v.re, abs_nonneg v.im,
          abs_nonneg (fderiv ℝ f z 1), abs_nonneg (fderiv ℝ f z Complex.I)]
    _ = 2 * ‖gradC f z‖ * ‖v‖ := by ring
    _ = 2 * ‖gradC f z‖ * ‖v.re • (1 : ℂ) + v.im • Complex.I‖ := by rw [← hv]

lemma gradC_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℝ) (z : ℂ)
    (hf : ∀ i ∈ S, DifferentiableAt ℝ (f i) z) :
    gradC (fun w => ∑ i ∈ S, f i w) z = ∑ i ∈ S, gradC (f i) z := by
  unfold gradC
  rw [fderiv_fun_sum hf, map_sum]

lemma gradC_sub {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    gradC (fun w => f w - g w) z = gradC f z - gradC g z := by
  unfold gradC
  rw [fderiv_fun_sub hf hg, map_sub]

lemma gradC_const_add (c : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    gradC (fun w => c + f w) z = gradC f z := by
  unfold gradC
  rw [fderiv_const_add]

lemma gradC_const_mul (c : ℝ) {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    gradC (fun w => c * f w) z = (c : ℝ) • gradC f z := by
  unfold gradC
  rw [fderiv_const_mul hf, map_smul]

lemma norm_iteratedFDeriv_gradC_le (j : ℕ) {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ (j + 1 : ℕ) f z) :
    ‖iteratedFDeriv ℝ j (gradC f) z‖ ≤ 2 * ‖iteratedFDeriv ℝ (j + 1) f z‖ := by
  have hfd : ContDiffAt ℝ (j : ℕ) (fderiv ℝ f) z := hf.fderiv_right (by norm_cast)
  have heq : iteratedFDeriv ℝ j (gradC f) z =
      gradCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ f) z) :=
    gradCLM.iteratedFDeriv_comp_left hfd (by norm_cast)
  rw [heq]
  calc ‖gradCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ f) z)‖
      ≤ ‖gradCLM‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ f) z‖ :=
        gradCLM.norm_compContinuousMultilinearMap_le _
    _ ≤ 2 * ‖iteratedFDeriv ℝ j (fderiv ℝ f) z‖ := by gcongr; exact norm_gradCLM_le
    _ = 2 * ‖iteratedFDeriv ℝ (j + 1) f z‖ := by rw [norm_iteratedFDeriv_fderiv]

lemma contDiffAt_gradC {n : ℕ∞} {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (gradC f) z :=
  gradCLM.contDiff.contDiffAt.comp z (hf.fderiv_right le_rfl)

/-! ### Kernel as a smooth function of squared distance -/

def sCoeff (s : ℝ) : ℝ :=
  if 0 < s then -s else if s = 0 then -1 else s

lemma sCoeff_neg (s : ℝ) : sCoeff s < 0 := by
  unfold sCoeff
  split_ifs with h1 h2
  · linarith
  · norm_num
  · exact lt_of_le_of_ne (not_lt.mp h1) h2

lemma sCoeff_ne_zero (s : ℝ) : sCoeff s ≠ 0 := (sCoeff_neg s).ne

def kerSq (s u : ℝ) : ℝ :=
  if 0 < s then u ^ (-s / 2) else if s = 0 then -(1 / 2) * Real.log u else -(u ^ (-s / 2))

lemma kerSq_sq (s : ℝ) {r : ℝ} (hr : 0 < r) : kerSq s (r ^ 2) = kernel s r := by
  unfold kerSq kernel
  split_ifs with h1 h2
  · rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    congr 1; push_cast; ring
  · rw [Real.log_pow]; push_cast; ring
  · rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    congr 2; push_cast; ring

lemma contDiffAt_kerSq (s : ℝ) {u : ℝ} (hu : 0 < u) :
    ContDiffAt ℝ (⊤ : ℕ∞) (kerSq s) u := by
  by_cases h1 : 0 < s
  · have heq : kerSq s = fun x => x ^ (-s / 2) := by ext x; simp [kerSq, h1]
    rw [heq]
    exact contDiffAt_infty.mpr fun _ => Real.contDiffAt_rpow_const (Or.inl hu.ne')
  · by_cases h2 : s = 0
    · have heq : kerSq s = fun x => -(1 / 2) * Real.log x := by ext x; simp [kerSq, h2]
      rw [heq]
      exact contDiffAt_const.mul (Real.contDiffAt_log.mpr hu.ne')
    · have heq : kerSq s = fun x => -(x ^ (-s / 2)) := by ext x; simp [kerSq, h1, h2]
      rw [heq]
      exact (contDiffAt_infty.mpr fun _ => Real.contDiffAt_rpow_const (Or.inl hu.ne')).neg

lemma hasDerivAt_kerSq (s : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (kerSq s) ((sCoeff s / 2) * u ^ (-s / 2 - 1)) u := by
  by_cases h1 : 0 < s
  · have heq : kerSq s = fun x => x ^ (-s / 2) := by ext x; simp [kerSq, h1]
    rw [heq]; simp only [sCoeff, h1, ite_true]
    convert Real.hasDerivAt_rpow_const (p := -s / 2) (Or.inl hu.ne') using 1
  · by_cases h2 : s = 0
    · subst h2
      have heq : kerSq 0 = fun x => -(1 / 2) * Real.log x := by ext x; simp [kerSq]
      rw [heq]; simp only [sCoeff, lt_irrefl, ite_false, ite_true]
      have hlog := Real.hasDerivAt_log hu.ne'
      convert hlog.const_mul (-(1 / 2) : ℝ) using 1
      rw [show -(0 : ℝ) / 2 - 1 = (-1 : ℝ) by ring, Real.rpow_neg_one]
      ring
    · have heq : kerSq s = fun x => -(x ^ (-s / 2)) := by ext x; simp [kerSq, h1, h2]
      rw [heq]; simp only [sCoeff, h1, h2, ite_false]
      convert (Real.hasDerivAt_rpow_const (p := -s / 2) (Or.inl hu.ne')).neg using 1
      ring

/-! ### Pair potentials and gradients (`pairPot`, `pairGrad`, `euclPot`, `euclGrad`, `euclDipole`) -/

def pairPot (s R : ℝ) (w : X) (z : ℂ) : ℝ :=
  kernel s (R * chord (lift R z) w)

def pairGrad (s R : ℝ) (w : X) (z : ℂ) : ℂ :=
  gradC (pairPot s R w) z

def euclPot (s : ℝ) (u : ℂ) (z : ℂ) : ℝ :=
  kernel s ‖z - u‖

def euclGrad (s : ℝ) (u : ℂ) (z : ℂ) : ℂ :=
  gradC (euclPot s u) z

def euclDipole (s : ℝ) (u v z : ℂ) : ℂ :=
  fderiv ℝ (fun w => euclGrad s w z) u v

private lemma hasFDerivAt_complex_norm_sq_sub (u z : ℂ) :
    HasFDerivAt (fun w : ℂ => ‖w - u‖ ^ 2) ((2 : ℝ) • innerSL ℝ (z - u)) z := by
  have heq : (fun w : ℂ => ‖w - u‖ ^ 2) = fun w => (w.re - u.re) ^ 2 + (w.im - u.im) ^ 2 := by
    ext w; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  rw [heq]
  have h1 : HasFDerivAt (fun w : ℂ => w.re - u.re) Complex.reCLM z :=
    Complex.reCLM.hasFDerivAt.sub_const u.re
  have h2 : HasFDerivAt (fun w : ℂ => w.im - u.im) Complex.imCLM z :=
    Complex.imCLM.hasFDerivAt.sub_const u.im
  have h1sq : HasFDerivAt (fun w : ℂ => (w.re - u.re) ^ 2)
      ((2 * (z.re - u.re)) • Complex.reCLM) z := by
    have h0 := (hasDerivAt_pow 2 (z.re - u.re)).comp_hasFDerivAt z h1
    have hcoef : ((2 : ℕ) : ℝ) * (z.re - u.re) ^ (2 - 1) = 2 * (z.re - u.re) := by norm_num
    rw [hcoef] at h0
    exact h0
  have h2sq : HasFDerivAt (fun w : ℂ => (w.im - u.im) ^ 2)
      ((2 * (z.im - u.im)) • Complex.imCLM) z := by
    have h0 := (hasDerivAt_pow 2 (z.im - u.im)).comp_hasFDerivAt z h2
    have hcoef : ((2 : ℕ) : ℝ) * (z.im - u.im) ^ (2 - 1) = 2 * (z.im - u.im) := by norm_num
    rw [hcoef] at h0
    exact h0
  convert h1sq.add h2sq using 1
  ext v
  simp [Complex.inner]
  ring

lemma euclGrad_eq (s : ℝ) {u z : ℂ} (hzu : z ≠ u) :
    euclGrad s u z = ((sCoeff s * ‖z - u‖ ^ (-s - 2) : ℝ) : ℂ) * (z - u) := by
  have hpos : 0 < ‖z - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzu)
  have hsq_pos : 0 < ‖z - u‖ ^ 2 := sq_pos_of_pos hpos
  have hev : euclPot s u =ᶠ[𝓝 z] fun w => kerSq s (‖w - u‖ ^ 2) := by
    have hopen : ∀ᶠ w in 𝓝 z, w ≠ u := isOpen_ne.mem_nhds hzu
    filter_upwards [hopen] with w hw
    unfold euclPot
    exact (kerSq_sq s (norm_pos_iff.mpr (sub_ne_zero.mpr hw))).symm
  have hcomp : HasFDerivAt (fun w => kerSq s (‖w - u‖ ^ 2))
      (((sCoeff s / 2) * (‖z - u‖ ^ 2) ^ (-s / 2 - 1)) • ((2 : ℝ) • innerSL ℝ (z - u))) z := by
    simpa [Function.comp_def] using
      (hasDerivAt_kerSq s hsq_pos).comp_hasFDerivAt z (hasFDerivAt_complex_norm_sq_sub u z)
  have hfd : fderiv ℝ (euclPot s u) z =
      ((sCoeff s * ‖z - u‖ ^ (-s - 2)) • innerSL ℝ (z - u)) := by
    rw [hev.fderiv_eq, hcomp.fderiv]
    have hp : (‖z - u‖ ^ 2) ^ (-s / 2 - 1) = ‖z - u‖ ^ (-s - 2) := by
      rw [← Real.rpow_natCast ‖z - u‖ 2, ← Real.rpow_mul hpos.le]
      congr 1; push_cast; ring
    rw [hp, smul_smul]
    congr 1; ring
  rw [euclGrad, gradC_eq, hfd]
  apply Complex.ext
  · simp [Complex.inner, mul_comm]
  · simp [Complex.inner, mul_comm]

lemma euclGrad_contDiffAt (s : ℝ) {u z : ℂ} (hzu : z ≠ u) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => euclGrad s u w) z := by
  have hopen : ∀ᶠ w in 𝓝 z, w ≠ u := isOpen_ne.mem_nhds hzu
  have hev : (fun w => euclGrad s u w) =ᶠ[𝓝 z]
      fun w => ((sCoeff s * (‖w - u‖ ^ 2) ^ ((-s - 2) / 2) : ℝ) : ℂ) * (w - u) := by
    filter_upwards [hopen] with w hw
    rw [euclGrad_eq s hw]
    have hp : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    rw [← Real.rpow_natCast ‖w - u‖ 2, ← Real.rpow_mul hp.le]
    have hexp : ((2 : ℕ) : ℝ) * ((-s - 2) / 2) = -s - 2 := by push_cast; ring
    rw [hexp]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ‖w - u‖ ^ 2) z := by
    have heq : (fun w : ℂ => ‖w - u‖ ^ 2) = fun w => (Complex.reCLM w - u.re) ^ 2 + (Complex.imCLM w - u.im) ^ 2 := by
      ext w; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; simp [sq]
    rw [heq]
    exact ((Complex.reCLM.contDiff.contDiffAt.sub contDiffAt_const).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.sub contDiffAt_const).pow 2)
  have hpos : (‖z - u‖ ^ 2) ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzu))).ne'
  have hrp0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ ((-s - 2) / 2)) (‖z - u‖ ^ 2) :=
    contDiffAt_infty.mpr fun _ => Real.contDiffAt_rpow_const (Or.inl hpos)
  have hrp : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => (‖w - u‖ ^ 2) ^ ((-s - 2) / 2)) z := by
    simpa [Function.comp_def] using hrp0.comp z hsq
  have hreal : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => sCoeff s * (‖w - u‖ ^ 2) ^ ((-s - 2) / 2)) z :=
    contDiffAt_const.mul hrp
  have hofR : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ((sCoeff s * (‖w - u‖ ^ 2) ^ ((-s - 2) / 2) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hreal
  exact hofR.mul (contDiffAt_id.sub contDiffAt_const)

lemma euclDipole_eq (s : ℝ) {u z : ℂ} (hzu : z ≠ u) (v : ℂ) :
    euclDipole s u v z =
      -(sCoeff s * ‖z - u‖ ^ (-s - 2)) • v +
      (sCoeff s * (s + 2) * ‖z - u‖ ^ (-s - 4) * (z.re * v.re - u.re * v.re + z.im * v.im - u.im * v.im)) • (z - u) := by
  have hpos : 0 < ‖z - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzu)
  have hsq_pos : 0 < ‖z - u‖ ^ 2 := sq_pos_of_pos hpos
  have hev : (fun w => euclGrad s w z) =ᶠ[𝓝 u]
      fun w => (sCoeff s * (‖w - z‖ ^ 2) ^ ((-s - 2) / 2)) • (z - w) := by
    have hopen : ∀ᶠ w in 𝓝 u, z ≠ w :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hzu.symm) fun _ h => h.symm
    filter_upwards [hopen] with w hw
    rw [euclGrad_eq s hw, Complex.real_smul, norm_sub_rev]
    have hp : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
    rw [← Real.rpow_natCast ‖w - z‖ 2, ← Real.rpow_mul hp.le]
    have hexp : ((2 : ℕ) : ℝ) * ((-s - 2) / 2) = -s - 2 := by push_cast; ring
    rw [hexp]
  have hsub : HasFDerivAt (fun w : ℂ => z - w) (-(ContinuousLinearMap.id ℝ ℂ)) u := by
    have h0 : HasFDerivAt (fun w : ℂ => z - w) ((0 : ℂ →L[ℝ] ℂ) - ContinuousLinearMap.id ℝ ℂ) u :=
      (hasFDerivAt_const z u).sub (hasFDerivAt_id (𝕜 := ℝ) u)
    simpa only [zero_sub] using h0
  have hnsq : HasFDerivAt (fun w : ℂ => ‖w - z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (u - z)) u :=
    hasFDerivAt_complex_norm_sq_sub z u
  have hrp : HasFDerivAt (fun w : ℂ => (‖w - z‖ ^ 2) ^ ((-s - 2) / 2))
      ((((-s - 2) / 2) * (‖u - z‖ ^ 2) ^ ((-s - 2) / 2 - 1)) • ((2 : ℝ) • innerSL ℝ (u - z))) u := by
    have hu_sq : (‖u - z‖ ^ 2) ≠ 0 := by rw [norm_sub_rev]; exact hsq_pos.ne'
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := (-s - 2) / 2) (Or.inl hu_sq)).comp_hasFDerivAt u hnsq
  have hsc : HasFDerivAt (fun w : ℂ => sCoeff s * (‖w - z‖ ^ 2) ^ ((-s - 2) / 2))
      (sCoeff s • ((((-s - 2) / 2) * (‖u - z‖ ^ 2) ^ ((-s - 2) / 2 - 1)) • ((2 : ℝ) • innerSL ℝ (u - z)))) u :=
    hrp.const_mul (sCoeff s)
  have hprod : HasFDerivAt (fun w => (sCoeff s * (‖w - z‖ ^ 2) ^ ((-s - 2) / 2)) • (z - w))
      ((sCoeff s * (‖u - z‖ ^ 2) ^ ((-s - 2) / 2)) • (-(ContinuousLinearMap.id ℝ ℂ)) +
        (sCoeff s • ((((-s - 2) / 2) * (‖u - z‖ ^ 2) ^ ((-s - 2) / 2 - 1)) • ((2 : ℝ) • innerSL ℝ (u - z)))).smulRight (z - u)) u :=
    hsc.smul hsub
  rw [euclDipole, hev.fderiv_eq, hprod.fderiv]
  change (sCoeff s * (‖u - z‖ ^ 2) ^ ((-s - 2) / 2)) • (-v) +
      (sCoeff s * (((-s - 2) / 2) * (‖u - z‖ ^ 2) ^ ((-s - 2) / 2 - 1) * (2 * @inner ℝ ℂ _ (u - z) v))) • (z - u) = _
  have hp1 : (‖u - z‖ ^ 2) ^ ((-s - 2) / 2) = ‖z - u‖ ^ (-s - 2) := by
    rw [norm_sub_rev, ← Real.rpow_natCast ‖z - u‖ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
  have hp2 : (‖u - z‖ ^ 2) ^ ((-s - 2) / 2 - 1) = ‖z - u‖ ^ (-s - 4) := by
    rw [norm_sub_rev, ← Real.rpow_natCast ‖z - u‖ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
  rw [hp1, hp2]
  have hin : @inner ℝ ℂ _ (u - z) v = -(z.re * v.re - u.re * v.re + z.im * v.im - u.im * v.im) := by
    simp [Complex.inner]; ring
  rw [hin, smul_neg, ← neg_smul]
  congr 1
  congr 1
  ring

/-! ### Compact rescaling for uniform `k`-th derivative bounds on `S²` -/

/-- Normalized lift displacement `(lift R (y' + r ζ) - lift R y') / (r / R)`, smooth at `α = 0`. -/
def baseLift (α : ℝ) (β ζ : ℂ) : X :=
  fun i => match i with
  | 0 => ζ.re
  | 1 => ζ.im
  | 2 => -(2 * (β.re * ζ.re + β.im * ζ.im) + α * ‖ζ‖ ^ 2) /
      (Real.sqrt (1 - ‖β + (α : ℂ) * ζ‖ ^ 2) + Real.sqrt (1 - ‖β‖ ^ 2))

lemma baseLift_eq_scaled {R r : ℝ} (hR : 0 < R) (_hr : 0 < r) {y' ζ : ℂ}
    (hy' : ‖y'‖ ≤ R / 4) (hζ : ‖r • ζ‖ ≤ R / 3) :
    ∀ k, (r / R) * baseLift (r / R) (y' / R) ζ k = lift R (y' + (r : ℂ) * ζ) k - lift R y' k := by
  have hyz_norm : ‖y' + (r : ℂ) * ζ‖ ≤ 7 * R / 12 := by
    calc ‖y' + (r : ℂ) * ζ‖
        ≤ ‖y'‖ + ‖(r : ℂ) * ζ‖ := norm_add_le _ _
      _ = ‖y'‖ + ‖r • ζ‖ := by rw [Complex.real_smul]
      _ ≤ R / 4 + R / 3 := by linarith
      _ = 7 * R / 12 := by ring
  intro k
  fin_cases k
  · dsimp [baseLift, lift]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  · dsimp [baseLift, lift]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  · dsimp [baseLift, lift]
    set a := 1 - ‖y' + (r : ℂ) * ζ‖ ^ 2 / R ^ 2
    set b := 1 - ‖y'‖ ^ 2 / R ^ 2
    have ha : 0 < a := by
      dsimp [a]
      have : ‖y' + (r : ℂ) * ζ‖ ^ 2 / R ^ 2 ≤ 49 / 144 := by
        rw [div_le_iff₀ (sq_pos_of_pos hR)]
        nlinarith [norm_nonneg (y' + (r : ℂ) * ζ)]
      linarith
    have hb : 0 < b := by
      dsimp [b]
      have : ‖y'‖ ^ 2 / R ^ 2 ≤ 1 / 16 := by
        rw [div_le_iff₀ (sq_pos_of_pos hR)]
        nlinarith [norm_nonneg y']
      linarith
    have hden_pos : 0 < Real.sqrt a + Real.sqrt b := by positivity
    have ha_eq : 1 - ‖y' / (R : ℂ) + ((r / R : ℝ) : ℂ) * ζ‖ ^ 2 = a := by
      dsimp [a]
      have heq : y' / (R : ℂ) + ((r / R : ℝ) : ℂ) * ζ = (y' + (r : ℂ) * ζ) / (R : ℂ) := by
        push_cast; field_simp [hR.ne']
      rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_pow]
    have hb_eq : 1 - ‖y' / (R : ℂ)‖ ^ 2 = b := by
      dsimp [b]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_pow]
    rw [ha_eq, hb_eq]
    have hdiff_sq : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    have hnum : a - b =
        -(r / R) * (2 * ((y' / (R : ℂ)).re * ζ.re + (y' / (R : ℂ)).im * ζ.im) + (r / R) * ‖ζ‖ ^ 2) := by
      dsimp [a, b]
      have h1 : ‖y' + (r : ℂ) * ζ‖ ^ 2 =
          ‖y'‖ ^ 2 + 2 * r * (y'.re * ζ.re + y'.im * ζ.im) + r ^ 2 * ‖ζ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply,
          Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hre : (y' / (R : ℂ)).re = y'.re / R := by simp [Complex.div_ofReal_re]
      have him : (y' / (R : ℂ)).im = y'.im / R := by simp [Complex.div_ofReal_im]
      rw [h1, hre, him]
      field_simp [hR.ne']
      ring
    rw [mul_div_assoc', div_eq_iff hden_pos.ne']
    linarith

def rescaledSqDist (α : ℝ) (β : ℂ) (q : X) (ζ : ℂ) : ℝ :=
  ∑ k, (baseLift α β ζ k - q k) ^ 2

lemma rescaledSqDist_pos {α : ℝ} {β ζ : ℂ} {q : X}
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (hβ : ‖β‖ ≤ 1 / 4) (hζ : ‖ζ‖ ≤ 1 / 4)
    (hαζ : α * ‖ζ‖ ≤ 1 / 4) (hq : sphere q) :
    1 / 4 ≤ rescaledSqDist α β q ζ := by
  have hβζ : ‖β + (α : ℂ) * ζ‖ ≤ 1 / 2 := by
    calc ‖β + (α : ℂ) * ζ‖
        ≤ ‖β‖ + ‖(α : ℂ) * ζ‖ := norm_add_le _ _
      _ = ‖β‖ + α * ‖ζ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0]
      _ ≤ 1 / 4 + 1 / 4 := by linarith
      _ = 1 / 2 := by ring
  have hden1 : 3 / 4 ≤ Real.sqrt (1 - ‖β + (α : ℂ) * ζ‖ ^ 2) := by
    refine (Real.le_sqrt (by norm_num) (by nlinarith [norm_nonneg (β + (α : ℂ) * ζ)])).2 ?_
    nlinarith [norm_nonneg (β + (α : ℂ) * ζ)]
  have hden2 : 3 / 4 ≤ Real.sqrt (1 - ‖β‖ ^ 2) := by
    refine (Real.le_sqrt (by norm_num) (by nlinarith [norm_nonneg β])).2 ?_
    nlinarith [norm_nonneg β]
  have hden : 3 / 2 ≤ Real.sqrt (1 - ‖β + (α : ℂ) * ζ‖ ^ 2) + Real.sqrt (1 - ‖β‖ ^ 2) := by linarith
  have hnum : |2 * (β.re * ζ.re + β.im * ζ.im) + α * ‖ζ‖ ^ 2| ≤ 3 / 8 := by
    have hre1 : |β.re| ≤ 1 / 4 := (Complex.abs_re_le_norm β).trans hβ
    have him1 : |β.im| ≤ 1 / 4 := (Complex.abs_im_le_norm β).trans hβ
    have hre2 : |ζ.re| ≤ 1 / 4 := (Complex.abs_re_le_norm ζ).trans hζ
    have him2 : |ζ.im| ≤ 1 / 4 := (Complex.abs_im_le_norm ζ).trans hζ
    have hdot : |β.re * ζ.re + β.im * ζ.im| ≤ 1 / 8 := by
      calc |β.re * ζ.re + β.im * ζ.im|
          ≤ |β.re * ζ.re| + |β.im * ζ.im| := abs_add_le _ _
        _ = |β.re| * |ζ.re| + |β.im| * |ζ.im| := by simp [abs_mul]
        _ ≤ (1 / 4) * (1 / 4) + (1 / 4) * (1 / 4) := by
            nlinarith [abs_nonneg β.re, abs_nonneg β.im, abs_nonneg ζ.re, abs_nonneg ζ.im]
        _ = 1 / 8 := by ring
    have hq2 : |α * ‖ζ‖ ^ 2| ≤ 1 / 8 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg ζ]
    calc |2 * (β.re * ζ.re + β.im * ζ.im) + α * ‖ζ‖ ^ 2|
        ≤ |2 * (β.re * ζ.re + β.im * ζ.im)| + |α * ‖ζ‖ ^ 2| := abs_add_le _ _
      _ = 2 * |β.re * ζ.re + β.im * ζ.im| + |α * ‖ζ‖ ^ 2| := by rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * (1 / 8) + 1 / 8 := by linarith
      _ = 3 / 8 := by ring
  have hb2 : |baseLift α β ζ 2| ≤ 1 / 4 := by
    dsimp [baseLift]
    rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < Real.sqrt (1 - ‖β + (α : ℂ) * ζ‖ ^ 2) + Real.sqrt (1 - ‖β‖ ^ 2))]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hbsq : ∑ k, (baseLift α β ζ k) ^ 2 ≤ 1 / 8 := by
    rw [Fin.sum_univ_three]
    have hnsq : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hb2sq : (baseLift α β ζ 2) ^ 2 ≤ 1 / 16 := by
      have habs := sq_abs (baseLift α β ζ 2)
      nlinarith [abs_nonneg (baseLift α β ζ 2)]
    change ζ.re ^ 2 + ζ.im ^ 2 + (baseLift α β ζ 2) ^ 2 ≤ 1 / 8
    nlinarith [norm_nonneg ζ]
  have hqsq : ∑ k, (q k) ^ 2 = 1 := (sphere_iff_sq q).mp hq
  have hcs : (∑ k, baseLift α β ζ k * q k) ^ 2 ≤ (∑ k, (baseLift α β ζ k) ^ 2) * (∑ k, (q k) ^ 2) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    nlinarith [sq_nonneg (baseLift α β ζ 0 * q 1 - baseLift α β ζ 1 * q 0),
      sq_nonneg (baseLift α β ζ 0 * q 2 - baseLift α β ζ 2 * q 0),
      sq_nonneg (baseLift α β ζ 1 * q 2 - baseLift α β ζ 2 * q 1)]
  have hdot_le : ∑ k, baseLift α β ζ k * q k ≤ 3 / 8 := by
    nlinarith [sq_nonneg (∑ k, baseLift α β ζ k * q k)]
  unfold rescaledSqDist
  have hexp : ∑ k, (baseLift α β ζ k - q k) ^ 2 =
      (∑ k, (baseLift α β ζ k) ^ 2) - 2 * (∑ k, baseLift α β ζ k * q k) + (∑ k, (q k) ^ 2) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring
  rw [hexp, hqsq]
  have hnn : 0 ≤ ∑ k, (baseLift α β ζ k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private abbrev Param := ℝ × ℂ × X × ℂ

private def compactK : Set Param :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ ‖p.2.1‖ ≤ 1 / 4 ∧ sphere p.2.2.1 ∧
    ‖p.2.2.2‖ ≤ 1 / 4 ∧ p.1 * ‖p.2.2.2‖ ≤ 1 / 4}

private def openU : Set Param :=
  {p | ‖p.2.1‖ ^ 2 < 1 ∧ ‖p.2.1 + (p.1 : ℂ) * p.2.2.2‖ ^ 2 < 1 ∧
    0 < rescaledSqDist p.1 p.2.1 p.2.2.1 p.2.2.2}

private lemma compactK_isCompact : IsCompact compactK := by
  have hbox : IsCompact (Set.Icc (0 : ℝ) 2 ×ˢ
      (Metric.closedBall (0 : ℂ) (1 / 4) ×ˢ
        (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) ×ˢ
          Metric.closedBall (0 : ℂ) (1 / 4)))) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_closedBall _ _)))
  refine hbox.of_isClosed_subset ?_ ?_
  · have hc1 : IsClosed {p : Param | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
    have hc2 : IsClosed {p : Param | p.1 ≤ 2} := isClosed_le continuous_fst continuous_const
    have hc3 : IsClosed {p : Param | ‖p.2.1‖ ≤ 1 / 4} :=
      isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
    have hc4 : IsClosed {p : Param | sphere p.2.2.1} := by
      have hcont : Continuous (fun p : Param => dot p.2.2.1 p.2.2.1) := by
        unfold dot
        have : (fun p : Param => ∑ i : Fin 3, p.2.2.1 i * p.2.2.1 i) =
            fun p => p.2.2.1 0 * p.2.2.1 0 + p.2.2.1 1 * p.2.2.1 1 + p.2.2.1 2 * p.2.2.1 2 := by
          ext p; rw [Fin.sum_univ_three]
        rw [this]; fun_prop
      exact isClosed_eq hcont continuous_const
    have hc5 : IsClosed {p : Param | ‖p.2.2.2‖ ≤ 1 / 4} :=
      isClosed_le (continuous_norm.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))) continuous_const
    have hc6 : IsClosed {p : Param | p.1 * ‖p.2.2.2‖ ≤ 1 / 4} :=
      isClosed_le (continuous_fst.mul (continuous_norm.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))) continuous_const
    exact hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter hc6))))
  · intro p ⟨h1, h2, h3, h4, h5, _⟩
    refine ⟨⟨h1, h2⟩, ?_, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using h3
    · intro k _
      have hsq : (p.2.2.1 k) ^ 2 ≤ 1 := by
        rw [← (sphere_iff_sq _).mp h4]
        exact Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ k)
      exact ⟨by nlinarith, by nlinarith⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using h5

private lemma compactK_subset_openU : compactK ⊆ openU := by
  intro p ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨by nlinarith [norm_nonneg p.2.1], ?_, ?_⟩
  · have hβζ : ‖p.2.1 + (p.1 : ℂ) * p.2.2.2‖ ≤ 1 / 2 := by
      calc ‖p.2.1 + (p.1 : ℂ) * p.2.2.2‖
          ≤ ‖p.2.1‖ + ‖(p.1 : ℂ) * p.2.2.2‖ := norm_add_le _ _
        _ = ‖p.2.1‖ + p.1 * ‖p.2.2.2‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
        _ ≤ 1 / 4 + 1 / 4 := by linarith
        _ = 1 / 2 := by ring
    nlinarith [norm_nonneg (p.2.1 + (p.1 : ℂ) * p.2.2.2)]
  · linarith [rescaledSqDist_pos h1 h2 h3 h5 h6 h4]

private lemma contDiffAt_rescaledPhi (s : ℝ) {p : Param} (hp : p ∈ openU) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => kerSq s (rescaledSqDist x.1 x.2.1 x.2.2.1 x.2.2.2)) p := by
  rcases hp with ⟨h1, h2, h3⟩
  have hnormSq_cd : ∀ (f : Param → ℂ), ContDiffAt ℝ (⊤ : ℕ∞) f p →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x => ‖f x‖ ^ 2) p := by
    intro f hf
    have heq : (fun x => ‖f x‖ ^ 2) = fun x => (Complex.reCLM (f x)) ^ 2 + (Complex.imCLM (f x)) ^ 2 := by
      ext x; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [heq]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp p hf).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp p hf).pow 2)
  have hfst : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.1) p := contDiffAt_fst
  have hβ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.2.2.1) p :=
    contDiffAt_fst.comp p (contDiffAt_snd.comp p contDiffAt_snd)
  have hζ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.2.2.2) p :=
    contDiffAt_snd.comp p (contDiffAt_snd.comp p contDiffAt_snd)
  have hβζ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.2.1 + (x.1 : ℂ) * x.2.2.2) p :=
    hβ.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hfst).mul hζ)
  have hsq1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => 1 - ‖x.2.1 + (x.1 : ℂ) * x.2.2.2‖ ^ 2) p :=
    contDiffAt_const.sub (hnormSq_cd _ hβζ)
  have hsq2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => 1 - ‖x.2.1‖ ^ 2) p :=
    contDiffAt_const.sub (hnormSq_cd _ hβ)
  have hrt1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => Real.sqrt (1 - ‖x.2.1 + (x.1 : ℂ) * x.2.2.2‖ ^ 2)) p :=
    (Real.contDiffAt_sqrt (by linarith)).comp p hsq1
  have hrt2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => Real.sqrt (1 - ‖x.2.1‖ ^ 2)) p :=
    (Real.contDiffAt_sqrt (by linarith)).comp p hsq2
  have hden_ne : Real.sqrt (1 - ‖p.2.1 + (p.1 : ℂ) * p.2.2.2‖ ^ 2) + Real.sqrt (1 - ‖p.2.1‖ ^ 2) ≠ 0 :=
    (add_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))).ne'
  have hreβ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.2.1.re) p := Complex.reCLM.contDiff.contDiffAt.comp p hβ
  have himβ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.2.1.im) p := Complex.imCLM.contDiff.contDiffAt.comp p hβ
  have hreζ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.2.2.2.re) p := Complex.reCLM.contDiff.contDiffAt.comp p hζ
  have himζ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.2.2.2.im) p := Complex.imCLM.contDiff.contDiffAt.comp p hζ
  have hb2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => baseLift x.1 x.2.1 x.2.2.2 2) p := by
    dsimp [baseLift]
    have hnum_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param =>
        -(2 * (x.2.1.re * x.2.2.2.re + x.2.1.im * x.2.2.2.im) + x.1 * ‖x.2.2.2‖ ^ 2)) p :=
      ((contDiffAt_const.mul ((hreβ.mul hreζ).add (himβ.mul himζ))).add (hfst.mul (hnormSq_cd _ hζ))).neg
    exact hnum_cd.div (hrt1.add hrt2) hden_ne
  have hres_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => rescaledSqDist x.1 x.2.1 x.2.2.1 x.2.2.2) p := by
    have heq : (fun x : Param => rescaledSqDist x.1 x.2.1 x.2.2.1 x.2.2.2) =
        fun x => (x.2.2.2.re - x.2.2.1 0) ^ 2 + (x.2.2.2.im - x.2.2.1 1) ^ 2 +
          (baseLift x.1 x.2.1 x.2.2.2 2 - x.2.2.1 2) ^ 2 := by
      ext x; unfold rescaledSqDist; rw [Fin.sum_univ_three]; rfl
    rw [heq]
    have hq0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.2.2.1 0) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.contDiffAt.comp p hq
    have hq1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.2.2.1 1) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.contDiffAt.comp p hq
    have hq2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Param => x.2.2.1 2) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp p hq
    exact (((hreζ.sub hq0).pow 2).add ((himζ.sub hq1).pow 2)).add ((hb2.sub hq2).pow 2)
  exact (contDiffAt_kerSq s h3).comp p hres_cd

private lemma openU_isOpen : IsOpen openU := by
  have hc_fst : Continuous (fun p : Param => p.1) := continuous_fst
  have hc_β : Continuous (fun p : Param => p.2.1) := continuous_fst.comp continuous_snd
  have hc_q : Continuous (fun p : Param => p.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hc_ζ : Continuous (fun p : Param => p.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hc_βζ : Continuous (fun p : Param => p.2.1 + (p.1 : ℂ) * p.2.2.2) :=
    hc_β.add ((Complex.continuous_ofReal.comp hc_fst).mul hc_ζ)
  have h1 : IsOpen {p : Param | ‖p.2.1‖ ^ 2 < 1} := isOpen_lt (hc_β.norm.pow 2) continuous_const
  have h2 : IsOpen {p : Param | ‖p.2.1 + (p.1 : ℂ) * p.2.2.2‖ ^ 2 < 1} :=
    isOpen_lt (hc_βζ.norm.pow 2) continuous_const
  have h12 : IsOpen ({p : Param | ‖p.2.1‖ ^ 2 < 1} ∩ {p : Param | ‖p.2.1 + (p.1 : ℂ) * p.2.2.2‖ ^ 2 < 1}) :=
    h1.inter h2
  have hcont : ContinuousOn (fun p : Param => rescaledSqDist p.1 p.2.1 p.2.2.1 p.2.2.2)
      ({p : Param | ‖p.2.1‖ ^ 2 < 1} ∩ {p : Param | ‖p.2.1 + (p.1 : ℂ) * p.2.2.2‖ ^ 2 < 1}) := by
    intro p ⟨hp1, hp2⟩
    have hp1' : ‖p.2.1‖ ^ 2 < 1 := hp1
    have hp2' : ‖p.2.1 + (p.1 : ℂ) * p.2.2.2‖ ^ 2 < 1 := hp2
    have hden_ne : Real.sqrt (1 - ‖p.2.1 + (p.1 : ℂ) * p.2.2.2‖ ^ 2) + Real.sqrt (1 - ‖p.2.1‖ ^ 2) ≠ 0 :=
      (add_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))).ne'
    have hc_reβ : Continuous (fun x : Param => x.2.1.re) := Complex.continuous_re.comp hc_β
    have hc_imβ : Continuous (fun x : Param => x.2.1.im) := Complex.continuous_im.comp hc_β
    have hc_reζ : Continuous (fun x : Param => x.2.2.2.re) := Complex.continuous_re.comp hc_ζ
    have hc_imζ : Continuous (fun x : Param => x.2.2.2.im) := Complex.continuous_im.comp hc_ζ
    have hc_num : Continuous (fun x : Param =>
        -(2 * (x.2.1.re * x.2.2.2.re + x.2.1.im * x.2.2.2.im) + x.1 * ‖x.2.2.2‖ ^ 2)) :=
      ((continuous_const.mul ((hc_reβ.mul hc_reζ).add (hc_imβ.mul hc_imζ))).add (hc_fst.mul (hc_ζ.norm.pow 2))).neg
    have hc_den : Continuous (fun x : Param =>
        Real.sqrt (1 - ‖x.2.1 + (x.1 : ℂ) * x.2.2.2‖ ^ 2) + Real.sqrt (1 - ‖x.2.1‖ ^ 2)) :=
      (Real.continuous_sqrt.comp (continuous_const.sub (hc_βζ.norm.pow 2))).add
        (Real.continuous_sqrt.comp (continuous_const.sub (hc_β.norm.pow 2)))
    have hca_b2 : ContinuousAt (fun x : Param => baseLift x.1 x.2.1 x.2.2.2 2) p :=
      hc_num.continuousAt.div hc_den.continuousAt hden_ne
    have hq0 : Continuous (fun x : Param => x.2.2.1 0) := (continuous_apply 0).comp hc_q
    have hq1 : Continuous (fun x : Param => x.2.2.1 1) := (continuous_apply 1).comp hc_q
    have hq2 : Continuous (fun x : Param => x.2.2.1 2) := (continuous_apply 2).comp hc_q
    have hca : ContinuousAt (fun x : Param =>
        (x.2.2.2.re - x.2.2.1 0) ^ 2 + (x.2.2.2.im - x.2.2.1 1) ^ 2 +
          (baseLift x.1 x.2.1 x.2.2.2 2 - x.2.2.1 2) ^ 2) p :=
      (((hc_reζ.sub hq0).pow 2).add ((hc_imζ.sub hq1).pow 2)).continuousAt.add
        ((hca_b2.sub hq2.continuousAt).pow 2)
    have heq : (fun x : Param => rescaledSqDist x.1 x.2.1 x.2.2.1 x.2.2.2) =
        fun x => (x.2.2.2.re - x.2.2.1 0) ^ 2 + (x.2.2.2.im - x.2.2.1 1) ^ 2 +
          (baseLift x.1 x.2.1 x.2.2.2 2 - x.2.2.1 2) ^ 2 := by
      ext x; unfold rescaledSqDist; rw [Fin.sum_univ_three]; rfl
    rw [heq]
    exact hca.continuousWithinAt
  have h3 := hcont.isOpen_inter_preimage h12 (isOpen_Ioi (a := (0 : ℝ)))
  convert h3 using 1
  ext p; simp [openU, and_assoc]

/-- Uniform `j`-th derivative bound for `pairPot s R w` (`j ≥ 1`) by compact rescaling. -/
theorem norm_iteratedFDeriv_pairPot_le (s : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ}, 0 < R → ∀ {y' : ℂ}, ‖y'‖ ≤ R / 4 →
        ∀ {w : X}, sphere w → 0 < R * chord (lift R y') w →
        ∀ {z : ℂ}, ‖z - y'‖ ≤ (R * chord (lift R y') w) / 4 →
        ‖z - y'‖ ≤ R / 4 →
        ContDiffAt ℝ (⊤ : ℕ∞) (pairPot s R w) z ∧
        ‖iteratedFDeriv ℝ j (pairPot s R w) z‖ ≤ C * (R * chord (lift R y') w) ^ (-s - (j : ℝ)) := by
  let Φ : Param → ℝ := fun x => kerSq s (rescaledSqDist x.1 x.2.1 x.2.2.1 x.2.2.2)
  have hcont_d : ContinuousOn (fun p => ‖iteratedFDeriv ℝ j Φ p‖) compactK := by
    intro p hp
    have hcd := contDiffAt_rescaledPhi s (compactK_subset_openU hp)
    exact (hcd.continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousWithinAt
  obtain ⟨M, hM⟩ := compactK_isCompact.exists_bound_of_continuousOn hcont_d
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro R hR y' hy' w hw hr_pos z hz1 hz2
  set r := R * chord (lift R y') w
  set α := r / R
  set β : ℂ := y' / (R : ℂ)
  set q : X := fun k => (R / r) * (w k - lift R y' k)
  set ζ0 : ℂ := (z - y') / (r : ℂ)
  have hα0 : 0 ≤ α := div_nonneg hr_pos.le hR.le
  have hα2 : α ≤ 2 := by
    dsimp [α, r]
    rw [mul_div_cancel_left₀ _ hR.ne']
    exact chord_le_two (lift_sphere hR (by linarith)) hw
  have hβ : ‖β‖ ≤ 1 / 4 := by
    dsimp [β]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact (div_le_iff₀ hR).mpr (by linarith)
  have hq : sphere q := by
    rw [sphere_iff_sq]
    dsimp [q]
    simp_rw [mul_pow, ← Finset.mul_sum, ← chord_sq, chord_symm w (lift R y')]
    have hr_sq : r ^ 2 = R ^ 2 * (chord (lift R y') w) ^ 2 := by dsimp [r]; ring
    field_simp [hr_pos.ne']
    linarith
  have hζ0 : ‖ζ0‖ ≤ 1 / 4 := by
    dsimp [ζ0]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact (div_le_iff₀ hr_pos).mpr (by linarith)
  have hαζ0 : α * ‖ζ0‖ ≤ 1 / 4 := by
    dsimp [α, ζ0]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have : r / R * (‖z - y'‖ / r) = ‖z - y'‖ / R := by field_simp [hr_pos.ne', hR.ne']
    rw [this]
    exact (div_le_iff₀ hR).mpr (by linarith)
  have hp0K : (α, β, q, ζ0) ∈ compactK := ⟨hα0, hα2, hβ, hq, hζ0, hαζ0⟩
  have hp0U : (α, β, q, ζ0) ∈ openU := compactK_subset_openU hp0K
  let L_lin : ℂ →L[ℝ] Param :=
    (0 : ℂ →L[ℝ] ℝ).prod ((0 : ℂ →L[ℝ] ℂ).prod ((0 : ℂ →L[ℝ] X).prod ((r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ)))
  let ψ : ℂ → Param := fun z' => (α, β, q, (z' - y') / (r : ℂ))
  have hψ_eq : ∀ z', ψ z' = (α, β, q, (-y') / (r : ℂ)) + L_lin z' := by
    intro z'
    simp only [ψ, L_lin, ContinuousLinearMap.prod_apply, Prod.mk_add_mk]
    have h0 : (0 : ℂ →L[ℝ] ℝ) z' = 0 := rfl
    have h1 : (0 : ℂ →L[ℝ] ℂ) z' = 0 := rfl
    have h2 : (0 : ℂ →L[ℝ] X) z' = 0 := rfl
    have h3 : ((r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) z' = (r⁻¹ : ℝ) • z' := rfl
    rw [h0, h1, h2, h3, add_zero, add_zero, add_zero]
    congr 3
    rw [Complex.real_smul, sub_div, neg_div, div_eq_inv_mul, div_eq_inv_mul]
    push_cast; ring
  have hL_norm : ‖L_lin‖ ≤ r⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr_pos.le) fun v => ?_
    have h0 : (0 : ℂ →L[ℝ] ℝ) v = 0 := rfl
    have h1 : (0 : ℂ →L[ℝ] ℂ) v = 0 := rfl
    have h2 : (0 : ℂ →L[ℝ] X) v = 0 := rfl
    have h3 : ((r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) v = (r⁻¹ : ℝ) • v := rfl
    change ‖((0 : ℂ →L[ℝ] ℝ) v, (0 : ℂ →L[ℝ] ℂ) v, (0 : ℂ →L[ℝ] X) v, ((r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) v)‖ ≤ _
    rw [h0, h1, h2, h3]
    simp only [Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    simp [max_eq_right (mul_nonneg (inv_nonneg.mpr hr_pos.le) (norm_nonneg v))]
  let c0 : ℝ := if s = 0 then -Real.log r else 0
  have hev : pairPot s R w =ᶠ[𝓝 z] fun z' => c0 + r ^ (-s) * Φ (ψ z') := by
    have hopen : ∀ᶠ z' in 𝓝 z, ψ z' ∈ openU ∧ ‖z' - y'‖ < R / 3 := by
      have hψ_cont : Continuous ψ := by
        have : ψ = fun z' => (α, β, q, (-y') / (r : ℂ)) + L_lin z' := funext hψ_eq
        rw [this]
        exact continuous_const.add L_lin.continuous
      exact (hψ_cont.continuousAt.eventually (openU_isOpen.mem_nhds hp0U)).and
        ((continuous_id.sub continuous_const).norm.continuousAt.eventually
          (gt_mem_nhds (by linarith : ‖z - y'‖ < R / 3)))
    filter_upwards [hopen] with z' ⟨hz'U, hz'R⟩
    set ζ' := (z' - y') / (r : ℂ)
    have hζ'_eq : y' + (r : ℂ) * ζ' = z' := by
      dsimp [ζ']; field_simp [hr_pos.ne']; ring
    have hdist_sq : (R * chord (lift R z') w) ^ 2 = r ^ 2 * rescaledSqDist α β q ζ' := by
      rw [mul_pow, chord_sq, Finset.mul_sum]
      unfold rescaledSqDist
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hbl := baseLift_eq_scaled hR hr_pos hy' (ζ := ζ') (by
        rw [Complex.real_smul, show (r : ℂ) * ζ' = z' - y' by dsimp [ζ']; field_simp [hr_pos.ne']]
        exact hz'R.le) k
      have hdiff : R * (lift R z' k - w k) = r * (baseLift α β ζ' k - q k) := by
        rw [← hζ'_eq]
        have hbl' : lift R (y' + (r : ℂ) * ζ') k = lift R y' k + (r / R) * baseLift (r / R) (y' / R) ζ' k := by
          linarith
        rw [hbl']
        dsimp [α, β, q]
        field_simp [hR.ne', hr_pos.ne']
        ring
      calc R ^ 2 * (lift R z' k - w k) ^ 2
          = (R * (lift R z' k - w k)) ^ 2 := by ring
        _ = (r * (baseLift α β ζ' k - q k)) ^ 2 := by rw [hdiff]
        _ = r ^ 2 * (baseLift α β ζ' k - q k) ^ 2 := by ring
    have hpos_d : 0 < R * chord (lift R z') w := by
      have hres_pos : 0 < rescaledSqDist α β q ζ' := hz'U.2.2
      have hsq_pos : 0 < (R * chord (lift R z') w) ^ 2 := by rw [hdist_sq]; positivity
      nlinarith [mul_nonneg hR.le (chord_nonneg (lift R z') w)]
    unfold pairPot
    rw [← kerSq_sq s hpos_d, hdist_sq]
    dsimp [Φ, ψ, c0]
    unfold kerSq
    by_cases hs1 : 0 < s
    · have hs0 : s ≠ 0 := hs1.ne'
      simp only [hs1, hs0, ite_true, ite_false, zero_add]
      rw [Real.mul_rpow (sq_nonneg r) hz'U.2.2.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]
      congr 2; push_cast; ring
    · by_cases hs2 : s = 0
      · subst hs2
        simp only [lt_irrefl, ite_false, ite_true, neg_zero, Real.rpow_zero, one_mul]
        rw [Real.log_mul (sq_pos_of_pos hr_pos).ne' hz'U.2.2.ne', Real.log_pow]
        push_cast; ring
      · simp only [hs1, hs2, ite_false, zero_add]
        rw [Real.mul_rpow (sq_nonneg r) hz'U.2.2.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]
        have : ((2 : ℕ) : ℝ) * (-s / 2) = -s := by push_cast; ring
        rw [this]; ring
  have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ (ψ z) := contDiffAt_rescaledPhi s hp0U
  have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z' => Φ (ψ z')) z := by
    have : (fun z' => Φ (ψ z')) = fun z' => Φ ((α, β, q, (-y') / (r : ℂ)) + L_lin z') := by
      ext z'; rw [hψ_eq]
    rw [this]
    have htr : ContDiffAt ℝ (⊤ : ℕ∞) (fun z' : ℂ => (α, β, q, (-y') / (r : ℂ)) + L_lin z') z :=
      contDiffAt_const.add L_lin.contDiff.contDiffAt
    have hbase : (α, β, q, (-y') / (r : ℂ)) + L_lin z = ψ z := (hψ_eq z).symm
    rw [← hbase] at hΦ_at
    exact hΦ_at.comp z htr
  have hmain_cd : ContDiffAt ℝ (⊤ : ℕ∞) (pairPot s R w) z :=
    (contDiffAt_const.add (contDiffAt_const.mul hcomp_cd)).congr_of_eventuallyEq hev
  refine ⟨hmain_cd, ?_⟩
  have hiter_eq : iteratedFDeriv ℝ j (pairPot s R w) z =
      r ^ (-s) • iteratedFDeriv ℝ j (fun z' => Φ (ψ z')) z := by
    have hev_it := (hev.iteratedFDeriv ℝ j).self_of_nhds
    rw [hev_it]
    have hadd : iteratedFDeriv ℝ j (fun z' => c0 + r ^ (-s) * Φ (ψ z')) z =
        iteratedFDeriv ℝ j (fun z' => r ^ (-s) * Φ (ψ z')) z := by
      have : (fun z' => c0 + r ^ (-s) * Φ (ψ z')) = (fun _ => c0) + (fun z' => r ^ (-s) * Φ (ψ z')) := rfl
      rw [this, iteratedFDeriv_add_apply (contDiffAt_const.of_le (by exact_mod_cast le_top))
        ((contDiffAt_const.mul hcomp_cd).of_le (by exact_mod_cast le_top)),
        iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]
      simp
    rw [hadd]
    change iteratedFDeriv ℝ j ((r ^ (-s)) • fun z' => Φ (ψ z')) z = _
    exact iteratedFDeriv_const_smul_apply (hcomp_cd.of_le (by exact_mod_cast le_top))
  rw [hiter_eq, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
  have hcomp_bound : ‖iteratedFDeriv ℝ j (fun z' => Φ (ψ z')) z‖ ≤
      ‖iteratedFDeriv ℝ j Φ (ψ z)‖ * r⁻¹ ^ j := by
    let gΦ : Param → ℝ := fun u => Φ ((α, β, q, (-y') / (r : ℂ)) + u)
    have heq_f : (fun z' => Φ (ψ z')) = gΦ ∘ L_lin := by
      ext z'; simp [gΦ, hψ_eq]
    have hgΦ_cd : ContDiffAt ℝ (j : ℕ) gΦ (L_lin z) := by
      have hbase : (α, β, q, (-y') / (r : ℂ)) + L_lin z = ψ z := (hψ_eq z).symm
      have hΦ_j : ContDiffAt ℝ (j : ℕ) Φ ((α, β, q, (-y') / (r : ℂ)) + L_lin z) := by
        rw [hbase]; exact hΦ_at.of_le (by exact_mod_cast le_top)
      exact hΦ_j.comp (L_lin z) (contDiffAt_const.add contDiffAt_id)
    rw [heq_f, iteratedFDeriv_comp_clm_right_at j L_lin hgΦ_cd]
    have htrans : iteratedFDeriv ℝ j gΦ (L_lin z) = iteratedFDeriv ℝ j Φ (ψ z) := by
      dsimp [gΦ]
      rw [iteratedFDeriv_comp_add_left, ← hψ_eq z]
    rw [htrans]
    calc ‖(iteratedFDeriv ℝ j Φ (ψ z)).compContinuousLinearMap (fun _ => L_lin)‖
        ≤ ‖iteratedFDeriv ℝ j Φ (ψ z)‖ * ∏ _i : Fin j, ‖L_lin‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ j Φ (ψ z)‖ * ‖L_lin‖ ^ j := by simp
      _ ≤ ‖iteratedFDeriv ℝ j Φ (ψ z)‖ * (r⁻¹) ^ j := by gcongr
  have hM_bd : ‖iteratedFDeriv ℝ j Φ (ψ z)‖ ≤ max M 1 := by
    have h1 := hM (ψ z) hp0K
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  calc r ^ (-s) * ‖iteratedFDeriv ℝ j (fun z' => Φ (ψ z')) z‖
      ≤ r ^ (-s) * (‖iteratedFDeriv ℝ j Φ (ψ z)‖ * r⁻¹ ^ j) := by gcongr
    _ ≤ r ^ (-s) * (max M 1 * r⁻¹ ^ j) := by gcongr
    _ = max M 1 * (r ^ (-s) * r ^ (-(j : ℝ))) := by
        have hjpow : r ^ (-(j : ℝ)) = r⁻¹ ^ j := by
          rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast, inv_pow]
        rw [hjpow]; ring
    _ = max M 1 * r ^ (-s - (j : ℝ)) := by
        rw [← Real.rpow_add hr_pos]; ring_nf

/-- Uniform `j`-th derivative bound for `pairGrad s R w` (`j ≥ 0`). -/
theorem norm_iteratedFDeriv_pairGrad_le (s : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ}, 0 < R → ∀ {y' : ℂ}, ‖y'‖ ≤ R / 4 →
        ∀ {w : X}, sphere w → 0 < R * chord (lift R y') w →
        ∀ {z : ℂ}, ‖z - y'‖ ≤ (R * chord (lift R y') w) / 4 →
        ‖z - y'‖ ≤ R / 4 →
        ContDiffAt ℝ (⊤ : ℕ∞) (pairGrad s R w) z ∧
        ‖iteratedFDeriv ℝ j (pairGrad s R w) z‖ ≤ C * (R * chord (lift R y') w) ^ (-s - (j : ℝ) - 1) := by
  obtain ⟨C, hC, hbd⟩ := norm_iteratedFDeriv_pairPot_le s (j + 1) (Nat.succ_pos j)
  refine ⟨2 * C, by positivity, fun {R} hR {y'} hy' {w} hw hr_pos {z} hz1 hz2 => ?_⟩
  obtain ⟨hcd, hd⟩ := hbd hR hy' hw hr_pos hz1 hz2
  refine ⟨contDiffAt_gradC (by simpa using hcd), ?_⟩
  have h1 := norm_iteratedFDeriv_gradC_le j (hcd.of_le (by exact_mod_cast le_top))
  calc ‖iteratedFDeriv ℝ j (pairGrad s R w) z‖
      ≤ 2 * ‖iteratedFDeriv ℝ (j + 1) (pairPot s R w) z‖ := h1
    _ ≤ 2 * (C * (R * chord (lift R y') w) ^ (-s - ((j + 1 : ℕ) : ℝ))) := by gcongr
    _ = 2 * C * (R * chord (lift R y') w) ^ (-s - (j : ℝ) - 1) := by
        push_cast; ring_nf

/-! ### Taylor polynomial and remainder at `0` for `ℂ → ℂ` -/

def taylorPoly (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℝ)⁻¹ : ℝ) • iteratedFDeriv ℝ k f 0 (fun _ => z)

lemma taylorPoly_add (m : ℕ) {f g : ℂ → ℂ}
    (hf : ContDiffAt ℝ (m : ℕ) f 0) (hg : ContDiffAt ℝ (m : ℕ) g 0) (z : ℂ) :
    taylorPoly m (fun w => f w + g w) z = taylorPoly m f z + taylorPoly m g z := by
  unfold taylorPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : (k : WithTop ℕ∞) ≤ (m : ℕ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [show (fun w => f w + g w) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.of_le hkm) (hg.of_le hkm)]
  simp [smul_add]

lemma taylorPoly_sub (m : ℕ) {f g : ℂ → ℂ}
    (hf : ContDiffAt ℝ (m : ℕ) f 0) (hg : ContDiffAt ℝ (m : ℕ) g 0) (z : ℂ) :
    taylorPoly m (fun w => f w - g w) z = taylorPoly m f z - taylorPoly m g z := by
  unfold taylorPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : (k : WithTop ℕ∞) ≤ (m : ℕ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [show (fun w => f w - g w) = f - g from rfl,
    iteratedFDeriv_sub_apply (hf.of_le hkm) (hg.of_le hkm)]
  simp [smul_sub]

lemma taylorPoly_sum {ι : Type*} (S : Finset ι) (m : ℕ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, ContDiffAt ℝ (m : ℕ) (f i) 0) (z : ℂ) :
    taylorPoly m (fun w => ∑ i ∈ S, f i w) z = ∑ i ∈ S, taylorPoly m (f i) z := by
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, taylorPoly]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hz : iteratedFDeriv ℝ k (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
      rcases k with _ | k
      · ext m; simp
      · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simp [hz]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ContDiffAt ℝ (m : ℕ) (fun w => ∑ i ∈ s, f i w) 0 :=
      ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun w => ∑ i ∈ insert a s, f i w) = fun w => f a w + ∑ i ∈ s, f i w := by
      ext w; exact Finset.sum_insert ha
    rw [heq, taylorPoly_add m h1 h2, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Taylor remainder bound at `0` for `f : ℂ → ℂ` along the segment `[0, z]`. -/
theorem norm_sub_taylorPoly_le (m : ℕ) {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1 : ℕ) f (t • z))
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (m + 1) f (t • z)‖ ≤ M) :
    ‖f z - taylorPoly m f z‖ ≤ M * ‖z‖ ^ (m + 1) / (m.factorial : ℝ) := by
  let L : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) z
  let g : ℝ → ℂ := f ∘ L
  have hL_apply : ∀ t : ℝ, L t = t • z := fun t => by simp [L]
  have hcd_g_at : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1 : ℕ) g t := by
    intro t ht
    have hft : ContDiffAt ℝ (m + 1 : ℕ) f (L t) := by rw [hL_apply]; exact hcd t ht
    exact hft.comp t L.contDiff.contDiffAt
  have hiter_g : ∀ k, k ≤ m + 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv k g t = iteratedFDeriv ℝ k f (t • z) (fun _ => z) := by
    intro k hk t ht
    have hcd_k : ContDiffAt ℝ (k : ℕ) f (L t) := by
      rw [hL_apply]; exact (hcd t ht).of_le (by exact_mod_cast hk)
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_comp_clm_right_at k L hcd_k, hL_apply]
    simp [L]
  have hiterW_eq : ∀ k, k ≤ m + 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k g (Set.Icc 0 1) t = iteratedDeriv k g t := by
    intro k hk t ht
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hcd_g_at t ht).of_le (by exact_mod_cast hk)) ht
  have htay_eq : taylorWithinEval g m (Set.Icc 0 1) 0 1 = taylorPoly m f z := by
    rw [taylor_within_apply]
    unfold taylorPoly
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [hiterW_eq k (hk_le.trans (Nat.le_succ m)) 0 ⟨le_rfl, zero_le_one⟩,
      hiter_g k (hk_le.trans (Nat.le_succ m)) 0 ⟨le_rfl, zero_le_one⟩]
    simp
  have hcd_g_on : ContDiffOn ℝ ((m : ℕ) + 1) g (Set.Icc 0 1) := by
    intro t ht
    have h1 := (hcd_g_at t ht).contDiffWithinAt (s := Set.Icc 0 1)
    exact_mod_cast h1
  have hbd_g : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDerivWithin (m + 1) g (Set.Icc 0 1) t‖ ≤ M * ‖z‖ ^ (m + 1) := by
    intro t ht
    rw [hiterW_eq (m + 1) le_rfl t ht, hiter_g (m + 1) le_rfl t ht]
    calc ‖iteratedFDeriv ℝ (m + 1) f (t • z) (fun _ => z)‖
        ≤ ‖iteratedFDeriv ℝ (m + 1) f (t • z)‖ * ∏ _i : Fin (m + 1), ‖z‖ :=
          (iteratedFDeriv ℝ (m + 1) f (t • z)).le_opNorm _
      _ = ‖iteratedFDeriv ℝ (m + 1) f (t • z)‖ * ‖z‖ ^ (m + 1) := by simp
      _ ≤ M * ‖z‖ ^ (m + 1) := by gcongr; exact hbd t ht
  have hrem := taylor_mean_remainder_bound hcd_g_on ⟨zero_le_one, le_rfl⟩ hbd_g
  rw [htay_eq] at hrem
  simpa [g, hL_apply] using hrem

end GeoAnnular
end
