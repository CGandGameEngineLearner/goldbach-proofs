import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Mollify
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridCohomology
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjCollar
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir2Ext

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntProj

open WeightedX GridCohom

/-! ### Step 6: Unit winding factors `u_p(z) = (z - p) / ‖z - p‖` and pointwise covariant gradient identity -/

private noncomputable def unitDir (p z : ℂ) : ℂ := ((‖z - p‖⁻¹ : ℝ) : ℂ) * (z - p)

private lemma unitDir_norm {p z : ℂ} (hne : z ≠ p) : ‖unitDir p z‖ = 1 := by
  have hp : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  dsimp [unitDir]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']

private lemma unitDir_contDiffAt {p z : ℂ} (hne : z ≠ p) : ContDiffAt ℝ smTop (unitDir p) z := by
  have hns_pos : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 ≠ 0 := by
    have : 0 < Complex.normSq (z - p) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
    rw [Complex.normSq_apply] at this; simp only [Complex.sub_re, Complex.sub_im] at this; linarith only [this]
  have hnorm_cd : ContDiffAt ℝ smTop (fun w : ℂ => ‖w - p‖) z := by
    have hsq : ContDiff ℝ smTop (fun w : ℂ => (w.re - p.re) ^ 2 + (w.im - p.im) ^ 2) :=
      ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
    have hrt := (Real.contDiffAt_sqrt hns_pos).comp z hsq.contDiffAt
    refine hrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    change ‖w - p‖ = Real.sqrt ((w.re - p.re) ^ 2 + (w.im - p.im) ^ 2)
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hnorm_cd.inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))).mul
    (contDiffAt_id.sub contDiffAt_const)

private lemma norm_sub_hasFDerivAt {p z : ℂ} (hne : z ≠ p) :
    HasFDerivAt (fun w : ℂ => ‖w - p‖)
      ((((z.re - p.re) / ‖z - p‖) • Complex.reCLM + ((z.im - p.im) / ‖z - p‖) • Complex.imCLM)) z := by
  have hp : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hns : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 = ‖z - p‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hns_ne : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 ≠ 0 := by rw [hns]; exact pow_ne_zero 2 hp.ne'
  have hre_fd : HasFDerivAt (fun w : ℂ => w.re - p.re) Complex.reCLM z :=
    (Complex.reCLM.hasFDerivAt (x := z)).sub_const p.re
  have him_fd : HasFDerivAt (fun w : ℂ => w.im - p.im) Complex.imCLM z :=
    (Complex.imCLM.hasFDerivAt (x := z)).sub_const p.im
  have hsq : HasFDerivAt (fun w : ℂ => (w.re - p.re) ^ 2 + (w.im - p.im) ^ 2)
      ((2 * (z.re - p.re)) • Complex.reCLM + (2 * (z.im - p.im)) • Complex.imCLM) z := by
    have h1 : HasFDerivAt (fun w : ℂ => (w.re - p.re) * (w.re - p.re))
        ((2 * (z.re - p.re)) • Complex.reCLM) z :=
      (hre_fd.mul hre_fd).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
    have h2 : HasFDerivAt (fun w : ℂ => (w.im - p.im) * (w.im - p.im))
        ((2 * (z.im - p.im)) • Complex.imCLM) z :=
      (him_fd.mul him_fd).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
    exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [sq])
  have hrt := (Real.hasDerivAt_sqrt hns_ne).comp_hasFDerivAt z hsq
  have hL : (1 / (2 * Real.sqrt ((z.re - p.re) ^ 2 + (z.im - p.im) ^ 2))) •
      ((2 * (z.re - p.re)) • Complex.reCLM + (2 * (z.im - p.im)) • Complex.imCLM) =
      ((z.re - p.re) / ‖z - p‖) • Complex.reCLM + ((z.im - p.im) / ‖z - p‖) • Complex.imCLM := by
    have hs : Real.sqrt ((z.re - p.re) ^ 2 + (z.im - p.im) ^ 2) = ‖z - p‖ := by rw [hns, Real.sqrt_sq hp.le]
    rw [hs]; ext v
    simp only [smul_apply, add_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply]
    field_simp [hp.ne']
  exact (hrt.congr_fderiv hL).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
    change ‖w - p‖ = Real.sqrt _; rw [Complex.norm_def, Complex.normSq_apply]; simp [sq])

private lemma unitDir_deriv_dir {p z : ℂ} (hne : z ≠ p) (e : ℂ) :
    fderiv ℝ (unitDir p) z e =
      Complex.I * (((z.re - p.re) * e.im - (z.im - p.im) * e.re) /
        ((z.re - p.re) ^ 2 + (z.im - p.im) ^ 2) : ℝ) * unitDir p z := by
  have hp : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hns : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 = ‖z - p‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hnorm_fd := norm_sub_hasFDerivAt hne
  have hinv_fd : HasFDerivAt (fun w : ℂ => (‖w - p‖⁻¹ : ℝ))
      ((-(‖z - p‖ ^ 2)⁻¹) • (((z.re - p.re) / ‖z - p‖) • Complex.reCLM + ((z.im - p.im) / ‖z - p‖) • Complex.imCLM)) z := by
    have h1 : HasFDerivAt (fun x : ℝ => x⁻¹) (ContinuousLinearMap.toSpanSingleton ℝ (-(‖z - p‖ ^ 2)⁻¹)) ‖z - p‖ :=
      (hasDerivAt_inv hp.ne').hasFDerivAt
    exact (h1.comp z hnorm_fd).congr_fderiv (by
      ext v
      change ((z.re - p.re) / ‖z - p‖ * v.re + (z.im - p.im) / ‖z - p‖ * v.im) * (-(‖z - p‖ ^ 2)⁻¹) =
        (-(‖z - p‖ ^ 2)⁻¹) * ((z.re - p.re) / ‖z - p‖ * v.re + (z.im - p.im) / ‖z - p‖ * v.im)
      ring)
  have hc_fd : HasFDerivAt (fun w : ℂ => ((‖w - p‖⁻¹ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((-(‖z - p‖ ^ 2)⁻¹) •
        (((z.re - p.re) / ‖z - p‖) • Complex.reCLM + ((z.im - p.im) / ‖z - p‖) • Complex.imCLM))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hinv_fd
  have hmul_fd := hc_fd.mul ((hasFDerivAt_id z).sub_const p)
  rw [show fderiv ℝ (unitDir p) z e =
    fderiv ℝ ((fun w => ((‖w - p‖⁻¹ : ℝ) : ℂ)) * fun x => id x - p) z e from rfl, hmul_fd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  dsimp [unitDir]; rw [hns]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero, mul_zero]
    field_simp [hp.ne']; rw [← hns]; ring
  · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero, mul_zero]
    field_simp [hp.ne']; rw [← hns]; ring

private lemma zpow_contDiffAt {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ smTop u z) (hne : u z ≠ 0) (n : ℤ) :
    ContDiffAt ℝ smTop (fun w => u w ^ n) z := by
  induction n using Int.induction_on with
  | zero => simpa using (contDiffAt_const (c := (1 : ℂ)))
  | succ k ih =>
    exact (ih.mul hu).congr_of_eventuallyEq (Filter.eventually_of_mem
      (hu.continuousAt.eventually (isOpen_ne.mem_nhds hne)) fun w hw => zpow_add_one₀ hw k)
  | pred k ih =>
    have heq_ev : (fun w => u w ^ (-(k : ℤ) - 1)) =ᶠ[nhds z] fun w => u w ^ (-(k : ℤ)) * (u w)⁻¹ :=
      Filter.eventually_of_mem (hu.continuousAt.eventually (isOpen_ne.mem_nhds hne)) fun w hw =>
        zpow_sub_one₀ hw (-(k : ℤ))
    exact (ih.mul (hu.inv hne)).congr_of_eventuallyEq heq_ev

private lemma zpow_fderiv_dir {u : ℂ → ℂ} {z : ℂ} {α : ℝ} (hu : ContDiffAt ℝ smTop u z) (hne : u z ≠ 0)
    (e : ℂ) (hd : fderiv ℝ u z e = Complex.I * (α : ℂ) * u z) (n : ℤ) :
    fderiv ℝ (fun w => u w ^ n) z e = Complex.I * ((n : ℝ) * α : ℂ) * u z ^ n := by
  induction n using Int.induction_on with
  | zero => simp [fderiv_const_apply]
  | succ k ih =>
    have hev : (fun w => u w ^ ((k : ℤ) + 1)) =ᶠ[nhds z] fun w => u w ^ (k : ℤ) * u w :=
      Filter.eventually_of_mem (hu.continuousAt.eventually (isOpen_ne.mem_nhds hne)) fun w hw => zpow_add_one₀ hw k
    have h1 := (zpow_contDiffAt hu hne (k : ℤ)).differentiableAt smTop_ne_zero
    have h2 := hu.differentiableAt smTop_ne_zero
    rw [hev.fderiv_eq]
    have hfd := congrArg (fun L : ℂ →L[ℝ] ℂ => L e) (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
    rw [show fderiv ℝ (fun w => u w ^ (k : ℤ) * u w) z e =
      u z ^ (k : ℤ) * fderiv ℝ u z e + u z * fderiv ℝ (fun w => u w ^ (k : ℤ)) z e from hfd, ih, hd]
    rw [zpow_add_one₀ hne (k : ℤ)]; push_cast; ring
  | pred k ih =>
    have hev : (fun w => u w ^ (-(k : ℤ) - 1)) =ᶠ[nhds z] fun w => u w ^ (-(k : ℤ)) * (u w)⁻¹ :=
      Filter.eventually_of_mem (hu.continuousAt.eventually (isOpen_ne.mem_nhds hne)) fun w hw =>
        zpow_sub_one₀ hw (-(k : ℤ))
    have h1 := (zpow_contDiffAt hu hne (-(k : ℤ))).differentiableAt smTop_ne_zero
    have h2 := (hu.inv hne).differentiableAt smTop_ne_zero
    have hinv_d : fderiv ℝ (fun w => (u w)⁻¹) z e = -(Complex.I * (α : ℂ) * (u z)⁻¹) := by
      have hfd := (((hasDerivAt_inv hne).hasFDerivAt.restrictScalars ℝ).comp z (hu.differentiableAt smTop_ne_zero).hasFDerivAt).fderiv
      change fderiv ℝ (fun w => (u w)⁻¹) z = _ at hfd
      rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, hd, smul_eq_mul]
      field_simp [hne]
    rw [hev.fderiv_eq]
    have hfd := congrArg (fun L : ℂ →L[ℝ] ℂ => L e) (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
    rw [show fderiv ℝ (fun w => u w ^ (-(k : ℤ)) * (u w)⁻¹) z e =
      u z ^ (-(k : ℤ)) * fderiv ℝ (fun w => (u w)⁻¹) z e + (u z)⁻¹ * fderiv ℝ (fun w => u w ^ (-(k : ℤ))) z e from hfd,
      ih, hinv_d]
    change u z ^ (-(k : ℤ)) * -(Complex.I * ↑α * (u z)⁻¹) + (u z)⁻¹ * (Complex.I * (↑(-(k : ℤ)) * ↑α) * u z ^ (-(k : ℤ))) =
      Complex.I * (↑(-(k : ℤ) - 1) * ↑α) * u z ^ (-(k : ℤ) - 1)
    rw [zpow_sub_one₀ hne (-(k : ℤ))]; push_cast; ring

/-- Smooth unit-modulus factor `Q(z) = exp(i φ(z)) * ∏ ((z - zs i)/‖z - zs i‖)^{d i}` on `O`,
    together with its exact covariant-gradient energy identity! -/
lemma dir2_unit_factor {Ω : Set ℂ} {D : WeightData Ω}
    {O : Set ℂ} (hOo : IsOpen O) (hOO : O ⊆ Ω \ Set.range D.zs)
    {Y_sm A₀₁ A₀₂ φ : ℂ → ℝ} {K : ℕ} {p_h : Fin K → ℂ} {c_h : Fin K → ℝ}
    {d : Fin D.N → ℤ}
    (hφ_cd : ContDiffOn ℝ smTop φ O)
    (hφ_grad : ∀ z ∈ O,
      dx φ z = (A₀₁ z + wFun D z * dy Y_sm z) - (∑ h : Fin K, c_h h * etaX (p_h h) z) -
        ∑ i : Fin D.N, (d i : ℝ) * etaX (D.zs i) z ∧
      dy φ z = (A₀₂ z - wFun D z * dx Y_sm z) - (∑ h : Fin K, c_h h * etaY (p_h h) z) -
        ∑ i : Fin D.N, (d i : ℝ) * etaY (D.zs i) z) :
    let A_new₁ : ℂ → ℝ := fun z => A₀₁ z - ∑ h : Fin K, c_h h * etaX (p_h h) z
    let A_new₂ : ℂ → ℝ := fun z => A₀₂ z - ∑ h : Fin K, c_h h * etaY (p_h h) z
    let f : ℂ → ℝ := fun z => ‖D.P z‖
    let P_raw : ℂ → ℂ := fun z =>
      (f z : ℂ) * (Complex.exp (Complex.I * (φ z : ℂ)) * ∏ i : Fin D.N, unitDir (D.zs i) z ^ (d i))
    ContDiffOn ℝ smTop P_raw O ∧
    (∀ z ∈ O, ‖P_raw z‖ = f z) ∧
    (∀ z ∈ O,
      D.k z * (‖covX (P_raw, A_new₁, A_new₂) z‖ ^ 2 + ‖covY (P_raw, A_new₁, A_new₂) z‖ ^ 2) =
        D.k z * (dx f z ^ 2 + dy f z ^ 2) + wFun D z * (dx Y_sm z ^ 2 + dy Y_sm z ^ 2)) := by
  intro A_new₁ A_new₂ f P_raw
  let Q : ℂ → ℂ := fun z => Complex.exp (Complex.I * (φ z : ℂ)) * ∏ i : Fin D.N, unitDir (D.zs i) z ^ (d i)
  have hzne : ∀ z ∈ O, ∀ i : Fin D.N, z ≠ D.zs i := fun z hz i h => (hOO hz).2 ⟨i, h.symm⟩
  have hPne : ∀ z ∈ O, D.P z ≠ 0 := fun z hz => by
    have ⟨hzΩ, hznz⟩ := hOO hz
    by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
    · exact norm_pos_iff.mp (lt_of_lt_of_le D.hc_f_pos (D.hP_far z (subset_closure hzΩ) hfar))
    · push Not at hfar; obtain ⟨i, hi⟩ := hfar
      exact norm_pos_iff.mp (lt_of_lt_of_le
        (mul_pos D.hc_lo_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hzne z hz i))))
        (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1)
  have hf_cd : ContDiffOn ℝ smTop f O := fun z hz => by
    have hns_pos : (D.P z).re ^ 2 + (D.P z).im ^ 2 ≠ 0 := by
      have : 0 < Complex.normSq (D.P z) := Complex.normSq_pos.mpr (hPne z hz)
      rw [Complex.normSq_apply] at this; linarith only [this]
    have hsq : ContDiff ℝ smTop (fun w => (D.P w).re ^ 2 + (D.P w).im ^ 2) :=
      ((contDiff_re D.hP_cd).pow 2).add ((contDiff_im D.hP_cd).pow 2)
    refine ((Real.contDiffAt_sqrt hns_pos).comp z hsq.contDiffAt |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by
        change ‖D.P w‖ = Real.sqrt _; rw [Complex.norm_def, Complex.normSq_apply]; simp [sq])).contDiffWithinAt
  have hprod_cd : ∀ (s : Finset (Fin D.N)) {z : ℂ}, z ∈ O →
      ContDiffAt ℝ smTop (fun w => ∏ i ∈ s, unitDir (D.zs i) w ^ (d i)) z := fun s z hz => by
    induction s using Finset.induction_on with
    | empty => simpa using contDiffAt_const (c := (1 : ℂ))
    | @insert a t hat ih =>
      have heq : (fun w => ∏ i ∈ insert a t, unitDir (D.zs i) w ^ (d i)) =
          fun w => unitDir (D.zs a) w ^ (d a) * ∏ i ∈ t, unitDir (D.zs i) w ^ (d i) :=
        funext fun w => Finset.prod_insert hat
      rw [heq]
      have ha_ne : unitDir (D.zs a) z ≠ 0 := norm_ne_zero_iff.mp (by rw [unitDir_norm (hzne z hz a)]; norm_num)
      exact (zpow_contDiffAt (unitDir_contDiffAt (hzne z hz a)) ha_ne (d a)).mul ih
  have hexp_cd : ∀ z ∈ O, ContDiffAt ℝ smTop (fun w => Complex.exp (Complex.I * (φ w : ℂ))) z := fun z hz =>
    Complex.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ_cd.contDiffAt (hOo.mem_nhds hz))))
  have hQ_cd : ContDiffOn ℝ smTop Q O := fun z hz =>
    ((hexp_cd z hz).mul (hprod_cd Finset.univ hz)).contDiffWithinAt
  have hQ_norm : ∀ z ∈ O, ‖Q z‖ = 1 := fun z hz => by
    dsimp [Q]; rw [norm_mul, show Complex.I * (φ z : ℂ) = (φ z : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_zpow, unitDir_norm (hzne z hz i), one_zpow]
  have hprod_fd : ∀ (s : Finset (Fin D.N)) {z : ℂ}, z ∈ O → ∀ (e : ℂ),
      fderiv ℝ (fun w => ∏ i ∈ s, unitDir (D.zs i) w ^ (d i)) z e =
        Complex.I * (∑ i ∈ s, (d i : ℝ) * (((z.re - (D.zs i).re) * e.im - (z.im - (D.zs i).im) * e.re) /
          ((z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2)) : ℝ) *
          (∏ i ∈ s, unitDir (D.zs i) z ^ (d i)) := fun s z hz e => by
    induction s using Finset.induction_on with
    | empty => simp [fderiv_const_apply]
    | @insert a t hat ih =>
      have heq : (fun w => ∏ i ∈ insert a t, unitDir (D.zs i) w ^ (d i)) =
          fun w => unitDir (D.zs a) w ^ (d a) * ∏ i ∈ t, unitDir (D.zs i) w ^ (d i) :=
        funext fun w => Finset.prod_insert hat
      have ha_ne : unitDir (D.zs a) z ≠ 0 := norm_ne_zero_iff.mp (by rw [unitDir_norm (hzne z hz a)]; norm_num)
      have ha_cd := zpow_contDiffAt (unitDir_contDiffAt (hzne z hz a)) ha_ne (d a)
      have ht_cd := hprod_cd t hz
      have hda := zpow_fderiv_dir (unitDir_contDiffAt (hzne z hz a)) ha_ne e
        (unitDir_deriv_dir (hzne z hz a) e) (d a)
      let ua : ℂ → ℂ := fun w => unitDir (D.zs a) w ^ (d a)
      let pt : ℂ → ℂ := fun w => ∏ i ∈ t, unitDir (D.zs i) w ^ (d i)
      have heq' : (fun w => ∏ i ∈ insert a t, unitDir (D.zs i) w ^ (d i)) = fun w => ua w * pt w :=
        funext fun w => Finset.prod_insert hat
      have hfd := congrArg (fun L : ℂ →L[ℝ] ℂ => L e)
        ((ha_cd.differentiableAt smTop_ne_zero).hasFDerivAt.mul (ht_cd.differentiableAt smTop_ne_zero).hasFDerivAt).fderiv
      rw [heq', show fderiv ℝ (fun w => ua w * pt w) z e =
        ua z * fderiv ℝ pt z e + pt z * fderiv ℝ ua z e from hfd, hda, ih,
        Finset.sum_insert hat, Finset.prod_insert hat]
      dsimp only [ua, pt]; push_cast; ring
  have hQ_fd : ∀ z ∈ O, ∀ (e : ℂ),
      fderiv ℝ Q z e = Complex.I * ((fderiv ℝ φ z e +
        ∑ i : Fin D.N, (d i : ℝ) * (((z.re - (D.zs i).re) * e.im - (z.im - (D.zs i).im) * e.re) /
          ((z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2)) : ℝ) : ℂ) * Q z := fun z hz e => by
    have hφ_d := (hφ_cd.contDiffAt (hOo.mem_nhds hz)).differentiableAt smTop_ne_zero
    have he_fd : HasFDerivAt (fun w => Complex.exp (Complex.I * (φ w : ℂ)))
        (Complex.exp (Complex.I * (φ z : ℂ)) • (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ φ z)))) z := by
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp z hφ_d.hasFDerivAt).const_mul Complex.I
      have h2 := (Complex.hasDerivAt_exp (Complex.I * (φ z : ℂ))).hasFDerivAt.restrictScalars ℝ
      refine (h2.comp z h1).congr_fderiv ?_
      ext v
      change (Complex.I * (fderiv ℝ φ z v : ℂ)) * Complex.exp (Complex.I * (φ z : ℂ)) =
        Complex.exp (Complex.I * (φ z : ℂ)) * (Complex.I * (fderiv ℝ φ z v : ℂ))
      ring
    have hp_d := (hprod_cd Finset.univ hz).differentiableAt smTop_ne_zero
    change fderiv ℝ ((fun w => Complex.exp (Complex.I * (φ w : ℂ))) * fun w => ∏ i : Fin D.N, unitDir (D.zs i) w ^ (d i)) z e = _
    rw [fderiv_mul he_fd.differentiableAt hp_d, add_apply, smul_apply, smul_apply, he_fd.fderiv,
        hprod_fd Finset.univ hz e]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    dsimp [Q]; push_cast; ring
  refine ⟨(Complex.ofRealCLM.contDiff.contDiffOn.comp hf_cd (Set.mapsTo_univ _ _)).mul hQ_cd,
    fun z hz => by dsimp [P_raw]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hQ_norm z hz, mul_one],
    fun z hz => ?_⟩
  have hfz_d := (hf_cd.contDiffAt (hOo.mem_nhds hz)).differentiableAt smTop_ne_zero
  have hφ_d := (hφ_cd.contDiffAt (hOo.mem_nhds hz)).differentiableAt smTop_ne_zero
  have hQz_d := (hQ_cd.contDiffAt (hOo.mem_nhds hz)).differentiableAt smTop_ne_zero
  have hP_d : DifferentiableAt ℝ P_raw z :=
    (Complex.ofRealCLM.differentiableAt.comp z hfz_d).mul hQz_d
  have hgr := hφ_grad z hz
  have hcx : covX (P_raw, A_new₁, A_new₂) z =
      ((dx f z : ℂ) + Complex.I * ((f z * wFun D z * dy Y_sm z : ℝ) : ℂ)) * Q z := by
    dsimp [covX]; rw [deriv_x_eq_fderiv hP_d]
    change fderiv ℝ ((Complex.ofRealCLM ∘ f) * Q) z 1 - Complex.I * (A_new₁ z : ℂ) * ((f z : ℂ) * Q z) = _
    rw [fderiv_mul (Complex.ofRealCLM.differentiableAt.comp z hfz_d) hQz_d, add_apply, smul_apply, smul_apply,
      (Complex.ofRealCLM.hasFDerivAt.comp z hfz_d.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ← dx_eq_fderiv hfz_d,
      hQ_fd z hz 1, ← dx_eq_fderiv hφ_d]
    have hsum_e : (∑ i : Fin D.N, (d i : ℝ) * (((z.re - (D.zs i).re) * (1 : ℂ).im -
        (z.im - (D.zs i).im) * (1 : ℂ).re) / ((z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2))) =
        ∑ i : Fin D.N, (d i : ℝ) * etaX (D.zs i) z :=
      Finset.sum_congr rfl fun i _ => by
        simp only [etaX, Complex.one_im, Complex.one_re, mul_zero, mul_one, zero_sub, neg_div]
        congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, sq]
    rw [hsum_e, hgr.1]; dsimp [A_new₁, P_raw]; push_cast; ring
  have hcy : covY (P_raw, A_new₁, A_new₂) z =
      ((dy f z : ℂ) - Complex.I * ((f z * wFun D z * dx Y_sm z : ℝ) : ℂ)) * Q z := by
    dsimp [covY]; rw [deriv_y_eq_fderiv hP_d]
    change fderiv ℝ ((Complex.ofRealCLM ∘ f) * Q) z Complex.I - Complex.I * (A_new₂ z : ℂ) * ((f z : ℂ) * Q z) = _
    rw [fderiv_mul (Complex.ofRealCLM.differentiableAt.comp z hfz_d) hQz_d, add_apply, smul_apply, smul_apply,
      (Complex.ofRealCLM.hasFDerivAt.comp z hfz_d.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ← dy_eq_fderiv hfz_d,
      hQ_fd z hz Complex.I, ← dy_eq_fderiv hφ_d]
    have hsum_e : (∑ i : Fin D.N, (d i : ℝ) * (((z.re - (D.zs i).re) * Complex.I.im -
        (z.im - (D.zs i).im) * Complex.I.re) / ((z.re - (D.zs i).re) ^ 2 + (z.im - (D.zs i).im) ^ 2))) =
        ∑ i : Fin D.N, (d i : ℝ) * etaY (D.zs i) z :=
      Finset.sum_congr rfl fun i _ => by
        simp only [etaY, Complex.I_im, Complex.I_re, mul_one, mul_zero, sub_zero]
        congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, sq]
    rw [hsum_e, hgr.2]; dsimp [A_new₂, P_raw]; push_cast; ring
  have hnx : ‖covX (P_raw, A_new₁, A_new₂) z‖ ^ 2 = dx f z ^ 2 + (f z * wFun D z * dy Y_sm z) ^ 2 := by
    rw [hcx, norm_mul, hQ_norm z hz, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hny : ‖covY (P_raw, A_new₁, A_new₂) z‖ ^ 2 = dy f z ^ 2 + (f z * wFun D z * dx Y_sm z) ^ 2 := by
    rw [hcy, norm_mul, hQ_norm z hz, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [hnx, hny]
  have hkn : D.k z ≠ 0 := (D.hk_pos z (subset_closure (hOO hz).1)).ne'
  have hfn : ‖D.P z‖ ≠ 0 := norm_ne_zero_iff.mpr (hPne z hz)
  dsimp [wFun, f]; field_simp [hkn, hfn]; ring

end IntProj
end GeoFreeBdy
