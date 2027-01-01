import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.PicardDiffeo
import Conjectures.EdgePublic.GeoMovingDiscOscillation.MP2DivCurl

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-!
# Pullback of Ginzburg-Landau Fields and `(MT6)` Stress Identity

Defines `pullbackField U F`, `matterDens`, `magStress`, and `stressT11`/`stressT12`/`stressT22`,
proves exact pointwise pullback formulas for `covX`, `covY`, `‖covX‖² + ‖covY‖²`, and `B`,
and establishes the stress-energy identity `(MT6)`:
`∫_Ω (T : DW + (M - e) div W) = 0` for any smooth `W` vanishing on `frontier Ω`,
by differentiating `t ↦ hEnergy Ω K h (pullbackField U (fun x => x + t W(x)))` at `t = 0`.
-/

/-- Pullback of a Ginzburg-Landau field `(P, A1, A2)` by a smooth map `F : ℂ → ℂ`. -/
noncomputable def pullbackField (U : Field) (F : ℂ → ℂ) : Field :=
  (fun x => U.1 (F x),
   fun x => U.2.1 (F x) * D11 F x + U.2.2 (F x) * D21 F x,
   fun x => U.2.1 (F x) * D12 F x + U.2.2 (F x) * D22 F x)

/-- Matter energy density `e = (‖D_x P‖² + ‖D_y P‖² + K² (1 - ‖P‖²)² / 4) / 2`. -/
noncomputable def matterDens (K : ℝ) (U : Field) (x : ℂ) : ℝ :=
  (‖covX U x‖ ^ 2 + ‖covY U x‖ ^ 2 + K ^ 2 * (1 - ‖U.1 x‖ ^ 2) ^ 2 / 4) / 2

/-- Magnetic stress potential `M = (B - h) B - (B - h)² / 2 = (B² - h²) / 2`. -/
noncomputable def magStress (h : ℝ) (U : Field) (x : ℂ) : ℝ :=
  (B U x - h) * B U x - (B U x - h) ^ 2 / 2

/-- Stress tensor components `T11 = ‖D_x P‖²`, `T22 = ‖D_y P‖²`, `T12 = Re(D_x P * conj(D_y P))`. -/
noncomputable def stressT11 (U : Field) (x : ℂ) : ℝ := ‖covX U x‖ ^ 2
noncomputable def stressT22 (U : Field) (x : ℂ) : ℝ := ‖covY U x‖ ^ 2
noncomputable def stressT12 (U : Field) (x : ℂ) : ℝ := (covX U x * starRingEnd ℂ (covY U x)).re

lemma matterDens_nonneg (K : ℝ) (U : Field) (x : ℂ) : 0 ≤ matterDens K U x := by
  dsimp [matterDens]; positivity

lemma hDens_eq_matter_add_mag (K h : ℝ) (U : Field) (x : ℂ) :
    hDens K h U x = matterDens K U x + (B U x - h) ^ 2 / 2 := by
  rw [hDens_eq]; dsimp [matterDens]; ring

lemma magStress_eq_half_sq_sub (h : ℝ) (U : Field) (x : ℂ) :
    magStress h U x = (B U x ^ 2 - h ^ 2) / 2 := by
  dsimp [magStress]; ring

lemma magStress_sub (h : ℝ) (U : Field) (x y : ℂ) :
    magStress h U x - magStress h U y = (B U x - B U y) * (B U x + B U y) / 2 := by
  rw [magStress_eq_half_sq_sub, magStress_eq_half_sq_sub]; ring

lemma stressT12_abs_le (U : Field) (x : ℂ) :
    |stressT12 U x| ≤ (stressT11 U x + stressT22 U x) / 2 := by
  dsimp [stressT12, stressT11, stressT22]
  have h1 : |(covX U x * starRingEnd ℂ (covY U x)).re| ≤ ‖covX U x‖ * ‖covY U x‖ := by
    calc |(covX U x * starRingEnd ℂ (covY U x)).re|
        ≤ ‖covX U x * starRingEnd ℂ (covY U x)‖ := Complex.abs_re_le_norm _
      _ = ‖covX U x‖ * ‖covY U x‖ := by rw [norm_mul, Complex.norm_conj]
  nlinarith only [h1, sq_nonneg (‖covX U x‖ - ‖covY U x‖)]

lemma stressT_le_two_matter (K : ℝ) (U : Field) (x : ℂ) :
    stressT11 U x + stressT22 U x ≤ 2 * matterDens K U x := by
  dsimp [stressT11, stressT22, matterDens]
  have hnn : 0 ≤ K ^ 2 * (1 - ‖U.1 x‖ ^ 2) ^ 2 / 4 := by positivity
  linarith only [hnn]

lemma okS_pullbackField {U : Field} {F : ℂ → ℂ} (hU : okS U) (hF : ContDiff ℝ smTop F) :
    okS (pullbackField U F) := by
  have hFre : ContDiff ℝ smTop (fun x => (F x).re) := Complex.reCLM.contDiff.comp hF
  have hFim : ContDiff ℝ smTop (fun x => (F x).im) := Complex.imCLM.contDiff.comp hF
  refine ⟨hU.1.comp hF, ?_, ?_⟩
  · exact ((hU.2.1.comp hF).mul (contDiff_dx hFre)).add ((hU.2.2.comp hF).mul (contDiff_dx hFim))
  · exact ((hU.2.1.comp hF).mul (contDiff_dy hFre)).add ((hU.2.2.comp hF).mul (contDiff_dy hFim))

lemma contDiff_matterDens {K : ℝ} {U : Field} (hU : okS U) :
    ContDiff ℝ smTop (matterDens K U) := by
  have hcx : ContDiff ℝ smTop (fun x => ‖covX U x‖ ^ 2) := by
    have heq : (fun x => ‖covX U x‖ ^ 2) = fun x => (covX U x).re ^ 2 + (covX U x).im ^ 2 := funext fun x => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp (contDiff_covX hU)).pow 2).add
      ((Complex.imCLM.contDiff.comp (contDiff_covX hU)).pow 2)
  have hcy : ContDiff ℝ smTop (fun x => ‖covY U x‖ ^ 2) := by
    have heq : (fun x => ‖covY U x‖ ^ 2) = fun x => (covY U x).re ^ 2 + (covY U x).im ^ 2 := funext fun x => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp (contDiff_covY hU)).pow 2).add
      ((Complex.imCLM.contDiff.comp (contDiff_covY hU)).pow 2)
  have hnsq : ContDiff ℝ smTop (fun x => ‖U.1 x‖ ^ 2) := by
    have heq : (fun x => ‖U.1 x‖ ^ 2) = fun x => (U.1 x).re ^ 2 + (U.1 x).im ^ 2 := funext fun x => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp hU.1).pow 2).add ((Complex.imCLM.contDiff.comp hU.1).pow 2)
  exact ((hcx.add hcy).add ((contDiff_const.mul ((contDiff_const.sub hnsq).pow 2)).div_const 4)).div_const 2

lemma contDiff_hDens {K h : ℝ} {U : Field} (hU : okS U) :
    ContDiff ℝ smTop (hDens K h U) := by
  have heq : hDens K h U = fun x => matterDens K U x + (B U x - h) ^ 2 / 2 :=
    funext fun x => hDens_eq_matter_add_mag K h U x
  rw [heq]
  exact (contDiff_matterDens hU).add (((contDiff_B hU).sub contDiff_const).pow 2 |>.div_const 2)

lemma contDiff_stressT {U : Field} (hU : okS U) :
    ContDiff ℝ smTop (stressT11 U) ∧ ContDiff ℝ smTop (stressT22 U) ∧ ContDiff ℝ smTop (stressT12 U) := by
  have hcx := contDiff_covX hU
  have hcy := contDiff_covY hU
  have h11 : ContDiff ℝ smTop (stressT11 U) := by
    have heq : stressT11 U = fun x => (covX U x).re ^ 2 + (covX U x).im ^ 2 := funext fun x => by
      dsimp [stressT11]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp hcx).pow 2).add ((Complex.imCLM.contDiff.comp hcx).pow 2)
  have h22 : ContDiff ℝ smTop (stressT22 U) := by
    have heq : stressT22 U = fun x => (covY U x).re ^ 2 + (covY U x).im ^ 2 := funext fun x => by
      dsimp [stressT22]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp hcy).pow 2).add ((Complex.imCLM.contDiff.comp hcy).pow 2)
  have h12 : ContDiff ℝ smTop (stressT12 U) := by
    have heq : stressT12 U = fun x => (covX U x).re * (covY U x).re + (covX U x).im * (covY U x).im := funext fun x => by
      dsimp [stressT12]; simp [Complex.mul_re]
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp hcx).mul (Complex.reCLM.contDiff.comp hcy)).add
      ((Complex.imCLM.contDiff.comp hcx).mul (Complex.imCLM.contDiff.comp hcy))
  exact ⟨h11, h22, h12⟩

private lemma deriv_complex_re_im_x {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) (x : ℂ) :
    (deriv (fun s : ℝ => P (x + (s : ℂ))) 0).re = dx (fun u => (P u).re) x ∧
    (deriv (fun s : ℝ => P (x + (s : ℂ))) 0).im = dx (fun u => (P u).im) x := by
  have hlin : HasDerivAt (fun s : ℝ => x + (s : ℂ)) (1 : ℂ) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add x
  have hfd : HasFDerivAt P (fderiv ℝ P x) (x + ((0 : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_zero, add_zero]; exact (hP.differentiable smTop_ne_zero x).hasFDerivAt
  have hP0 := hfd.comp_hasDerivAt (0 : ℝ) hlin
  have hP0d : deriv (fun s : ℝ => P (x + (s : ℂ))) 0 = fderiv ℝ P x 1 := hP0.deriv
  have hre : dx (fun u => (P u).re) x = (fderiv ℝ P x 1).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hP0).deriv
  have him : dx (fun u => (P u).im) x = (fderiv ℝ P x 1).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hP0).deriv
  rw [hP0d, hre, him]; exact ⟨rfl, rfl⟩

private lemma deriv_complex_re_im_y {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) (x : ℂ) :
    (deriv (fun s : ℝ => P (x + Complex.I * (s : ℂ))) 0).re = dy (fun u => (P u).re) x ∧
    (deriv (fun s : ℝ => P (x + Complex.I * (s : ℂ))) 0).im = dy (fun u => (P u).im) x := by
  have hlin : HasDerivAt (fun s : ℝ => x + Complex.I * (s : ℂ)) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add x
  have hfd : HasFDerivAt P (fderiv ℝ P x) (x + Complex.I * ((0 : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_zero, mul_zero, add_zero]; exact (hP.differentiable smTop_ne_zero x).hasFDerivAt
  have hP0 := hfd.comp_hasDerivAt (0 : ℝ) hlin
  have hP0d : deriv (fun s : ℝ => P (x + Complex.I * (s : ℂ))) 0 = fderiv ℝ P x Complex.I := hP0.deriv
  have hre : dy (fun u => (P u).re) x = (fderiv ℝ P x Complex.I).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hP0).deriv
  have him : dy (fun u => (P u).im) x = (fderiv ℝ P x Complex.I).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hP0).deriv
  rw [hP0d, hre, him]; exact ⟨rfl, rfl⟩

private lemma deriv_complex_x_comp {P : ℂ → ℂ} {F : ℂ → ℂ}
    (hP : ContDiff ℝ smTop P) (hF : ContDiff ℝ smTop F) (x : ℂ) :
    deriv (fun s : ℝ => P (F (x + (s : ℂ)))) 0 =
      (D11 F x : ℂ) * deriv (fun s : ℝ => P (F x + (s : ℂ))) 0 +
      (D21 F x : ℂ) * deriv (fun s : ℝ => P (F x + Complex.I * (s : ℂ))) 0 := by
  have hPF := deriv_complex_re_im_x (P := fun u => P (F u)) (hP.comp hF) x
  have hPx := deriv_complex_re_im_x hP (F x)
  have hPy := deriv_complex_re_im_y hP (F x)
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hPF.1, hPx.1, hPy.1]
    have hc := dx_comp_complex (g := fun u => (P u).re) (Complex.reCLM.contDiff.comp hP) hF x
    dsimp [D11, D21]; linarith only [hc]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hPF.2, hPx.2, hPy.2]
    have hc := dx_comp_complex (g := fun u => (P u).im) (Complex.imCLM.contDiff.comp hP) hF x
    dsimp [D11, D21]; linarith only [hc]

private lemma deriv_complex_y_comp {P : ℂ → ℂ} {F : ℂ → ℂ}
    (hP : ContDiff ℝ smTop P) (hF : ContDiff ℝ smTop F) (x : ℂ) :
    deriv (fun s : ℝ => P (F (x + Complex.I * (s : ℂ)))) 0 =
      (D12 F x : ℂ) * deriv (fun s : ℝ => P (F x + (s : ℂ))) 0 +
      (D22 F x : ℂ) * deriv (fun s : ℝ => P (F x + Complex.I * (s : ℂ))) 0 := by
  have hPF := deriv_complex_re_im_y (P := fun u => P (F u)) (hP.comp hF) x
  have hPx := deriv_complex_re_im_x hP (F x)
  have hPy := deriv_complex_re_im_y hP (F x)
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hPF.1, hPx.1, hPy.1]
    have hc := dy_comp_complex (g := fun u => (P u).re) (Complex.reCLM.contDiff.comp hP) hF x
    dsimp [D12, D22]; linarith only [hc]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hPF.2, hPx.2, hPy.2]
    have hc := dy_comp_complex (g := fun u => (P u).im) (Complex.imCLM.contDiff.comp hP) hF x
    dsimp [D12, D22]; linarith only [hc]

lemma covX_pullback {U : Field} {F : ℂ → ℂ} (hU : okS U) (hF : ContDiff ℝ smTop F) (x : ℂ) :
    covX (pullbackField U F) x = (D11 F x : ℂ) * covX U (F x) + (D21 F x : ℂ) * covY U (F x) := by
  dsimp [covX, covY, pullbackField]
  rw [deriv_complex_x_comp hU.1 hF x]
  push_cast; ring

lemma covY_pullback {U : Field} {F : ℂ → ℂ} (hU : okS U) (hF : ContDiff ℝ smTop F) (x : ℂ) :
    covY (pullbackField U F) x = (D12 F x : ℂ) * covX U (F x) + (D22 F x : ℂ) * covY U (F x) := by
  dsimp [covX, covY, pullbackField]
  rw [deriv_complex_y_comp hU.1 hF x]
  push_cast; ring

lemma cov_norm_sq_pullback {U : Field} {F : ℂ → ℂ} (hU : okS U) (hF : ContDiff ℝ smTop F) (x : ℂ) :
    ‖covX (pullbackField U F) x‖ ^ 2 + ‖covY (pullbackField U F) x‖ ^ 2 =
      (D11 F x ^ 2 + D12 F x ^ 2) * stressT11 U (F x) +
      2 * (D11 F x * D21 F x + D12 F x * D22 F x) * stressT12 U (F x) +
      (D21 F x ^ 2 + D22 F x ^ 2) * stressT22 U (F x) := by
  rw [covX_pullback hU hF x, covY_pullback hU hF x]
  dsimp [stressT11, stressT22, stressT12]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

lemma matterDens_pullback {K : ℝ} {U : Field} {F : ℂ → ℂ} (hU : okS U) (hF : ContDiff ℝ smTop F) (x : ℂ) :
    matterDens K (pullbackField U F) x =
      matterDens K U (F x) +
      ((D11 F x ^ 2 + D12 F x ^ 2 - 1) * stressT11 U (F x) +
       2 * (D11 F x * D21 F x + D12 F x * D22 F x) * stressT12 U (F x) +
       (D21 F x ^ 2 + D22 F x ^ 2 - 1) * stressT22 U (F x)) / 2 := by
  dsimp [matterDens]
  rw [cov_norm_sq_pullback hU hF x]
  dsimp [pullbackField, stressT11, stressT22]
  ring

lemma B_pullback {U : Field} {F : ℂ → ℂ} (hU : okS U) (hF : ContDiff ℝ smTop F) (x : ℂ) :
    B (pullbackField U F) x = B U (F x) * jacDet F x := by
  have hFre : ContDiff ℝ smTop (fun u => (F u).re) := Complex.reCLM.contDiff.comp hF
  have hFim : ContDiff ℝ smTop (fun u => (F u).im) := Complex.imCLM.contDiff.comp hF
  have hA1F : ContDiff ℝ smTop (fun u => U.2.1 (F u)) := hU.2.1.comp hF
  have hA2F : ContDiff ℝ smTop (fun u => U.2.2 (F u)) := hU.2.2.comp hF
  dsimp [B, pullbackField, D11, D12, D21, D22, jacDet]
  rw [congrFun (dx_add_eq (hA1F.mul (contDiff_dy hFre)) (hA2F.mul (contDiff_dy hFim))) x,
      congrFun (dy_add_eq (hA1F.mul (contDiff_dx hFre)) (hA2F.mul (contDiff_dx hFim))) x,
      EL.dx_mul hA1F (contDiff_dy hFre) x, EL.dx_mul hA2F (contDiff_dy hFim) x,
      EL.dy_mul hA1F (contDiff_dx hFre) x, EL.dy_mul hA2F (contDiff_dx hFim) x,
      dx_comp_complex hU.2.1 hF x, dx_comp_complex hU.2.2 hF x,
      dy_comp_complex hU.2.1 hF x, dy_comp_complex hU.2.2 hF x,
      dx_dy_comm hFre x, dx_dy_comm hFim x]
  ring

private lemma hasDerivAt_shift_real {f W1 W2 : ℂ → ℝ} (hf : ContDiff ℝ smTop f) (x : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + (s : ℂ) * ((W1 x : ℂ) + Complex.I * (W2 x : ℂ))))
      (dx f (x + (t : ℂ) * ((W1 x : ℂ) + Complex.I * (W2 x : ℂ))) * W1 x +
       dy f (x + (t : ℂ) * ((W1 x : ℂ) + Complex.I * (W2 x : ℂ))) * W2 x) t := by
  let v : ℂ := (W1 x : ℂ) + Complex.I * (W2 x : ℂ)
  have hlin : HasDerivAt (fun s : ℝ => x + (s : ℂ) * v) v t := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add x
    simpa [one_mul] using h1
  have hfd := (hf.differentiable smTop_ne_zero (x + (t : ℂ) * v)).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt t hlin
  refine hcomp.congr_deriv ?_
  rw [clm_complex_real_eq (fderiv ℝ f (x + (t : ℂ) * v))]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    v, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    ← dx_eq_fderiv (hf.differentiable smTop_ne_zero (x + (t : ℂ) * v)),
    ← dy_eq_fderiv (hf.differentiable smTop_ne_zero (x + (t : ℂ) * v))]
  ring

/-- Stress-energy identity `(MT6)`: for any smooth minimizer `U` and smooth vector field `(W1, W2)`
    vanishing on `frontier Ω`, `∫_Ω (T : DW + (M - e) div W) = 0`. -/
theorem mt6_stress_identity {Ω : Set ℂ} (hΩ : SmoothDom Ω) {K h : ℝ} {U : Field}
    (hm : hMin Ω K h U) {W1 W2 : ℂ → ℝ} (hW1 : ContDiff ℝ smTop W1) (hW2 : ContDiff ℝ smTop W2)
    (hfr1 : ∀ x ∈ frontier Ω, W1 x = 0) (hfr2 : ∀ x ∈ frontier Ω, W2 x = 0) :
    ∫ x in Ω,
      (stressT11 U x * dx W1 x +
       stressT12 U x * (dy W1 x + dx W2 x) +
       stressT22 U x * dy W2 x +
       (magStress h U x - matterDens K U x) * (dx W1 x + dy W2 x)) = 0 := by
  let Ft : ℝ → ℂ → ℂ := fun t x => x + (t : ℂ) * ((W1 x : ℂ) + Complex.I * (W2 x : ℂ))
  have hFt_cd : ∀ t : ℝ, ContDiff ℝ smTop (Ft t) := fun t =>
    contDiff_id.add (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp hW1).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hW2))))
  have hD_Ft : ∀ t x,
      D11 (Ft t) x = 1 + t * dx W1 x ∧
      D12 (Ft t) x = t * dy W1 x ∧
      D21 (Ft t) x = t * dx W2 x ∧
      D22 (Ft t) x = 1 + t * dy W2 x := fun t x => by
    have hre : (fun u => (Ft t u).re) = fun u => u.re + t * W1 u := funext fun u => by
      dsimp [Ft]; simp [Complex.mul_re]
    have him : (fun u => (Ft t u).im) = fun u => u.im + t * W2 u := funext fun u => by
      dsimp [Ft]; simp [Complex.mul_im]
    have hre_id : ContDiff ℝ smTop (fun u : ℂ => u.re) := Complex.reCLM.contDiff
    have him_id : ContDiff ℝ smTop (fun u : ℂ => u.im) := Complex.imCLM.contDiff
    dsimp [D11, D12, D21, D22]
    rw [hre, him,
        congrFun (dx_add_eq hre_id (contDiff_const.mul hW1)) x,
        congrFun (dx_const_mul_eq t hW1) x,
        congrFun (dy_add_eq hre_id (contDiff_const.mul hW1)) x,
        congrFun (dy_const_mul_eq t hW1) x,
        congrFun (dx_add_eq him_id (contDiff_const.mul hW2)) x,
        congrFun (dx_const_mul_eq t hW2) x,
        congrFun (dy_add_eq him_id (contDiff_const.mul hW2)) x,
        congrFun (dy_const_mul_eq t hW2) x]
    change D11 id x + t * dx W1 x = _ ∧ D12 id x + t * dy W1 x = _ ∧
      D21 id x + t * dx W2 x = _ ∧ D22 id x + t * dy W2 x = _
    rw [(D_id x).1, (D_id x).2.1, (D_id x).2.2.1, (D_id x).2.2.2]
    exact ⟨rfl, by ring, by ring, rfl⟩
  let a11 : ℝ → ℂ → ℝ := fun t x => (1 + t * dx W1 x) ^ 2 + (t * dy W1 x) ^ 2 - 1
  let a12 : ℝ → ℂ → ℝ := fun t x =>
    2 * ((1 + t * dx W1 x) * (t * dx W2 x) + (t * dy W1 x) * (1 + t * dy W2 x))
  let a22 : ℝ → ℂ → ℝ := fun t x => (t * dx W2 x) ^ 2 + (1 + t * dy W2 x) ^ 2 - 1
  let jDet : ℝ → ℂ → ℝ := fun t x =>
    (1 + t * dx W1 x) * (1 + t * dy W2 x) - (t * dy W1 x) * (t * dx W2 x)
  let a11' : ℝ → ℂ → ℝ := fun t x =>
    2 * (1 + t * dx W1 x) * dx W1 x + 2 * (t * dy W1 x) * dy W1 x
  let a12' : ℝ → ℂ → ℝ := fun t x =>
    2 * (dx W1 x * (t * dx W2 x) + (1 + t * dx W1 x) * dx W2 x +
      dy W1 x * (1 + t * dy W2 x) + (t * dy W1 x) * dy W2 x)
  let a22' : ℝ → ℂ → ℝ := fun t x =>
    2 * (t * dx W2 x) * dx W2 x + 2 * (1 + t * dy W2 x) * dy W2 x
  let jDet' : ℝ → ℂ → ℝ := fun t x =>
    dx W1 x * (1 + t * dy W2 x) + (1 + t * dx W1 x) * dy W2 x -
    (dy W1 x * (t * dx W2 x) + (t * dy W1 x) * dx W2 x)
  have hT := contDiff_stressT hm.1
  have hmat := contDiff_matterDens (K := K) hm.1
  have hB := contDiff_B hm.1
  let g : ℝ → ℂ → ℝ := fun t x => hDens K h (pullbackField U (Ft t)) x
  let g' : ℝ → ℂ → ℝ := fun t x =>
    (dx (matterDens K U) (Ft t x) * W1 x + dy (matterDens K U) (Ft t x) * W2 x) +
    (a11' t x * stressT11 U (Ft t x) +
      a11 t x * (dx (stressT11 U) (Ft t x) * W1 x + dy (stressT11 U) (Ft t x) * W2 x) +
     a12' t x * stressT12 U (Ft t x) +
      a12 t x * (dx (stressT12 U) (Ft t x) * W1 x + dy (stressT12 U) (Ft t x) * W2 x) +
     a22' t x * stressT22 U (Ft t x) +
      a22 t x * (dx (stressT22 U) (Ft t x) * W1 x + dy (stressT22 U) (Ft t x) * W2 x)) / 2 +
    (B U (Ft t x) * jDet t x - h) *
      ((dx (B U) (Ft t x) * W1 x + dy (B U) (Ft t x) * W2 x) * jDet t x +
       B U (Ft t x) * jDet' t x)
  have hg_eq : ∀ t x, g t x =
      matterDens K U (Ft t x) +
      (a11 t x * stressT11 U (Ft t x) + a12 t x * stressT12 U (Ft t x) +
       a22 t x * stressT22 U (Ft t x)) / 2 +
      (B U (Ft t x) * jDet t x - h) ^ 2 / 2 := fun t x => by
    dsimp [g]
    rw [hDens_eq_matter_add_mag, matterDens_pullback hm.1 (hFt_cd t) x, B_pullback hm.1 (hFt_cd t) x]
    have hD := hD_Ft t x
    dsimp [jacDet, a11, a12, a22, jDet]
    rw [hD.1, hD.2.1, hD.2.2.1, hD.2.2.2]
  have hderiv_g : ∀ x t, HasDerivAt (fun s => g s x) (g' t x) t := fun x t => by
    have heq : (fun s => g s x) = fun s =>
        matterDens K U (Ft s x) +
        (a11 s x * stressT11 U (Ft s x) + a12 s x * stressT12 U (Ft s x) +
         a22 s x * stressT22 U (Ft s x)) / 2 +
        (B U (Ft s x) * jDet s x - h) ^ 2 / 2 := funext fun s => hg_eq s x
    rw [heq]
    have hd_mat := hasDerivAt_shift_real (W1 := W1) (W2 := W2) hmat x t
    have hd_T11 := hasDerivAt_shift_real (W1 := W1) (W2 := W2) hT.1 x t
    have hd_T22 := hasDerivAt_shift_real (W1 := W1) (W2 := W2) hT.2.1 x t
    have hd_T12 := hasDerivAt_shift_real (W1 := W1) (W2 := W2) hT.2.2 x t
    have hd_B := hasDerivAt_shift_real (W1 := W1) (W2 := W2) hB x t
    have hd1 : HasDerivAt (fun s : ℝ => 1 + s * dx W1 x) (dx W1 x) t := by
      simpa using ((hasDerivAt_id t).mul_const (dx W1 x)).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ => s * dy W1 x) (dy W1 x) t := by
      simpa using (hasDerivAt_id t).mul_const (dy W1 x)
    have hd3 : HasDerivAt (fun s : ℝ => s * dx W2 x) (dx W2 x) t := by
      simpa using (hasDerivAt_id t).mul_const (dx W2 x)
    have hd4 : HasDerivAt (fun s : ℝ => 1 + s * dy W2 x) (dy W2 x) t := by
      simpa using ((hasDerivAt_id t).mul_const (dy W2 x)).const_add 1
    have ha11 : HasDerivAt (fun s => a11 s x) (a11' t x) t := by
      have h0 := ((hd1.pow 2).add (hd2.pow 2)).sub_const 1
      refine h0.congr_deriv ?_; dsimp [a11']; ring
    have ha12 : HasDerivAt (fun s => a12 s x) (a12' t x) t := by
      have h0 := ((hd1.mul hd3).add (hd2.mul hd4)).const_mul 2
      refine h0.congr_deriv ?_; dsimp [a12']; ring
    have ha22 : HasDerivAt (fun s => a22 s x) (a22' t x) t := by
      have h0 := ((hd3.pow 2).add (hd4.pow 2)).sub_const 1
      refine h0.congr_deriv ?_; dsimp [a22']; ring
    have hjDet : HasDerivAt (fun s => jDet s x) (jDet' t x) t := (hd1.mul hd4).sub (hd2.mul hd3)
    have hmag : HasDerivAt (fun s => (B U (Ft s x) * jDet s x - h) ^ 2 / 2)
        ((B U (Ft t x) * jDet t x - h) *
          ((dx (B U) (Ft t x) * W1 x + dy (B U) (Ft t x) * W2 x) * jDet t x +
           B U (Ft t x) * jDet' t x)) t := by
      have h0 := (((hd_B.mul hjDet).sub_const h).pow 2).div_const 2
      refine h0.congr_deriv ?_; dsimp only [Pi.mul_apply, Ft]; ring
    have hmid := (((ha11.mul hd_T11).add (ha12.mul hd_T12)).add (ha22.mul hd_T22)).div_const 2
    exact ((hd_mat.add hmid).add hmag).congr_deriv (by dsimp [g']; ring)
  have hFt_joint : Continuous (fun p : ℝ × ℂ => Ft p.1 p.2) :=
    continuous_snd.add ((Complex.continuous_ofReal.comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp (hW1.continuous.comp continuous_snd)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (hW2.continuous.comp continuous_snd)))))
  have hg'_joint : Continuous (fun p : ℝ × ℂ => g' p.1 p.2) := by
    have hW1c : Continuous (fun p : ℝ × ℂ => W1 p.2) := hW1.continuous.comp continuous_snd
    have hW2c : Continuous (fun p : ℝ × ℂ => W2 p.2) := hW2.continuous.comp continuous_snd
    have hW1x : Continuous (fun p : ℝ × ℂ => dx W1 p.2) := (contDiff_dx hW1).continuous.comp continuous_snd
    have hW1y : Continuous (fun p : ℝ × ℂ => dy W1 p.2) := (contDiff_dy hW1).continuous.comp continuous_snd
    have hW2x : Continuous (fun p : ℝ × ℂ => dx W2 p.2) := (contDiff_dx hW2).continuous.comp continuous_snd
    have hW2y : Continuous (fun p : ℝ × ℂ => dy W2 p.2) := (contDiff_dy hW2).continuous.comp continuous_snd
    have ha11c : Continuous (fun p : ℝ × ℂ => a11 p.1 p.2) :=
      (((continuous_const.add (continuous_fst.mul hW1x)).pow 2).add ((continuous_fst.mul hW1y).pow 2)).sub continuous_const
    have ha12c : Continuous (fun p : ℝ × ℂ => a12 p.1 p.2) :=
      continuous_const.mul (((continuous_const.add (continuous_fst.mul hW1x)).mul (continuous_fst.mul hW2x)).add
        ((continuous_fst.mul hW1y).mul (continuous_const.add (continuous_fst.mul hW2y))))
    have ha22c : Continuous (fun p : ℝ × ℂ => a22 p.1 p.2) :=
      (((continuous_fst.mul hW2x).pow 2).add ((continuous_const.add (continuous_fst.mul hW2y)).pow 2)).sub continuous_const
    have hjDetc : Continuous (fun p : ℝ × ℂ => jDet p.1 p.2) :=
      ((continuous_const.add (continuous_fst.mul hW1x)).mul (continuous_const.add (continuous_fst.mul hW2y))).sub
        ((continuous_fst.mul hW1y).mul (continuous_fst.mul hW2x))
    have ha11'c : Continuous (fun p : ℝ × ℂ => a11' p.1 p.2) :=
      ((continuous_const.mul (continuous_const.add (continuous_fst.mul hW1x))).mul hW1x).add
        ((continuous_const.mul (continuous_fst.mul hW1y)).mul hW1y)
    have ha12'c : Continuous (fun p : ℝ × ℂ => a12' p.1 p.2) :=
      continuous_const.mul ((((hW1x.mul (continuous_fst.mul hW2x)).add
        ((continuous_const.add (continuous_fst.mul hW1x)).mul hW2x)).add
        (hW1y.mul (continuous_const.add (continuous_fst.mul hW2y)))).add
        ((continuous_fst.mul hW1y).mul hW2y))
    have ha22'c : Continuous (fun p : ℝ × ℂ => a22' p.1 p.2) :=
      ((continuous_const.mul (continuous_fst.mul hW2x)).mul hW2x).add
        ((continuous_const.mul (continuous_const.add (continuous_fst.mul hW2y))).mul hW2y)
    have hjDet'c : Continuous (fun p : ℝ × ℂ => jDet' p.1 p.2) :=
      ((hW1x.mul (continuous_const.add (continuous_fst.mul hW2y))).add
        ((continuous_const.add (continuous_fst.mul hW1x)).mul hW2y)).sub
        ((hW1y.mul (continuous_fst.mul hW2x)).add ((continuous_fst.mul hW1y).mul hW2x))
    have hshift : ∀ {f : ℂ → ℝ}, ContDiff ℝ smTop f →
        Continuous (fun p : ℝ × ℂ => dx f (Ft p.1 p.2) * W1 p.2 + dy f (Ft p.1 p.2) * W2 p.2) := fun hf =>
      (((contDiff_dx hf).continuous.comp hFt_joint).mul hW1c).add
        (((contDiff_dy hf).continuous.comp hFt_joint).mul hW2c)
    exact ((hshift hmat).add
      (((((((ha11'c.mul (hT.1.continuous.comp hFt_joint)).add (ha11c.mul (hshift hT.1))).add
        (ha12'c.mul (hT.2.2.continuous.comp hFt_joint))).add (ha12c.mul (hshift hT.2.2))).add
        (ha22'c.mul (hT.2.1.continuous.comp hFt_joint))).add (ha22c.mul (hshift hT.2.1))).div_const 2)).add
      ((((hB.continuous.comp hFt_joint).mul hjDetc).sub continuous_const).mul
        (((hshift hB).mul hjDetc).add ((hB.continuous.comp hFt_joint).mul hjDet'c)))
  have hcomp_K : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ closure Ω) := isCompact_Icc.prod hΩ.2.2.1
  obtain ⟨M, hM⟩ := hcomp_K.exists_bound_of_continuousOn hg'_joint.continuousOn
  have hvol_lt : volume Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top
  have hhasDeriv : HasDerivAt (fun t : ℝ => hEnergy Ω K h (pullbackField U (Ft t)))
      (∫ x in Ω, g' 0 x) 0 := by
    have hE_eq : (fun t : ℝ => hEnergy Ω K h (pullbackField U (Ft t))) = fun t => ∫ x in Ω, g t x :=
      funext fun _ => rfl
    rw [hE_eq]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      (Eventually.of_forall fun t =>
        ((contDiff_hDens (K := K) (h := h) (okS_pullbackField hm.1 (hFt_cd t))).continuous.aestronglyMeasurable))
      (intOn_of_contOn_compact hΩ.2.2.1 (contDiff_hDens (K := K) (h := h) (okS_pullbackField hm.1 (hFt_cd 0))).continuous.continuousOn)
      (hg'_joint.comp (continuous_const.prodMk continuous_id) |>.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hΩ.1.measurableSet fun x hx t ht => ?_)
      (integrableOn_const (C := M) hvol_lt.ne)
      (ae_restrict_of_forall_mem hΩ.1.measurableSet fun x _ t _ => hderiv_g x t)).2
    have ht_Icc : t ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      exact ⟨by linarith only [(abs_lt.mp h1).1], by linarith only [(abs_lt.mp h1).2]⟩
    simpa [Real.norm_eq_abs] using hM (t, x) ⟨ht_Icc, subset_closure hx⟩
  have hmin_t : IsLocalMin (fun t : ℝ => hEnergy Ω K h (pullbackField U (Ft t))) 0 := by
    refine Eventually.of_forall fun t => ?_
    have h0 : pullbackField U (Ft 0) = U := by
      have hFt0 : Ft 0 = id := funext fun x => by simp [Ft]
      rw [hFt0]
      rcases U with ⟨P, A1, A2⟩
      dsimp [pullbackField]
      refine Prod.ext rfl (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
      · dsimp only; rw [(D_id x).1, (D_id x).2.2.1]; ring
      · dsimp only; rw [(D_id x).2.1, (D_id x).2.2.2]; ring
    dsimp only; rw [h0]
    exact hm.2 _ (okS_pullbackField hm.1 (hFt_cd t))
  have hzero : ∫ x in Ω, g' 0 x = 0 := by
    have h0 := hmin_t.deriv_eq_zero
    rwa [hhasDeriv.deriv] at h0
  have hg'0 : ∀ x, g' 0 x =
      (stressT11 U x * dx W1 x + stressT12 U x * (dy W1 x + dx W2 x) + stressT22 U x * dy W2 x +
       (B U x - h) * B U x * (dx W1 x + dy W2 x)) +
      (W1 x * dx (hDens K h U) x + W2 x * dy (hDens K h U) x) := fun x => by
    have hFt0x : Ft 0 x = x := by simp [Ft]
    have hdx_hd : dx (hDens K h U) x = dx (matterDens K U) x + (B U x - h) * dx (B U) x := by
      have heq : hDens K h U = fun u => matterDens K U u + ((B U u - h) ^ 2) * (1 / 2 : ℝ) :=
        funext fun u => by rw [hDens_eq_matter_add_mag]; ring
      rw [heq, congrFun (dx_add_eq hmat (((hB.sub contDiff_const).pow 2).mul contDiff_const)) x,
          EL.dx_mul ((hB.sub contDiff_const).pow 2) contDiff_const x]
      have hsq : dx (fun u => (B U u - h) ^ 2) x = 2 * (B U x - h) * dx (B U) x := by
        have h1 : (fun u => (B U u - h) ^ 2) = fun u => (B U u - h) * (B U u - h) := funext fun u => sq _
        rw [h1, EL.dx_mul (hB.sub contDiff_const) (hB.sub contDiff_const) x]
        have hsub : dx (fun u => B U u - h) x = dx (B U) x := by dsimp [dx]; exact deriv_sub_const h
        rw [hsub]; ring
      have hc : dx (fun _ : ℂ => (1 / 2 : ℝ)) x = 0 := by dsimp [dx]; exact deriv_const _ _
      rw [hsq, hc]; ring
    have hdy_hd : dy (hDens K h U) x = dy (matterDens K U) x + (B U x - h) * dy (B U) x := by
      have heq : hDens K h U = fun u => matterDens K U u + ((B U u - h) ^ 2) * (1 / 2 : ℝ) :=
        funext fun u => by rw [hDens_eq_matter_add_mag]; ring
      rw [heq, congrFun (dy_add_eq hmat (((hB.sub contDiff_const).pow 2).mul contDiff_const)) x,
          EL.dy_mul ((hB.sub contDiff_const).pow 2) contDiff_const x]
      have hsq : dy (fun u => (B U u - h) ^ 2) x = 2 * (B U x - h) * dy (B U) x := by
        have h1 : (fun u => (B U u - h) ^ 2) = fun u => (B U u - h) * (B U u - h) := funext fun u => sq _
        rw [h1, EL.dy_mul (hB.sub contDiff_const) (hB.sub contDiff_const) x]
        have hsub : dy (fun u => B U u - h) x = dy (B U) x := by dsimp [dy]; exact deriv_sub_const h
        rw [hsub]; ring
      have hc : dy (fun _ : ℂ => (1 / 2 : ℝ)) x = 0 := by dsimp [dy]; exact deriv_const _ _
      rw [hsq, hc]; ring
    dsimp [g', a11, a12, a22, a11', a12', a22', jDet, jDet']
    rw [hFt0x, hdx_hd, hdy_hd]; ring
  have hhd_cd : ContDiff ℝ smTop (hDens K h U) := contDiff_hDens hm.1
  have hibp_x := EL.integral_mul_dx_eq_neg hΩ hW1 hhd_cd (fun x hx => by rw [hfr1 x hx, zero_mul])
  have hibp_y := EL.integral_mul_dy_eq_neg hΩ hW2 hhd_cd (fun x hx => by rw [hfr2 x hx, zero_mul])
  let fMain : ℂ → ℝ := fun x =>
    stressT11 U x * dx W1 x + stressT12 U x * (dy W1 x + dx W2 x) + stressT22 U x * dy W2 x +
    (B U x - h) * B U x * (dx W1 x + dy W2 x)
  let fw1 : ℂ → ℝ := fun x => W1 x * dx (hDens K h U) x
  let fw2 : ℂ → ℝ := fun x => W2 x * dy (hDens K h U) x
  let fdx1 : ℂ → ℝ := fun x => dx W1 x * hDens K h U x
  let fdy2 : ℂ → ℝ := fun x => dy W2 x * hDens K h U x
  have hi_main : IntegrableOn fMain Ω :=
    intOn_of_contOn_compact hΩ.2.2.1
      ((((hT.1.continuous.mul (contDiff_dx hW1).continuous).add
        (hT.2.2.continuous.mul ((contDiff_dy hW1).continuous.add (contDiff_dx hW2).continuous))).add
        (hT.2.1.continuous.mul (contDiff_dy hW2).continuous)).add
        (((hB.continuous.sub continuous_const).mul hB.continuous).mul
          ((contDiff_dx hW1).continuous.add (contDiff_dy hW2).continuous))).continuousOn
  have hi_w1 : IntegrableOn fw1 Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (hW1.continuous.mul (contDiff_dx hhd_cd).continuous).continuousOn
  have hi_w2 : IntegrableOn fw2 Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 (hW2.continuous.mul (contDiff_dy hhd_cd).continuous).continuousOn
  have hi_dx1 : IntegrableOn fdx1 Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dx hW1).continuous.mul hhd_cd.continuous).continuousOn
  have hi_dy2 : IntegrableOn fdy2 Ω :=
    intOn_of_contOn_compact hΩ.2.2.1 ((contDiff_dy hW2).continuous.mul hhd_cd.continuous).continuousOn
  have hrew : ∫ x in Ω, g' 0 x = (∫ x in Ω, fMain x) + (∫ x in Ω, fw1 x) + (∫ x in Ω, fw2 x) := by
    have h1 := integral_add hi_main (hi_w1.add hi_w2)
    have h2 := integral_add hi_w1 hi_w2
    have h3 : ∫ x in Ω, g' 0 x = ∫ x in Ω, (fMain x + (fw1 x + fw2 x)) :=
      setIntegral_congr_fun hΩ.1.measurableSet fun x _ => hg'0 x
    change ∫ x in Ω, (fMain x + (fw1 x + fw2 x)) = (∫ x in Ω, fMain x) + ∫ x in Ω, (fw1 x + fw2 x) at h1
    change ∫ x in Ω, (fw1 x + fw2 x) = (∫ x in Ω, fw1 x) + ∫ x in Ω, fw2 x at h2
    linarith only [h1, h2, h3]
  have hgoal_eq :
      ∫ x in Ω, (stressT11 U x * dx W1 x + stressT12 U x * (dy W1 x + dx W2 x) + stressT22 U x * dy W2 x +
        (magStress h U x - matterDens K U x) * (dx W1 x + dy W2 x)) =
      (∫ x in Ω, fMain x) - (∫ x in Ω, fdx1 x) - (∫ x in Ω, fdy2 x) := by
    have h1 := integral_sub hi_main hi_dx1
    have h2 := integral_sub (hi_main.sub hi_dx1) hi_dy2
    have h3 : ∫ x in Ω, (stressT11 U x * dx W1 x + stressT12 U x * (dy W1 x + dx W2 x) + stressT22 U x * dy W2 x +
          (magStress h U x - matterDens K U x) * (dx W1 x + dy W2 x)) =
        ∫ x in Ω, ((fMain x - fdx1 x) - fdy2 x) :=
      setIntegral_congr_fun hΩ.1.measurableSet fun x _ => by
        dsimp only [fMain, fdx1, fdy2, magStress]; rw [hDens_eq_matter_add_mag]; ring
    change ∫ x in Ω, (fMain x - fdx1 x) = (∫ x in Ω, fMain x) - ∫ x in Ω, fdx1 x at h1
    change ∫ x in Ω, ((fMain x - fdx1 x) - fdy2 x) = (∫ x in Ω, (fMain x - fdx1 x)) - ∫ x in Ω, fdy2 x at h2
    linarith only [h1, h2, h3]
  rw [hgoal_eq]
  change ∫ z in Ω, fw1 z = -∫ z in Ω, fdx1 z at hibp_x
  change ∫ z in Ω, fw2 z = -∫ z in Ω, fdy2 z at hibp_y
  linarith only [hzero, hrew, hibp_x, hibp_y]

end GeoSampleMI1
