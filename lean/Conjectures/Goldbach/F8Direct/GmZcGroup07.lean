import Conjectures.Goldbach.F8Direct.GmZcGroup06

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundZetaPhase
section
noncomputable section
open Complex Real MeasureTheory
open scoped Topology ComplexConjugate

namespace TernaryGoldbach.RSBounds.BacklundZetaPhase
open BacklundCountIdentity

lemma riemannZeta_horizontal_ne_zero {T : ℝ} (hgood : zetaGoodHeight T)
    (σ : ℝ) : riemannZeta ((σ : ℂ) + T * Complex.I) ≠ 0 := by
  intro h
  have := hgood _ h
  simp at this

lemma hasDerivAt_horizontal_line (T σ : ℝ) :
    HasDerivAt (fun u : ℝ => (u : ℂ) + T * Complex.I) 1 σ := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 σ :=
    Complex.ofRealCLM.hasDerivAt (x := σ)
  simpa using h.add_const ((T : ℂ) * Complex.I)

lemma analyticAt_riemannZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ riemannZeta s := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_ne_nhds hs] with z hz
  exact differentiableAt_riemannZeta hz

lemma horizontal_ne_one_of_ne_zero {T : ℝ} (hT : T ≠ 0) (σ : ℝ) :
    (σ : ℂ) + T * Complex.I ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
    Complex.one_im, zero_add] at him
  exact hT him

lemma hasDerivAt_zeta_horiz {T : ℝ} (hT : T ≠ 0) (σ : ℝ) :
    HasDerivAt (fun u : ℝ => riemannZeta ((u : ℂ) + T * Complex.I))
      (deriv riemannZeta ((σ : ℂ) + T * Complex.I)) σ := by
  have hz : HasDerivAt riemannZeta
      (deriv riemannZeta ((σ : ℂ) + T * Complex.I)) ((σ : ℂ) + T * Complex.I) :=
    (differentiableAt_riemannZeta (horizontal_ne_one_of_ne_zero hT σ)).hasDerivAt
  have h := HasDerivAt.scomp (g₁ := riemannZeta) (h := fun u : ℝ => (u : ℂ) + T * Complex.I) σ
    hz (hasDerivAt_horizontal_line T σ)
  rw [one_smul] at h
  exact h

lemma continuous_logDeriv_horiz {T : ℝ} (hT : T ≠ 0) (hgood : zetaGoodHeight T) :
    Continuous (fun σ : ℝ => logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)) := by
  rw [continuous_iff_continuousAt]; intro σ
  have hline : ContinuousAt (fun u : ℝ => (u : ℂ) + T * Complex.I) σ :=
    (Complex.continuous_ofReal.add continuous_const).continuousAt
  have hana : AnalyticAt ℂ riemannZeta ((σ : ℂ) + T * Complex.I) :=
    analyticAt_riemannZeta_of_ne_one (horizontal_ne_one_of_ne_zero hT σ)
  have hζ : ContinuousAt (fun u : ℝ => riemannZeta ((u : ℂ) + T * Complex.I)) σ :=
    ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => (u : ℂ) + T * Complex.I)
      hana.continuousAt hline
  have hζ' : ContinuousAt (fun u : ℝ => deriv riemannZeta ((u : ℂ) + T * Complex.I)) σ :=
    ContinuousAt.comp (g := deriv riemannZeta) (f := fun u : ℝ => (u : ℂ) + T * Complex.I)
      hana.deriv.continuousAt hline
  have hne := riemannZeta_horizontal_ne_zero hgood σ
  have : ContinuousAt (fun u : ℝ =>
      deriv riemannZeta ((u : ℂ) + T * Complex.I) /
        riemannZeta ((u : ℂ) + T * Complex.I)) σ := hζ'.div hζ hne
  simpa only [logDeriv_apply] using this

def zetaHArg (T a σ : ℝ) : ℝ :=
  (riemannZeta ((a : ℂ) + T * Complex.I)).arg
    + ∫ u in a..σ, (logDeriv riemannZeta ((u : ℂ) + T * Complex.I)).im

def zetaHReInt (T a σ : ℝ) : ℝ :=
  ∫ u in a..σ, (logDeriv riemannZeta ((u : ℂ) + T * Complex.I)).re

def zetaHPsi (T a σ : ℝ) : ℂ :=
  riemannZeta ((σ : ℂ) + T * Complex.I) * Complex.exp (-(zetaHArg T a σ : ℂ) * Complex.I)

def zetaHG (T a σ : ℝ) : ℂ :=
  zetaHPsi T a σ * Complex.exp (-(zetaHReInt T a σ : ℂ))

lemma hasDerivAt_zetaHArg {T : ℝ} (hT : T ≠ 0) (hgood : zetaGoodHeight T) (a σ : ℝ) :
    HasDerivAt (zetaHArg T a)
      ((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im) σ := by
  have hcont : Continuous (fun u : ℝ => (logDeriv riemannZeta ((u : ℂ) + T * Complex.I)).im) :=
    Complex.continuous_im.comp (continuous_logDeriv_horiz hT hgood)
  have hFTC := (hcont.integral_hasStrictDerivAt a σ).hasDerivAt
  unfold zetaHArg
  exact hFTC.const_add _

lemma hasDerivAt_zetaHReInt {T : ℝ} (hT : T ≠ 0) (hgood : zetaGoodHeight T) (a σ : ℝ) :
    HasDerivAt (zetaHReInt T a)
      ((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).re) σ := by
  have hcont : Continuous (fun u : ℝ => (logDeriv riemannZeta ((u : ℂ) + T * Complex.I)).re) :=
    Complex.continuous_re.comp (continuous_logDeriv_horiz hT hgood)
  have hFTC := (hcont.integral_hasStrictDerivAt a σ).hasDerivAt
  unfold zetaHReInt
  exact hFTC

lemma hasDerivAt_zetaHPsi {T : ℝ} (hT : T ≠ 0) (hgood : zetaGoodHeight T) (a σ : ℝ) :
    HasDerivAt (zetaHPsi T a)
      (((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).re : ℂ) * zetaHPsi T a σ) σ := by
  have hne := riemannZeta_horizontal_ne_zero hgood σ
  have hA : HasDerivAt (fun u : ℝ => riemannZeta ((u : ℂ) + T * Complex.I))
      (deriv riemannZeta ((σ : ℂ) + T * Complex.I)) σ := hasDerivAt_zeta_horiz hT σ
  have hθ : HasDerivAt (zetaHArg T a)
      ((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im) σ :=
    hasDerivAt_zetaHArg hT hgood a σ
  have hθc : HasDerivAt (fun s => ((zetaHArg T a s : ℝ) : ℂ))
      (((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im : ℂ)) σ := hθ.ofReal_comp
  have hexpArg : HasDerivAt (fun s => (-(zetaHArg T a s : ℂ)) * Complex.I)
      ((-(((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im : ℂ))) * Complex.I) σ :=
    (hθc.neg).mul_const Complex.I
  have hB : HasDerivAt (fun s => Complex.exp ((-(zetaHArg T a s : ℂ)) * Complex.I))
      (Complex.exp ((-(zetaHArg T a σ : ℂ)) * Complex.I)
        * ((-(((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im : ℂ))) * Complex.I)) σ :=
    hexpArg.cexp
  have hmul := hA.mul hB
  have hDL : logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)
        * riemannZeta ((σ : ℂ) + T * Complex.I)
      = deriv riemannZeta ((σ : ℂ) + T * Complex.I) := by
    rw [logDeriv_apply]; field_simp
  have hkey : logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)
        - ((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im : ℂ) * Complex.I
      = ((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).re : ℂ) := by
    have := Complex.re_add_im (logDeriv riemannZeta ((σ : ℂ) + T * Complex.I))
    linear_combination -this
  have hval :
      deriv riemannZeta ((σ : ℂ) + T * Complex.I)
          * Complex.exp ((-(zetaHArg T a σ : ℂ)) * Complex.I)
        + riemannZeta ((σ : ℂ) + T * Complex.I)
          * (Complex.exp ((-(zetaHArg T a σ : ℂ)) * Complex.I)
            * ((-(((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im : ℂ))) * Complex.I))
      = ((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).re : ℂ) * zetaHPsi T a σ := by
    unfold zetaHPsi
    rw [← hDL]
    linear_combination
      (riemannZeta ((σ : ℂ) + T * Complex.I)
        * Complex.exp ((-(zetaHArg T a σ : ℂ)) * Complex.I)) * hkey
  rw [hval] at hmul
  exact hmul

lemma hasDerivAt_zetaHG {T : ℝ} (hT : T ≠ 0) (hgood : zetaGoodHeight T) (a σ : ℝ) :
    HasDerivAt (zetaHG T a) 0 σ := by
  have hP := hasDerivAt_zetaHPsi hT hgood a σ
  have hgg := hasDerivAt_zetaHReInt hT hgood a σ
  have hggc : HasDerivAt (fun s => ((zetaHReInt T a s : ℝ) : ℂ))
      (((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).re : ℂ)) σ := hgg.ofReal_comp
  have hExpG : HasDerivAt (fun s => Complex.exp (-(zetaHReInt T a s : ℂ)))
      (Complex.exp (-(zetaHReInt T a σ : ℂ))
        * (-(((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).re : ℂ)))) σ :=
    (hggc.neg).cexp
  have hmul := hP.mul hExpG
  have hval :
      (((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).re : ℂ) * zetaHPsi T a σ)
          * Complex.exp (-(zetaHReInt T a σ : ℂ))
        + zetaHPsi T a σ
          * (Complex.exp (-(zetaHReInt T a σ : ℂ))
            * (-(((logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).re : ℂ)))) = 0 := by ring
  rw [hval] at hmul
  exact hmul

theorem zeta_eq_norm_mul_cis {T : ℝ} (hT : T ≠ 0) (hgood : zetaGoodHeight T) (a σ : ℝ) :
    riemannZeta ((σ : ℂ) + T * Complex.I)
      = (‖riemannZeta ((σ : ℂ) + T * Complex.I)‖ : ℂ)
        * Complex.exp ((zetaHArg T a σ : ℂ) * Complex.I) := by

  have hGall : ∀ x, HasDerivAt (zetaHG T a) 0 x := fun x => hasDerivAt_zetaHG hT hgood a x
  have hconst := is_const_of_deriv_eq_zero (𝕜 := ℝ)
    (fun x => (hGall x).differentiableAt) (fun x => (hGall x).deriv) σ a

  have hGa : zetaHG T a a = (‖riemannZeta ((a : ℂ) + T * Complex.I)‖ : ℂ) := by
    unfold zetaHG zetaHPsi zetaHReInt zetaHArg
    rw [intervalIntegral.integral_same, intervalIntegral.integral_same]
    simp only [Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one, add_zero]

    set w := riemannZeta ((a : ℂ) + T * Complex.I) with hw
    nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_assoc, ← Complex.exp_add]
    rw [show (Complex.arg w : ℂ) * Complex.I + (-(Complex.arg w : ℂ)) * Complex.I = 0 by ring]
    rw [Complex.exp_zero, mul_one]
  rw [hGa] at hconst

  have hEne : Complex.exp (-(zetaHReInt T a σ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hGσ : zetaHPsi T a σ * Complex.exp (-(zetaHReInt T a σ : ℂ))
      = (‖riemannZeta ((a : ℂ) + T * Complex.I)‖ : ℂ) := hconst
  have hEinv : (Complex.exp (-(zetaHReInt T a σ : ℂ)))⁻¹
      = ((Real.exp (zetaHReInt T a σ)) : ℂ) := by
    rw [Complex.exp_neg, inv_inv, ← Complex.ofReal_exp]
  have hpsiσ : zetaHPsi T a σ
      = (‖riemannZeta ((a : ℂ) + T * Complex.I)‖ : ℂ) * ((Real.exp (zetaHReInt T a σ)) : ℂ) := by
    have h := eq_div_of_mul_eq hEne hGσ
    rwa [div_eq_mul_inv, hEinv] at h

  have hr_nonneg : 0 ≤ ‖riemannZeta ((a : ℂ) + T * Complex.I)‖ * Real.exp (zetaHReInt T a σ) := by
    positivity
  have hpsiσ' : zetaHPsi T a σ
      = ((‖riemannZeta ((a : ℂ) + T * Complex.I)‖ * Real.exp (zetaHReInt T a σ) : ℝ) : ℂ) := by
    rw [hpsiσ]; push_cast; ring
  have hnormψ : ‖zetaHPsi T a σ‖ = ‖riemannZeta ((σ : ℂ) + T * Complex.I)‖ := by
    unfold zetaHPsi
    rw [norm_mul, Complex.norm_exp]
    simp
  have hr_eq : ‖riemannZeta ((a : ℂ) + T * Complex.I)‖ * Real.exp (zetaHReInt T a σ)
      = ‖riemannZeta ((σ : ℂ) + T * Complex.I)‖ := by
    have h := hnormψ
    rw [hpsiσ', Complex.norm_real, Real.norm_of_nonneg hr_nonneg] at h
    exact h
  have hpsiσ_norm : zetaHPsi T a σ = (‖riemannZeta ((σ : ℂ) + T * Complex.I)‖ : ℂ) := by
    rw [hpsiσ', hr_eq]

  have h1 : riemannZeta ((σ : ℂ) + T * Complex.I)
      * Complex.exp (-(zetaHArg T a σ : ℂ) * Complex.I)
      = (‖riemannZeta ((σ : ℂ) + T * Complex.I)‖ : ℂ) := by
    have := hpsiσ_norm; unfold zetaHPsi at this; exact this
  calc riemannZeta ((σ : ℂ) + T * Complex.I)
      = riemannZeta ((σ : ℂ) + T * Complex.I)
          * Complex.exp (-(zetaHArg T a σ : ℂ) * Complex.I)
          * Complex.exp ((zetaHArg T a σ : ℂ) * Complex.I) := by
        rw [mul_assoc, ← Complex.exp_add]
        rw [show (-(zetaHArg T a σ : ℂ) * Complex.I) + (zetaHArg T a σ : ℂ) * Complex.I = 0 by ring]
        rw [Complex.exp_zero, mul_one]
    _ = (‖riemannZeta ((σ : ℂ) + T * Complex.I)‖ : ℂ)
          * Complex.exp ((zetaHArg T a σ : ℂ) * Complex.I) := by rw [h1]

theorem re_zeta_pow_eq {T : ℝ} (hT : T ≠ 0) (hgood : zetaGoodHeight T) (a σ : ℝ) (N : ℕ) :
    ((riemannZeta ((σ : ℂ) + T * Complex.I)) ^ N).re
      = ‖riemannZeta ((σ : ℂ) + T * Complex.I)‖ ^ N
        * Real.cos ((N : ℝ) * zetaHArg T a σ) := by
  conv_lhs => rw [zeta_eq_norm_mul_cis hT hgood a σ]
  rw [mul_pow, ← Complex.exp_nat_mul,
    show (N : ℂ) * ((zetaHArg T a σ : ℂ) * Complex.I)
        = ((N : ℝ) * zetaHArg T a σ : ℝ) * Complex.I by push_cast; ring,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem zetaHArg_sub_eq_integral {T : ℝ} (hT : T ≠ 0) (hgood : zetaGoodHeight T)
    (a x y : ℝ) :
    zetaHArg T a x - zetaHArg T a y
      = ∫ σ in y..x, (logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im := by
  have hcontIm : Continuous
      (fun u : ℝ => (logDeriv riemannZeta ((u : ℂ) + T * Complex.I)).im) :=
    Complex.continuous_im.comp (continuous_logDeriv_horiz hT hgood)
  have hIx : IntervalIntegrable
      (fun u : ℝ => (logDeriv riemannZeta ((u : ℂ) + T * Complex.I)).im)
      volume a x := hcontIm.intervalIntegrable a x
  have hIy : IntervalIntegrable
      (fun u : ℝ => (logDeriv riemannZeta ((u : ℂ) + T * Complex.I)).im)
      volume a y := hcontIm.intervalIntegrable a y
  have hkey := intervalIntegral.integral_interval_sub_left hIx hIy
  unfold zetaHArg
  rw [← hkey]
  ring

theorem zetaHArg_continuous {T : ℝ} (hT : T ≠ 0) (hgood : zetaGoodHeight T)
    (a : ℝ) : Continuous (zetaHArg T a) :=
  continuous_iff_continuousAt.mpr fun σ =>
    (hasDerivAt_zetaHArg hT hgood a σ).continuousAt

theorem zeta_translate_conj (T x : ℝ) :
    riemannZeta ((x : ℂ) - T * Complex.I) =
      conj (riemannZeta ((x : ℂ) + T * Complex.I)) := by
  rw [← riemannZeta_conj]
  congr 1
  simp [sub_eq_add_neg]

theorem powerAverage_zeta_real (T x : ℝ) (n : ℕ) :
    BacklundJensen.powerAverage
      (fun z => riemannZeta (z + T * Complex.I))
      (fun z => riemannZeta (z - T * Complex.I)) n (x : ℂ) =
        ((riemannZeta ((x : ℂ) + T * Complex.I) ^ n).re : ℂ) :=
  BacklundJensen.powerAverage_center (zeta_translate_conj T x) n

theorem powerAverage_zeta_eq_zero_of_cos {T : ℝ} (hT : T ≠ 0)
    (hgood : zetaGoodHeight T) (a x : ℝ) (n : ℕ)
    (hcos : Real.cos ((n : ℝ) * zetaHArg T a x) = 0) :
    BacklundJensen.powerAverage
      (fun z => riemannZeta (z + T * Complex.I))
      (fun z => riemannZeta (z - T * Complex.I)) n (x : ℂ) = 0 := by
  rw [powerAverage_zeta_real, re_zeta_pow_eq hT hgood a x n, hcos, mul_zero,
    Complex.ofReal_zero]

theorem phase_reflection_eq_integral {T : ℝ} (hT : T ≠ 0)
    (hgood : zetaGoodHeight T) (a δ : ℝ) :
    (zetaHArg T a (1 / 2 + δ) - zetaHArg T a (1 / 2)) -
      (zetaHArg T a (1 / 2) - zetaHArg T a (1 / 2 - δ)) =
      ∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ),
        BacklundGammaReflection.zetaReflectionDifference σ T := by
  let f : ℝ → ℝ := fun σ =>
    (logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im
  have hc : Continuous f :=
    Complex.continuous_im.comp (continuous_logDeriv_horiz hT hgood)
  have hrc : Continuous (fun σ => f (1 - σ)) :=
    hc.comp (continuous_const.sub continuous_id)
  rw [zetaHArg_sub_eq_integral hT hgood a (1 / 2 + δ) (1 / 2),
    zetaHArg_sub_eq_integral hT hgood a (1 / 2) (1 / 2 - δ)]
  change (∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), f σ) -
      (∫ σ in (1 / 2 - δ : ℝ)..(1 / 2), f σ) =
      ∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), f σ - f (1 - σ)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (hrc.intervalIntegrable _ _)]
  congr 1
  convert (intervalIntegral.integral_comp_sub_left f (a := (1 / 2 : ℝ))
    (b := 1 / 2 + δ) 1).symm using 1 <;> congr 1 <;> ring

theorem abs_phase_reflection_le {T δ : ℝ} (hT : 1 ≤ T)
    (hgood : zetaGoodHeight T) (a : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 3 / 4) :
    |(zetaHArg T a (1 / 2 + δ) - zetaHArg T a (1 / 2)) -
      (zetaHArg T a (1 / 2) - zetaHArg T a (1 / 2 - δ))| ≤ 4 * δ ^ 2 / T := by
  rw [phase_reflection_eq_integral (by linarith : T ≠ 0) hgood a δ]
  exact BacklundGammaReflection.abs_integral_zetaReflectionDifference_le hT hδ0 hδ1
    (fun σ _ => ⟨riemannZeta_horizontal_ne_zero hgood σ,
      riemannZeta_horizontal_ne_zero hgood (1 - σ)⟩)

theorem abs_phase_reflection_le_four_div {T δ : ℝ} (hT : 1 ≤ T)
    (hgood : zetaGoodHeight T) (a : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 3 / 4) :
    |(zetaHArg T a (1 / 2 + δ) - zetaHArg T a (1 / 2)) -
      (zetaHArg T a (1 / 2) - zetaHArg T a (1 / 2 - δ))| ≤ 4 / T := by
  refine (abs_phase_reflection_le hT hgood a hδ0 hδ1).trans ?_
  apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ T)
  nlinarith

theorem analyticOnNhd_zeta_translate {T R : ℝ} (hRT : R < T) :
    AnalyticOnNhd ℂ (fun z => riemannZeta (z + T * Complex.I))
        (Metric.closedBall (5 / 4 : ℂ) R) ∧
      AnalyticOnNhd ℂ (fun z => riemannZeta (z - T * Complex.I))
        (Metric.closedBall (5 / 4 : ℂ) R) := by
  have him (z : ℂ) (hz : z ∈ Metric.closedBall (5 / 4 : ℂ) R) : |z.im| ≤ R := by
    have hd : ‖z - (5 / 4 : ℂ)‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hi := Complex.abs_im_le_norm (z - (5 / 4 : ℂ))
    simpa using hi.trans hd
  constructor
  · intro z hz
    have hp : z + T * Complex.I ≠ 1 := by
      intro he
      have hh := congrArg Complex.im he
      simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.one_im] at hh
      have hb := (abs_le.mp (him z hz)).1
      linarith
    exact (analyticAt_riemannZeta_of_ne_one hp).comp
      (f := fun w : ℂ => w + T * Complex.I) (x := z)
      (analyticAt_id.add analyticAt_const)
  · intro z hz
    have hp : z - T * Complex.I ≠ 1 := by
      intro he
      have hh := congrArg Complex.im he
      simp only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re, Complex.one_im] at hh
      have hb := (abs_le.mp (him z hz)).2
      linarith
    exact (analyticAt_riemannZeta_of_ne_one hp).comp
      (f := fun w : ℂ => w - T * Complex.I) (x := z)
      (analyticAt_id.sub analyticAt_const)

theorem horizontal_argument_bound {T R : ℝ} {B : ℂ → ℝ}
    (hT : 1 ≤ T) (hgood : zetaGoodHeight T)
    (hR : 3 / 4 < R) (hRT : R < T)
    (hB : CircleIntegrable B (5 / 4 : ℂ) R)
    (hB0 : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) R, 0 ≤ B z)
    (hfb : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) R,
      ‖riemannZeta (z + T * Complex.I)‖ ≤ Real.exp (B z))
    (hgb : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) R,
      ‖riemannZeta (z - T * Complex.I)‖ ≤ Real.exp (B z)) :
    |∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
      (logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im| / Real.pi ≤
      (circleAverage B (5 / 4 : ℂ) R -
        Real.log ‖riemannZeta ((5 / 4 : ℂ) + T * Complex.I)‖) /
          (2 * Real.log (R / (3 / 4))) + 2 / (Real.pi * T) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨hf, hg⟩ := analyticOnNhd_zeta_translate hRT
  have h := BacklundPairedPower.argument_bound
    (f := fun z => riemannZeta (z + T * Complex.I))
    (g := fun z => riemannZeta (z - T * Complex.I))
    (θ := zetaHArg T (5 / 4)) (E := 4 / T) hR (by positivity) hf hg
    (by simpa using riemannZeta_horizontal_ne_zero hgood (5 / 4))
    (by simpa using zeta_translate_conj T (5 / 4)) hB hB0 hfb hgb
    (zetaHArg_continuous hT0.ne' hgood (5 / 4)).continuousOn
    (fun n x _ hx => powerAverage_zeta_eq_zero_of_cos hT0.ne' hgood (5 / 4) x n hx)
    (fun δ hδ0 hδ1 => abs_phase_reflection_le_four_div hT hgood (5 / 4) hδ0.le hδ1)
  rw [zetaHArg_sub_eq_integral hT0.ne' hgood (5 / 4) (5 / 4) (1 / 2)] at h
  convert h using 1 <;> ring

end TernaryGoldbach.RSBounds.BacklundZetaPhase
end
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundGammaPhaseShift
section
open Complex Filter Set MeasureTheory
open scoped Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundGammaPhase

theorem norm_digamma_sub_le_of_re_ge {N : ℝ} (hN : 1 ≤ N) {z₁ z₂ : ℂ}
    (h1 : N ≤ z₁.re) (h2 : N ≤ z₂.re) :
    ‖Complex.digamma z₁ - Complex.digamma z₂‖ ≤ 2 * ‖z₁ - z₂‖ / N := by
  have hn1 := GammaSolution.ne_neg_natCast_of_mem
    (GammaSolution.mem_rightHalfPlane_iff.mpr (by linarith : 0 < z₁.re))
  have hn2 := GammaSolution.ne_neg_natCast_of_mem
    (GammaSolution.mem_rightHalfPlane_iff.mpr (by linarith : 0 < z₂.re))
  have hs1 := GammaSolution.summable_gaussTerm hn1
  have hs2 := GammaSolution.summable_gaussTerm hn2
  have hdiff : Complex.digamma z₁ - Complex.digamma z₂ =
      ∑' k, (GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k) := by
    rw [GammaSolution.digamma_eq_gaussSum (by linarith),
      GammaSolution.digamma_eq_gaussSum (by linarith),
      GammaSolution.gaussSum, GammaSolution.gaussSum, hs1.tsum_sub hs2]
    ring
  have hk : ∀ k : ℕ, ‖GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k‖ ≤
      ‖z₁ - z₂‖ * (2 * (((k : ℝ) + N) * ((k : ℝ) + N + 1))⁻¹) := by
    intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : (0 : ℝ) < k + N := by linarith
    have hz1 : ((k : ℂ) + z₁) ≠ 0 := fun h => hn1 k (by linear_combination h)
    have hz2 : ((k : ℂ) + z₂) ≠ 0 := fun h => hn2 k (by linear_combination h)
    have he : GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k =
        (z₁ - z₂) / (((k : ℂ) + z₁) * ((k : ℂ) + z₂)) := by
      simp only [GammaSolution.gaussTerm]
      field_simp
      ring
    have hnz1 : (k : ℝ) + N ≤ ‖(k : ℂ) + z₁‖ := by
      have hh := Complex.re_le_norm ((k : ℂ) + z₁)
      simp only [add_re, natCast_re] at hh
      linarith
    have hnz2 : (k : ℝ) + N ≤ ‖(k : ℂ) + z₂‖ := by
      have hh := Complex.re_le_norm ((k : ℂ) + z₂)
      simp only [add_re, natCast_re] at hh
      linarith
    have hp : ((k : ℝ) + N) ^ 2 ≤ ‖((k : ℂ) + z₁) * ((k : ℂ) + z₂)‖ := by
      rw [norm_mul, pow_two]
      exact mul_le_mul hnz1 hnz2 hk1.le (norm_nonneg _)
    have hc : 1 / ((k : ℝ) + N) ^ 2 ≤
        2 * (((k : ℝ) + N) * ((k : ℝ) + N + 1))⁻¹ := by
      change 1 / ((k : ℝ) + N) ^ 2 ≤
        2 / (((k : ℝ) + N) * ((k : ℝ) + N + 1))
      rw [div_le_div_iff₀ (sq_pos_of_pos hk1) (by positivity)]
      nlinarith
    rw [he, norm_div]
    calc
      _ ≤ ‖z₁ - z₂‖ / ((k : ℝ) + N) ^ 2 :=
        div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hk1) hp
      _ = ‖z₁ - z₂‖ * (1 / ((k : ℝ) + N) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  have htele := GammaSolution.hasSum_comparison (t := N) hN ‖z₁ - z₂‖
  have hsumn : Summable (fun k : ℕ =>
      ‖GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hk htele.summable
  rw [hdiff]
  calc
    _ ≤ ∑' k, ‖GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k‖ :=
      norm_tsum_le_tsum_norm hsumn
    _ ≤ ‖z₁ - z₂‖ * (2 * N⁻¹) := by
      rw [← htele.tsum_eq]
      exact Summable.tsum_le_tsum hk hsumn htele.summable
    _ = _ := by simp only [div_eq_mul_inv]; ring

noncomputable def phaseAt (a τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, (Complex.digamma ((a : ℂ) + t * I)).re

theorem continuous_digamma_unscaled {a : ℝ} (ha : 0 < a) :
    Continuous (fun t : ℝ ↦ Complex.digamma ((a : ℂ) + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (differentiableAt_digamma (by simpa using ha)).continuousAt.comp
    (by fun_prop : ContinuousAt (fun t : ℝ ↦ (a : ℂ) + t * I) t)

theorem digamma_quarter_shift_re_error {N t : ℝ} (hN : 1 ≤ N) (ht : 0 ≤ t) :
    |(Complex.digamma (((N + 1 / 4 : ℝ) : ℂ) + t * I)).re - Real.log N| ≤
      (2 * t + 5 / 4) / N := by
  have hN0 : 0 < N := by linarith
  have hx : 0 < N + 1 / 4 := by linarith
  have hd := norm_digamma_sub_le_of_re_ge hN
    (z₁ := (((N + 1 / 4 : ℝ) : ℂ) + t * I))
    (z₂ := ((N + 1 / 4 : ℝ) : ℂ))
    (by simp) (by simp)
  have hnorm : ‖(((N + 1 / 4 : ℝ) : ℂ) + t * I) - ((N + 1 / 4 : ℝ) : ℂ)‖ = t := by
    simp [norm_mul, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [hnorm] at hd
  have hreal : |(Complex.digamma ((N + 1 / 4 : ℝ) : ℂ)).re - Real.log (N + 1 / 4)| ≤
      1 / (N + 1 / 4) := by
    rw [GammaSolution.digamma_ofReal hx, Complex.ofReal_re]
    exact GammaSolution.abs_deriv_log_Gamma_sub_log_le hx
  have hi : 1 / (N + 1 / 4) ≤ 1 / N :=
    one_div_le_one_div_of_le hN0 (by linarith)
  have hlog : |Real.log (N + 1 / 4) - Real.log N| ≤ (1 / 4) / N := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hN0 (by linarith)))]
    have hh := Real.log_le_sub_one_of_pos (div_pos hx hN0)
    rw [Real.log_div hx.ne' hN0.ne'] at hh
    have he : (N + 1 / 4) / N - 1 = (1 / 4) / N := by field_simp; ring
    rwa [he] at hh
  have hre := (Complex.abs_re_le_norm
    (Complex.digamma (((N + 1 / 4 : ℝ) : ℂ) + t * I) -
      Complex.digamma ((N + 1 / 4 : ℝ) : ℂ))).trans hd
  rw [Complex.sub_re] at hre
  have he : (2 * t + 5 / 4) / N = 2 * t / N + 1 / N + (1 / 4) / N := by ring
  rw [he, abs_le]
  rcases abs_le.mp hre with ⟨hrelo, hrehi⟩
  rcases abs_le.mp hreal with ⟨hrlo, hrhi⟩
  rcases abs_le.mp hlog with ⟨hllo, hlhi⟩
  constructor <;> linarith

theorem phaseAt_quarter_shift_error {N τ : ℝ} (hN : 1 ≤ N) (hτ : 0 ≤ τ) :
    |phaseAt (N + 1 / 4) τ - τ * Real.log N| ≤
      τ * (2 * τ + 5 / 4) / N := by
  have hx : 0 < N + 1 / 4 := by linarith
  have hi : IntervalIntegrable
      (fun t : ℝ ↦ (Complex.digamma (((N + 1 / 4 : ℝ) : ℂ) + t * I)).re) volume 0 τ :=
    (Complex.continuous_re.comp (continuous_digamma_unscaled hx)).intervalIntegrable 0 τ
  have he : phaseAt (N + 1 / 4) τ - τ * Real.log N =
      ∫ t in (0 : ℝ)..τ,
        ((Complex.digamma (((N + 1 / 4 : ℝ) : ℂ) + t * I)).re - Real.log N) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const]
    simp [phaseAt, smul_eq_mul]
  rw [he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _t in (0 : ℝ)..τ, (2 * τ + 5 / 4) / N := by
      apply intervalIntegral.norm_integral_le_of_norm_le hτ
      · filter_upwards with t ht
        rw [Real.norm_eq_abs]
        exact (digamma_quarter_shift_re_error hN ht.1.le).trans
          (div_le_div_of_nonneg_right (by linarith [ht.2]) (by linarith))
      · exact intervalIntegrable_const
    _ = _ := by simp [smul_eq_mul]; ring

theorem tendsto_phaseAt_quarter_shift {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun N : ℕ ↦ phaseAt ((N : ℝ) + 1 / 4) τ - τ * Real.log N)
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g := fun N : ℕ ↦ τ * (2 * τ + 5 / 4) / (N : ℝ))
    (Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _))
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [Real.norm_eq_abs]
    exact phaseAt_quarter_shift_error (by exact_mod_cast hN) hτ
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end TernaryGoldbach.RSBounds.BacklundGammaPhase
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundGammaPhaseArctan
section
open Complex Real Filter MeasureTheory intervalIntegral
open scoped Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundGammaPhase

theorem integral_const_div_sq_add_sq {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    ∫ t in (0:ℝ)..τ, c / (c ^ 2 + t ^ 2) = Real.arctan (τ / c) := by
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) τ,
      HasDerivAt (fun u : ℝ => Real.arctan (u / c)) (c / (c ^ 2 + t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => u / c) (1 / c) t := by
      simpa using (hasDerivAt_id t).div_const c
    have h2 := h1.arctan
    convert h2 using 1
    have hden : (0:ℝ) < 1 + (t / c) ^ 2 := by positivity
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => c / (c ^ 2 + t ^ 2)) (Set.uIcc 0 τ) := by
    apply ContinuousOn.div (g := fun t : ℝ => c ^ 2 + t ^ 2) continuousOn_const (by fun_prop)
    intro t _
    positivity
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hcont.intervalIntegrable
  simpa using this

theorem phaseAt_add_one {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    phaseAt (a + 1) τ = phaseAt a τ + Real.arctan (τ / a) := by
  have he : ∀ t : ℝ, (Complex.digamma (((a + 1 : ℝ) : ℂ) + t * I)).re =
      (Complex.digamma ((a : ℂ) + t * I)).re + a / (a ^ 2 + t ^ 2) := by
    intro t
    have hn := GammaSolution.ne_neg_natCast_of_mem
      (s := (a : ℂ) + t * I)
      (GammaSolution.mem_rightHalfPlane_iff.mpr (by simpa using ha))
    have hrec := Complex.digamma_apply_add_one ((a : ℂ) + t * I) hn
    have harg : (a : ℂ) + t * I + 1 = ((a + 1 : ℝ) : ℂ) + t * I := by
      push_cast
      ring
    rw [harg] at hrec
    rw [hrec, Complex.add_re, Complex.inv_re, Complex.normSq_apply]
    simp [pow_two]
  have hi : IntervalIntegrable (fun t : ℝ ↦ (Complex.digamma ((a : ℂ) + t * I)).re) volume 0 τ :=
    (Complex.continuous_re.comp (continuous_digamma_unscaled ha)).intervalIntegrable 0 τ
  have hj : IntervalIntegrable (fun t : ℝ ↦ a / (a ^ 2 + t ^ 2)) volume 0 τ := by
    apply Continuous.intervalIntegrable
    apply Continuous.div (g := fun t : ℝ => a ^ 2 + t ^ 2) continuous_const (by fun_prop)
    intro t
    positivity
  unfold phaseAt
  simp_rw [he]
  rw [intervalIntegral.integral_add hi hj, integral_const_div_sq_add_sq ha τ]

theorem phaseAt_add_nat {a : ℝ} (ha : 0 < a) (τ : ℝ) (N : ℕ) :
    phaseAt (a + N) τ = phaseAt a τ +
      ∑ k ∈ Finset.range N, Real.arctan (τ / (a + k)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpos : 0 < a + (N : ℝ) := by positivity
    rw [Nat.cast_add_one, ← add_assoc, phaseAt_add_one hpos, ih, Finset.sum_range_succ]
    ring

theorem tendsto_arctan_gauss_phase {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun N : ℕ ↦ τ * Real.log N -
        ∑ k ∈ Finset.range N, Real.arctan (τ / (1 / 4 + (k : ℝ))))
      atTop (𝓝 (phaseAt (1 / 4) τ)) := by
  have hlim : Tendsto (fun N : ℕ ↦ phaseAt (1 / 4) τ -
      (phaseAt ((N : ℝ) + 1 / 4) τ - τ * Real.log N))
      atTop (𝓝 (phaseAt (1 / 4) τ - 0)) :=
    tendsto_const_nhds.sub (tendsto_phaseAt_quarter_shift hτ)
  have he : ∀ N : ℕ, phaseAt (1 / 4) τ -
      (phaseAt ((N : ℝ) + 1 / 4) τ - τ * Real.log N) =
      τ * Real.log N - ∑ k ∈ Finset.range N, Real.arctan (τ / (1 / 4 + (k : ℝ))) := by
    intro N
    rw [add_comm (N : ℝ) (1 / 4), phaseAt_add_nat (by norm_num : (0 : ℝ) < 1 / 4)]
    ring
  simp only [sub_zero, he] at hlim
  exact hlim

theorem arctan_le_self' {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmono : MonotoneOn (fun u : ℝ => u - Real.arctan u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_arctan).continuousOn
    · exact (differentiable_id.sub Real.differentiable_arctan).differentiableOn
    · intro u _
      have hd : HasDerivAt (fun u : ℝ => u - Real.arctan u)
          (1 - 1 / (1 + u ^ 2)) u := (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
      rw [hd.deriv]
      have : (0:ℝ) < 1 + u ^ 2 := by positivity
      rw [sub_nonneg, div_le_one this]
      nlinarith
  have := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx
  simpa [Real.arctan_zero] using this

end TernaryGoldbach.RSBounds.BacklundGammaPhase
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundGammaPhasePrimitive
section
open Real Filter MeasureTheory intervalIntegral
open scoped Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundGammaPhase

theorem hasDerivAt_arctan_quotient {τ x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ Real.arctan (τ / u)) (-τ / (x ^ 2 + τ ^ 2)) x := by
  have h := ((hasDerivAt_const x τ).div (hasDerivAt_id x) hx.ne').arctan
  simp only [Pi.div_apply, id_eq, zero_mul, zero_sub, mul_one] at h
  convert h using 1
  have hden : 0 < 1 + (τ / x) ^ 2 := by positivity
  field_simp <;> ring

theorem hasDerivAt_arctan_quotient_deriv {τ x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ ↦ -τ / (u ^ 2 + τ ^ 2))
      (2 * τ * x / (x ^ 2 + τ ^ 2) ^ 2) x := by
  have hden : 0 < x ^ 2 + τ ^ 2 := by positivity
  have h := (hasDerivAt_const x (-τ)).div
    ((hasDerivAt_pow 2 x).add_const (τ ^ 2)) hden.ne'
  convert h using 1 <;> ring

noncomputable def arctanPrimitive (τ x : ℝ) : ℝ :=
  x * Real.arctan (τ / x) + τ / 2 * Real.log (x ^ 2 + τ ^ 2)

theorem hasDerivAt_arctanPrimitive {τ x : ℝ} (hx : 0 < x) :
    HasDerivAt (arctanPrimitive τ) (Real.arctan (τ / x)) x := by
  have hden : 0 < x ^ 2 + τ ^ 2 := by positivity
  have hlog := (((hasDerivAt_pow 2 x).add_const (τ ^ 2)).log hden.ne').const_mul (τ / 2)
  have hp := (hasDerivAt_id x).mul (hasDerivAt_arctan_quotient (τ := τ) hx)
  convert hp.add hlog using 1
  · rfl
  · simp only [id_eq]
    field_simp <;> ring

theorem integral_arctan_quotient {a : ℝ} (ha : 0 < a) (τ : ℝ) (N : ℕ) :
    (∫ x in a..(a + N), Real.arctan (τ / x)) =
      arctanPrimitive τ (a + N) - arctanPrimitive τ a := by
  have hle : a ≤ a + (N : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg N)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [Set.uIcc_of_le hle] at hx
    exact hasDerivAt_arctanPrimitive (ha.trans_le hx.1)
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    exact (hasDerivAt_arctan_quotient (τ := τ) (ha.trans_le hx.1)).continuousAt.continuousWithinAt

theorem tendsto_mul_arctan_quotient {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + a) * Real.arctan (τ / ((N : ℝ) + a)))
      atTop (𝓝 τ) := by
  have hr : Tendsto (fun N : ℕ ↦ τ / ((N : ℝ) + a)) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop)
    · exact Filter.Eventually.of_forall (fun N ↦ div_pos hτ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) ha))
  have hs : Tendsto (fun u : ℝ ↦ Real.arctan u / u) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hh := (Real.hasDerivAt_arctan 0).tendsto_slope.mono_left
      (nhdsGT_le_nhdsNE (0 : ℝ))
    simpa [slope_fun_def_field] using hh
  have hm := (hs.comp hr).mul_const τ
  convert hm using 1
  · funext N
    have hn : (N : ℝ) + a ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    field_simp [hn, hτ.ne'] <;> ring
  · ring

theorem tendsto_arctanPrimitive_sub_log {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    Tendsto (fun N : ℕ ↦ arctanPrimitive τ (a + N) - τ * Real.log N)
      atTop (𝓝 τ) := by
  have harg := tendsto_mul_arctan_quotient ha hτ
  have hd : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + a) - Real.log N)
      atTop (𝓝 0) :=
    (Real.tendsto_log_comp_add_sub_log a).comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun N : ℕ ↦ τ / ((N : ℝ) + a)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop)
  have hl : Tendsto (fun N : ℕ ↦ Real.log (1 + (τ / ((N : ℝ) + a)) ^ 2))
      atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds.add (hr.pow 2)).log (by norm_num : (1 : ℝ) + 0 ^ 2 ≠ 0)
    simpa using hh
  have hm := (harg.add (hd.const_mul τ)).add (hl.const_mul (τ / 2))
  convert hm using 1
  · funext N
    have hx : 0 < (N : ℝ) + a := by positivity
    have he : ((N : ℝ) + a) ^ 2 + τ ^ 2 =
        ((N : ℝ) + a) ^ 2 * (1 + (τ / ((N : ℝ) + a)) ^ 2) := by
      field_simp <;> ring
    dsimp [arctanPrimitive]
    rw [add_comm a (N : ℝ), he, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  · ring

theorem phase_correction_eq {τ : ℝ} (hτ : 0 < τ) :
    arctanPrimitive τ (1 / 4) - Real.arctan (τ / (1 / 4)) / 2 - τ -
        (τ * Real.log τ - τ - Real.pi / 8) =
      τ / 2 * Real.log (1 + ((1 / 4) / τ) ^ 2) +
        (1 / 4) * Real.arctan ((1 / 4) / τ) := by
  have he : (1 / 4 : ℝ) ^ 2 + τ ^ 2 = τ ^ 2 * (1 + ((1 / 4) / τ) ^ 2) := by
    field_simp
    ring
  have hat : Real.arctan (τ / (1 / 4)) = Real.pi / 2 - Real.arctan ((1 / 4) / τ) := by
    simpa only [inv_div] using Real.arctan_inv_of_pos (by positivity : 0 < (1 / 4 : ℝ) / τ)
  unfold arctanPrimitive
  rw [hat, he, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  ring

theorem phase_correction_bounds {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ arctanPrimitive τ (1 / 4) - Real.arctan (τ / (1 / 4)) / 2 - τ -
        (τ * Real.log τ - τ - Real.pi / 8) ∧
    arctanPrimitive τ (1 / 4) - Real.arctan (τ / (1 / 4)) / 2 - τ -
        (τ * Real.log τ - τ - Real.pi / 8) ≤ 3 / (32 * τ) := by
  rw [phase_correction_eq hτ]
  have hl0 : 0 ≤ Real.log (1 + ((1 / 4) / τ) ^ 2) :=
    Real.log_nonneg (by nlinarith [sq_nonneg ((1 / 4 : ℝ) / τ)])
  have ha0 : 0 ≤ Real.arctan ((1 / 4) / τ) := Real.arctan_nonneg.mpr (by positivity)
  have hlu : Real.log (1 + ((1 / 4) / τ) ^ 2) ≤ ((1 / 4) / τ) ^ 2 := by
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((1 / 4 : ℝ) / τ) ^ 2)
    linarith
  have hau := arctan_le_self' (by positivity : 0 ≤ (1 / 4 : ℝ) / τ)
  constructor
  · positivity
  · calc
      _ ≤ τ / 2 * (((1 / 4) / τ) ^ 2) + (1 / 4) * ((1 / 4) / τ) := by gcongr
      _ = 3 / (32 * τ) := by field_simp; ring

end TernaryGoldbach.RSBounds.BacklundGammaPhase
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundTrapezoid
section
open Set MeasureTheory intervalIntegral
open scoped Interval

namespace TernaryGoldbach.RSBounds.BacklundTrapezoid

noncomputable section

def kernel (a x : ℝ) : ℝ := (x - a) * (a + 1 - x) / 2

theorem kernel_nonneg {a x : ℝ} (hx : x ∈ Icc a (a + 1)) :
    0 ≤ kernel a x := by
  unfold kernel
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
    (by norm_num)

theorem kernel_le {a x : ℝ} : kernel a x ≤ 1 / 8 := by
  unfold kernel
  nlinarith [sq_nonneg (x - a - 1 / 2)]

theorem hasDerivAt_kernel (a x : ℝ) :
    HasDerivAt (kernel a) (a + 1 / 2 - x) x := by
  change HasDerivAt (fun y : ℝ => (y - a) * (a + 1 - y) / 2) _ x
  convert (((hasDerivAt_id x).sub_const a).mul
    ((hasDerivAt_id x).const_sub (a + 1))).div_const 2 using 1 <;>
    norm_num <;> ring

theorem error_eq_integral_kernel {f f' f'' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x ∈ Icc a (a + 1), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a (a + 1), HasDerivAt f' (f'' x) x)
    (hfi : IntervalIntegrable f'' volume a (a + 1)) :
    trapezoidal_error f 1 a (a + 1) =
      ∫ x in a..(a + 1), kernel a x * f'' x := by
  have hab : a ≤ a + 1 := by linarith
  have hu : [[a, a + 1]] = Icc a (a + 1) := uIcc_of_le hab
  have hf0 : ContinuousOn f [[a, a + 1]] := by
    rw [hu]; exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hf1 : ContinuousOn f' [[a, a + 1]] := by
    rw [hu]; exact fun x hx => (hf' x hx).continuousAt.continuousWithinAt
  have hK : Continuous (kernel a) := by unfold kernel; fun_prop
  have hL : Continuous (fun x : ℝ => a + 1 / 2 - x) := by fun_prop
  have h1 := integral_mul_deriv_eq_deriv_mul
    (a := a) (b := a + 1)
    (fun x _ => hasDerivAt_kernel a x)
    (fun x hx => hf' x (hu ▸ hx)) (hL.intervalIntegrable _ _) hfi
  have h2 := integral_mul_deriv_eq_deriv_mul
    (a := a) (b := a + 1)
    (fun x _ => (hasDerivAt_id x).const_sub (a + 1 / 2))
    (fun x hx => hf x (hu ▸ hx))
    (continuous_const.intervalIntegrable _ _) hf1.intervalIntegrable
  have hneg : (∫ x in a..(a + 1), (-1 : ℝ) * f x) =
      -(∫ x in a..(a + 1), f x) := by simp
  rw [hneg] at h2
  have hKa : kernel a a = 0 := by simp [kernel]
  have hKb : kernel a (a + 1) = 0 := by simp [kernel]
  rw [hKa, hKb, zero_mul, zero_mul, sub_self, zero_sub] at h1
  rw [trapezoidal_error, trapezoidal_integral_one]
  simp only [id_eq] at h2
  ring_nf at h1 h2 ⊢
  linarith

theorem error_bounds {f f' f'' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x ∈ Icc a (a + 1), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a (a + 1), HasDerivAt f' (f'' x) x)
    (hfi : IntervalIntegrable f'' volume a (a + 1))
    (hnn : ∀ x ∈ Icc a (a + 1), 0 ≤ f'' x) :
    0 ≤ trapezoidal_error f 1 a (a + 1) ∧
      trapezoidal_error f 1 a (a + 1) ≤ (f' (a + 1) - f' a) / 8 := by
  rw [error_eq_integral_kernel hf hf' hfi]
  have hab : a ≤ a + 1 := by linarith
  have hK : Continuous (kernel a) := by unfold kernel; fun_prop
  have hki : IntervalIntegrable (fun x => kernel a x * f'' x) volume a (a + 1) :=
    hfi.continuousOn_mul hK.continuousOn
  constructor
  · exact integral_nonneg hab (fun x hx => mul_nonneg (kernel_nonneg hx) (hnn x hx))
  · have hbound := integral_mono_on hab hki (hfi.const_mul (1 / 8 : ℝ))
      (fun x hx => mul_le_mul_of_nonneg_right kernel_le (hnn x hx))
    have he := integral_eq_sub_of_hasDerivAt
      (fun x hx => hf' x ((uIcc_of_le hab) ▸ hx)) hfi
    rw [intervalIntegral.integral_const_mul, he] at hbound
    linarith

theorem sum_error_eq {f : ℝ → ℝ} {a : ℝ} (N : ℕ)
    (hi : ∀ k < N, IntervalIntegrable f volume (a + k) (a + k + 1)) :
    (∑ k ∈ Finset.range N, trapezoidal_error f 1 (a + k) (a + k + 1)) =
      (∑ k ∈ Finset.range N, f (a + k)) + (f (a + N) - f a) / 2 -
        ∫ x in a..(a + N), f x := by
  have hi' := sum_integral_adjacent_intervals (a := fun k : ℕ => a + k)
    (f := f) (n := N) (fun k hk => by simpa [Nat.cast_add, add_assoc] using hi k hk)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at hi'
  have hs := Finset.sum_range_succ' (fun k : ℕ => f (a + k)) N
  rw [Finset.sum_range_succ] at hs
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at hs
  simp_rw [trapezoidal_error, trapezoidal_integral_one,
    show ∀ k : ℕ, (a + k + 1 - (a + k)) / 2 = (1 / 2 : ℝ) by intro k; ring]
  rw [Finset.sum_sub_distrib, hi', ← Finset.mul_sum, Finset.sum_add_distrib]
  linarith

end

end TernaryGoldbach.RSBounds.BacklundTrapezoid
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundGammaPhaseEstimate
section
open Real Filter MeasureTheory intervalIntegral
open scoped Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundGammaPhase

theorem arctan_unit_error_bounds {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    0 ≤ trapezoidal_error (fun x : ℝ ↦ Real.arctan (τ / x)) 1 a (a + 1) ∧
    trapezoidal_error (fun x : ℝ ↦ Real.arctan (τ / x)) 1 a (a + 1) ≤
      ((-τ / ((a + 1) ^ 2 + τ ^ 2)) - (-τ / (a ^ 2 + τ ^ 2))) / 8 := by
  apply BacklundTrapezoid.error_bounds
    (f' := fun x : ℝ ↦ -τ / (x ^ 2 + τ ^ 2))
    (f'' := fun x : ℝ ↦ 2 * τ * x / (x ^ 2 + τ ^ 2) ^ 2)
  · intro x hx
    exact hasDerivAt_arctan_quotient (ha.trans_le hx.1)
  · intro x hx
    exact hasDerivAt_arctan_quotient_deriv (ha.trans_le hx.1)
  · apply Continuous.intervalIntegrable
    apply Continuous.div (f := fun x : ℝ ↦ 2 * τ * x) (g := fun x : ℝ ↦ (x ^ 2 + τ ^ 2) ^ 2)
      (by fun_prop) (by fun_prop)
    intro x
    positivity
  · intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    positivity

noncomputable def arctanTrapSum (τ : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, trapezoidal_error (fun x : ℝ ↦ Real.arctan (τ / x)) 1
    (1 / 4 + (k : ℝ)) (1 / 4 + (k : ℝ) + 1)

theorem arctanTrapSum_bounds {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    0 ≤ arctanTrapSum τ N ∧
      arctanTrapSum τ N ≤
        ((-τ / ((1 / 4 + (N : ℝ)) ^ 2 + τ ^ 2)) -
          (-τ / ((1 / 4 : ℝ) ^ 2 + τ ^ 2))) / 8 := by
  induction N with
  | zero => simp [arctanTrapSum]
  | succ N ih =>
    have hu := arctan_unit_error_bounds (a := 1 / 4 + (N : ℝ)) (by positivity) hτ
    have he : arctanTrapSum τ (N + 1) = arctanTrapSum τ N +
        trapezoidal_error (fun x : ℝ ↦ Real.arctan (τ / x)) 1
          (1 / 4 + (N : ℝ)) (1 / 4 + (N : ℝ) + 1) := by
      simp [arctanTrapSum, Finset.sum_range_succ]
    rw [he]
    push_cast
    constructor
    · linarith [ih.1, hu.1]
    · have hp : 1 / 4 + ((N : ℝ) + 1) = 1 / 4 + (N : ℝ) + 1 := by ring
      rw [hp]
      linarith [ih.2, hu.2]

theorem arctanTrapSum_le {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    arctanTrapSum τ N ≤ 1 / (8 * τ) := by
  have hu := (arctanTrapSum_bounds hτ N).2
  have hn : -τ / ((1 / 4 + (N : ℝ)) ^ 2 + τ ^ 2) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have he : τ / ((1 / 4 : ℝ) ^ 2 + τ ^ 2) ≤ 1 / τ := by
    rw [div_le_div_iff₀ (by positivity) hτ]
    nlinarith
  have he' : 1 / (8 * τ) = (1 / τ) / 8 := by ring
  rw [he']
  simp only [neg_div] at hu hn
  linarith

theorem arctanTrapSum_eq (τ : ℝ) (N : ℕ) :
    arctanTrapSum τ N =
      (∑ k ∈ Finset.range N, Real.arctan (τ / (1 / 4 + (k : ℝ)))) +
        (Real.arctan (τ / (1 / 4 + (N : ℝ))) - Real.arctan (τ / (1 / 4))) / 2 -
        (arctanPrimitive τ (1 / 4 + (N : ℝ)) - arctanPrimitive τ (1 / 4)) := by
  unfold arctanTrapSum
  rw [BacklundTrapezoid.sum_error_eq N]
  · rw [integral_arctan_quotient (by norm_num : (0 : ℝ) < 1 / 4)]
  · intro k _
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le (by linarith : 1 / 4 + (k : ℝ) ≤ 1 / 4 + (k : ℝ) + 1)] at hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    exact (hasDerivAt_arctan_quotient (τ := τ) hx0).continuousAt.continuousWithinAt

theorem tendsto_arctanTrapSum {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (arctanTrapSum τ) atTop
      (𝓝 (arctanPrimitive τ (1 / 4) - Real.arctan (τ / (1 / 4)) / 2 - τ -
        phaseAt (1 / 4) τ)) := by
  have hG := tendsto_arctan_gauss_phase hτ.le
  have hP := tendsto_arctanPrimitive_sub_log (by norm_num : (0 : ℝ) < 1 / 4) hτ
  have hq : Tendsto (fun N : ℕ ↦ τ / (1 / 4 + (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hA : Tendsto (fun N : ℕ ↦ Real.arctan (τ / (1 / 4 + (N : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_arctan.tendsto 0).comp hq
  have hC : Tendsto (fun _ : ℕ ↦ arctanPrimitive τ (1 / 4) - Real.arctan (τ / (1 / 4)) / 2)
      atTop (𝓝 (arctanPrimitive τ (1 / 4) - Real.arctan (τ / (1 / 4)) / 2)) :=
    tendsto_const_nhds
  convert ((hC.sub hG).sub hP).add (hA.div_const 2) using 1
  · funext N
    rw [arctanTrapSum_eq]
    ring
  · ring

theorem phaseAt_remainder_bound {τ : ℝ} (hτ : 0 < τ) :
    |phaseAt (1 / 4) τ - τ * Real.log τ + τ + Real.pi / 8| ≤ 1 / (8 * τ) := by
  have hlim := tendsto_arctanTrapSum hτ
  have hE0 : 0 ≤ arctanPrimitive τ (1 / 4) - Real.arctan (τ / (1 / 4)) / 2 - τ -
      phaseAt (1 / 4) τ := by
    apply ge_of_tendsto hlim
    exact Filter.Eventually.of_forall (fun N ↦ (arctanTrapSum_bounds hτ N).1)
  have hE1 : arctanPrimitive τ (1 / 4) - Real.arctan (τ / (1 / 4)) / 2 - τ -
      phaseAt (1 / 4) τ ≤ 1 / (8 * τ) :=
    le_of_tendsto' hlim (arctanTrapSum_le hτ)
  have hC := phase_correction_bounds hτ
  have hu : 3 / (32 * τ) ≤ 1 / (8 * τ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [abs_le]
  constructor <;> linarith [hC.1, hC.2]

theorem gamma_phase_remainder_bound {T : ℝ} (hT : 0 < T) :
    |phaseIntegral T - T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8| ≤
      1 / (4 * T) := by
  have hh := phaseAt_remainder_bound (τ := T / 2) (by positivity)
  have he : phaseAt (1 / 4) (T / 2) = phaseIntegral T := by
    simp [phaseAt, phaseIntegral]
  rw [he] at hh
  convert hh using 1 <;> ring

end TernaryGoldbach.RSBounds.BacklundGammaPhase
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCountJensen
section
open Complex MeasureTheory Real
open scoped Interval

namespace TernaryGoldbach.RSBounds.BacklundCountIdentity

theorem count_le_circle_majorant {T R : ℝ} {B : ℂ → ℝ}
    (hT : 1 ≤ T) (hgood : zetaGoodHeight T)
    (hR : 3 / 4 < R) (hRT : R < T)
    (hB : CircleIntegrable B (5 / 4 : ℂ) R)
    (hB0 : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) R, 0 ≤ B z)
    (hfb : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) R,
      ‖riemannZeta (z + T * I)‖ ≤ Real.exp (B z))
    (hgb : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) R,
      ‖riemannZeta (z - T * I)‖ ≤ Real.exp (B z)) :
    |(N T : ℝ) - mainTerm T| ≤
      (circleAverage B (5 / 4 : ℂ) R + Real.log (3.426 : ℝ)) /
        (2 * Real.log (R / (3 / 4))) + 1 / 2 +
        2 / (Real.pi * T) + 1 / (4 * Real.pi * T) := by
  have hT0 : 0 < T := by linarith
  have hp : 0 < Real.pi := Real.pi_pos
  have hq : 0 < Real.log (R / (3 / 4)) :=
    Real.log_pos ((one_lt_div (by norm_num)).mpr hR)
  have hhor := BacklundZetaPhase.horizontal_argument_bound hT hgood hR hRT hB hB0 hfb hgb
  have hcenter : -Real.log (3.426 : ℝ) ≤
      Real.log ‖riemannZeta ((5 / 4 : ℂ) + T * I)‖ := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 3.426)
      (zeta_norm_lower_five_fourths_3426 T)
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat] at hh
    simpa only [Real.log_div one_ne_zero (by norm_num : (3.426 : ℝ) ≠ 0),
      Real.log_one, zero_sub] using hh
  have hhor' :
      |∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
        (logDeriv riemannZeta ((σ : ℂ) + T * I)).im| / Real.pi ≤
      (circleAverage B (5 / 4 : ℂ) R + Real.log (3.426 : ℝ)) /
        (2 * Real.log (R / (3 / 4))) + 2 / (Real.pi * T) := by
    apply hhor.trans
    gcongr
    linarith
  have hv := BacklundAnchor.abs_vertical_integral_le T
  have ha : |zetaArgVar T| / Real.pi ≤
      1 / 2 +
      (circleAverage B (5 / 4 : ℂ) R + Real.log (3.426 : ℝ)) /
        (2 * Real.log (R / (3 / 4))) + 2 / (Real.pi * T) := by
    unfold zetaArgVar arcVariation
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
    have hh := abs_sub_le
      (∫ t in (0 : ℝ)..T, (logDeriv riemannZeta ((5 / 4 : ℂ) + t * I)).re)
      (0 : ℝ)
      (∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
        (logDeriv riemannZeta ((σ : ℂ) + T * I)).im)
    simp only [sub_zero, zero_sub, abs_neg] at hh
    have hd := div_le_div_of_nonneg_right hh hp.le
    have hv' := div_le_div_of_nonneg_right hv hp.le
    have he : (Real.pi / 2) / Real.pi = (1 / 2 : ℝ) := by field_simp
    rw [he] at hv'
    rw [add_div] at hd
    linarith
  have hg := div_le_div_of_nonneg_right
    (BacklundGammaPhase.gamma_phase_remainder_bound hT0) hp.le
  change |gammaStirlingRemainder T| / Real.pi ≤ (1 / (4 * T)) / Real.pi at hg
  rw [count_identity_mainTerm hT0 hgood]
  have hh := abs_add_le (zetaArgVar T / Real.pi) (gammaStirlingRemainder T / Real.pi)
  rw [abs_div, abs_div, abs_of_pos hp] at hh
  have he : (1 / (4 * T)) / Real.pi = 1 / (4 * Real.pi * T) := by ring
  rw [he] at hg
  have he' : mainTerm T + zetaArgVar T / Real.pi + gammaStirlingRemainder T / Real.pi -
      mainTerm T = zetaArgVar T / Real.pi + gammaStirlingRemainder T / Real.pi := by ring
  rw [he']
  linarith

end TernaryGoldbach.RSBounds.BacklundCountIdentity
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.WeightedZeroSums
section
open Set MeasureTheory
open scoped BigOperators

namespace TernaryGoldbach.RSBounds

noncomputable def rosserF (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8

noncomputable def rosserR (C t : ℝ) : ℝ :=
  0.137 * Real.log t + 0.443 * Real.log (Real.log t) + C

theorem hasDerivAt_rosserF {t : ℝ} (ht : 0 < t) :
    HasDerivAt rosserF (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) t := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hq : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht.ne' hp
  have hdiv := (hasDerivAt_id t).div_const (2 * Real.pi)
  have hh := ((hdiv.mul (hdiv.log hq)).sub hdiv).add_const (7 / 8 : ℝ)
  convert hh using 1
  · rfl
  · dsimp only [id_eq]
    field_simp [hp, ht.ne']
    <;> ring

end TernaryGoldbach.RSBounds
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundLowScalarBase
section
open Real

namespace TernaryGoldbach.RSBounds.BacklundLowScalar
open SmallTotientProduct

structure LogCert where
  k : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

def LogCert.Valid (c : LogCert) : Prop := 0 < c.a ∧ 0 < c.b ∧ c.b ≤ c.a
instance (c : LogCert) : Decidable c.Valid := by unfold LogCert.Valid; infer_instance

def LogCert.ratio (c : LogCert) : ℚ := (2 : ℚ) ^ c.k * (1 + (c.b : ℚ) / c.a)
def LogCert.lower (c : LogCert) : ℚ :=
  ((c.k : ℚ) * qLo 1 1 + qLo c.a c.b) / (10 ^ 30 : ℚ)
def LogCert.upper (c : LogCert) : ℚ :=
  ((c.k : ℚ) * qHi 1 1 + qHi c.a c.b) / (10 ^ 30 : ℚ)

lemma LogCert.log_bounds {c : LogCert} (hc : c.Valid) :
    (c.lower : ℝ) ≤ Real.log (c.ratio : ℝ) ∧
      Real.log (c.ratio : ℝ) ≤ (c.upper : ℝ) := by
  have ha : (0 : ℝ) < c.a := by exact_mod_cast hc.1
  have hb : (0 : ℝ) < c.b := by exact_mod_cast hc.2.1
  have h1 := q_bounds hc.1 hc.2.1 hc.2.2
  have h2 := q_bounds (a := 1) (b := 1) (by decide) (by decide) (by decide)
  norm_num only [Nat.cast_one, div_one] at h2
  have hk : (0 : ℝ) ≤ c.k := Nat.cast_nonneg _
  have hl := mul_le_mul_of_nonneg_left h2.1 hk
  have hu := mul_le_mul_of_nonneg_left h2.2 hk
  have he : Real.log (c.ratio : ℝ) =
      (c.k : ℝ) * Real.log 2 + Real.log (1 + (c.b : ℝ) / c.a) := by
    unfold LogCert.ratio
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [he]
  unfold LogCert.lower LogCert.upper
  push_cast
  constructor
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 10 ^ 30)]
    nlinarith
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 30)]
    nlinarith

lemma LogCert.log_gt {c : LogCert} (hc : c.Valid) {l : ℚ} (hl : l < c.lower) :
    (l : ℝ) < Real.log (c.ratio : ℝ) :=
  (show (l : ℝ) < (c.lower : ℝ) by exact_mod_cast hl).trans_le (LogCert.log_bounds hc).1

structure MainCert where
  t : ℚ
  lower : LogCert
  upper : LogCert
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def MainCert.Valid (c : MainCert) : Prop :=
  c.lower.Valid ∧ c.upper.Valid ∧
  1 < c.lower.ratio ∧ 0 ≤ c.upper.ratio ∧
  c.lower.ratio * (44 / 7 : ℚ) ≤ c.t ∧
  c.t ≤ c.upper.ratio * (157 / 25 : ℚ) ∧
  c.lo < c.lower.ratio * c.lower.lower - c.upper.ratio + 7 / 8 ∧
  c.upper.ratio * c.upper.upper - c.lower.ratio + 7 / 8 < c.hi
instance (c : MainCert) : Decidable c.Valid := by unfold MainCert.Valid; infer_instance

end TernaryGoldbach.RSBounds.BacklundLowScalar
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundFinalScalar
section
open Real

namespace TernaryGoldbach.RSBounds.BacklundFinalScalar
open BacklundLowScalar

lemma log_hundred_gt : (4.6 : ℝ) < Real.log 100 := by
  have h := LogCert.log_gt (c := ⟨6, 16, 9⟩) (by decide)
    (l := (23 / 5 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at h ⊢
  exact h

lemma log_four_point_six_gt : (1.5 : ℝ) < Real.log (4.6 : ℝ) := by
  have h := LogCert.log_gt (c := ⟨2, 20, 3⟩) (by decide)
    (l := (3 / 2 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at h ⊢
  exact h

noncomputable def roundedEnvelope (T : ℝ) : ℝ :=
  0.1361 * Real.log (T + 33 / 25) +
  0.4423 * Real.log (Real.log (T + 33 / 25)) + 1.5803 +
  Real.log ((T - 33 / 25) ^ 2 / ((T - 33 / 25) ^ 2 - 4)) +
  2 / (Real.pi * T) + 1 / (4 * Real.pi * T)

lemma roundedEnvelope_lt_rosser {T : ℝ} (hT : 100 ≤ T) :
    roundedEnvelope T < rosserR 1.588 T := by
  have hT0 : 0 < T := by linarith
  have hp : 0 < Real.pi := Real.pi_pos
  have hl : (4.6 : ℝ) < Real.log T :=
    log_hundred_gt.trans_le (Real.log_le_log (by norm_num) hT)
  have hl0 : 0 < Real.log T := by linarith
  have hll : (1.5 : ℝ) < Real.log (Real.log T) :=
    log_four_point_six_gt.trans_le (Real.log_le_log (by norm_num) hl.le)
  have hs : Real.log (T + 33 / 25) ≤ Real.log T + (33 / 25) / T := by
    have hf : T + 33 / 25 = T * (1 + (33 / 25) / T) := by field_simp
    rw [hf, Real.log_mul hT0.ne' (by positivity)]
    have hh := Real.log_le_sub_one_of_pos
      (by positivity : (0 : ℝ) < 1 + (33 / 25) / T)
    linarith
  have hsp : 0 < Real.log (T + 33 / 25) := Real.log_pos (by linarith)
  have hss : Real.log (Real.log (T + 33 / 25)) ≤
      Real.log (Real.log T) + (33 / 25) / (T * Real.log T) := by
    apply (Real.log_le_log hsp hs).trans
    have hf : Real.log T + (33 / 25) / T =
        Real.log T * (1 + (33 / 25) / (T * Real.log T)) := by
      field_simp
    rw [hf, Real.log_mul hl0.ne' (by positivity)]
    have hh := Real.log_le_sub_one_of_pos
      (by positivity : (0 : ℝ) < 1 + (33 / 25) / (T * Real.log T))
    linarith
  have hA : 0.1361 * Real.log (T + 33 / 25) ≤
      0.1361 * Real.log T + 0.18 / T := by
    calc
      _ ≤ 0.1361 * (Real.log T + (33 / 25) / T) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = 0.1361 * Real.log T + (0.1361 * (33 / 25)) / T := by ring
      _ ≤ _ := by gcongr; norm_num
  have hBc : (0.4423 * (33 / 25)) / (T * Real.log T) ≤ 0.13 / T := by
    rw [div_le_div_iff₀ (mul_pos hT0 hl0) hT0]
    nlinarith [mul_nonneg hT0.le (sub_nonneg.mpr hl.le)]
  have hB : 0.4423 * Real.log (Real.log (T + 33 / 25)) ≤
      0.4423 * Real.log (Real.log T) + 0.13 / T := by
    calc
      _ ≤ 0.4423 * (Real.log (Real.log T) + (33 / 25) / (T * Real.log T)) :=
        mul_le_mul_of_nonneg_left hss (by norm_num)
      _ = 0.4423 * Real.log (Real.log T) +
          (0.4423 * (33 / 25)) / (T * Real.log T) := by ring
      _ ≤ _ := add_le_add le_rfl hBc
  let D : ℝ := (T - 33 / 25) ^ 2 - 4
  have hD : 80 * T ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) hT0.le]
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hV : Real.log ((T - 33 / 25) ^ 2 / D) ≤ 0.05 / T := by
    have hf : (T - 33 / 25) ^ 2 / D = 1 + 4 / D := by
      calc
        _ = (D + 4) / D := by congr 1; dsimp [D]; ring
        _ = _ := by rw [add_div, div_self hD0.ne']
    rw [hf]
    have hh := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 4 / D)
    have hdiv : 4 / D ≤ 0.05 / T := by
      rw [div_le_div_iff₀ hD0 hT0]
      linarith
    linarith
  have hpi2 : (2 : ℝ) / Real.pi ≤ 0.637 := by
    rw [div_le_iff₀ hp]
    linarith [Real.pi_gt_d2]
  have hG0 : (1 : ℝ) / (4 * Real.pi) ≤ 0.08 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_d2]
  have hP : 2 / (Real.pi * T) ≤ 0.637 / T := by
    convert div_le_div_of_nonneg_right hpi2 hT0.le using 1 <;> ring
  have hG : 1 / (4 * Real.pi * T) ≤ 0.08 / T := by
    convert div_le_div_of_nonneg_right hG0 hT0.le using 1 <;> ring
  have hsmall : (1.1 : ℝ) / T ≤ 0.011 := by
    rw [div_le_iff₀ hT0]
    linarith
  have hrec : 0 < 1 / T := by positivity
  change Real.log ((T - 33 / 25) ^ 2 / ((T - 33 / 25) ^ 2 - 4)) ≤ 0.05 / T at hV
  unfold roundedEnvelope rosserR
  simp only [div_eq_mul_inv] at hA hB hV hP hG hsmall hrec ⊢
  linarith only [hA, hB, hV, hP, hG, hsmall, hrec, hl, hll]

end TernaryGoldbach.RSBounds.BacklundFinalScalar
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCircleCount
section
open Complex Real MeasureTheory

namespace TernaryGoldbach.RSBounds.BacklundCircleMajorant

theorem majorant_circleIntegrable (T : ℝ) :
    CircleIntegrable (majorant T) (5 / 4 : ℂ) radius := by
  have hi : IntervalIntegrable
      (fun θ => scalar (heightLog T) (powerLog T) (stripLog T)
        ((5 / 4 : ℝ) + radius * Real.cos θ)) volume 0 Real.pi := by
    have hi' := BacklundAngularAssembly.intervalIntegrable_scalar_arc
      (heightLog T) (powerLog T) (stripLog T)
    unfold BacklundAngularAssembly.arc BacklundAngularAssembly.sigma
      BacklundAngularCoefficients.radius at hi'
    simpa only [radius] using hi'
  unfold majorant
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using circleIntegrable_re_of_upper hi

theorem majorant_average_le (T : ℝ) :
    circleAverage (majorant T) (5 / 4 : ℂ) radius /
        (2 * BacklundAngularCoefficients.q) ≤
      0.1361 / BacklundAngularCoefficients.q +
        BacklundAngularCoefficients.slopeA * powerLog T +
        BacklundAngularCoefficients.slopeB * heightLog T +
        (BacklundAngularCoefficients.beta - BacklundAngularCoefficients.alpha) * stripLog T /
          (2 * Real.pi * BacklundAngularCoefficients.q) := by
  have hi := BacklundAngularAssembly.intervalIntegrable_scalar_arc
    (heightLog T) (powerLog T) (stripLog T)
  unfold BacklundAngularAssembly.arc BacklundAngularAssembly.sigma
    BacklundAngularCoefficients.radius at hi
  have he := circleAverage_re_eq_upper (c := 5 / 4) (r := radius)
    (f := scalar (heightLog T) (powerLog T) (stripLog T)) (by
      simpa only [radius] using hi)
  norm_num only [Complex.ofReal_div, Complex.ofReal_ofNat] at he
  change circleAverage (majorant T) (5 / 4 : ℂ) radius = _ at he
  rw [he]
  have hb := BacklundAngularAssembly.scalar_arc_integral_le
    (heightLog T) (powerLog T) (stripLog T)
  unfold BacklundAngularAssembly.arc BacklundAngularAssembly.sigma
    BacklundAngularCoefficients.radius at hb
  convert hb using 1
  dsimp [radius]
  field_simp [BacklundAngularCoefficients.q_pos.ne', Real.pi_ne_zero]

theorem correction_coefficient_le_one :
    (BacklundAngularCoefficients.beta - BacklundAngularCoefficients.alpha) /
      (2 * Real.pi * BacklundAngularCoefficients.q) ≤ 1 := by
  have hq := BacklundAngularCoefficients.q_bounds.1
  have hα : 0 ≤ BacklundAngularCoefficients.alpha := Real.arccos_nonneg _
  have hβ : BacklundAngularCoefficients.beta ≤ Real.pi := Real.arccos_le_pi _
  have hm := mul_nonneg Real.pi_pos.le
    (show 0 ≤ 2 * BacklundAngularCoefficients.q - 1 by linarith)
  rw [div_le_one (by positivity [BacklundAngularCoefficients.q_pos])]
  nlinarith [Real.pi_pos]

theorem count_le_roundedEnvelope {T : ℝ} (hT : 100 ≤ T)
    (hgood : BacklundCountIdentity.zetaGoodHeight T) :
    |(BacklundCountIdentity.N T : ℝ) - BacklundCountIdentity.mainTerm T| ≤
      BacklundFinalScalar.roundedEnvelope T := by
  have hh := BacklundCountIdentity.count_le_circle_majorant
    (T := T) (R := radius) (B := majorant T) (by linarith) hgood
    (by norm_num [radius]) (by dsimp [radius]; linarith)
    (majorant_circleIntegrable T) (fun z _ => majorant_nonneg hT z)
    (fun _ hz => zeta_plus_le_exp_majorant hT hz)
    (fun _ hz => zeta_minus_le_exp_majorant hT hz)
  have hq : Real.log (radius / (3 / 4)) = BacklundAngularCoefficients.q := by
    unfold radius BacklundAngularCoefficients.q
    norm_num
  rw [hq, add_div] at hh
  have hmean := majorant_average_le T
  have hp : powerLog T = Real.log (T + radius) - Real.log (2 * Real.pi) := by
    unfold powerLog
    rw [Real.log_div (by dsimp [radius]; linarith) (by positivity)]
  have hraw : |(BacklundCountIdentity.N T : ℝ) - BacklundCountIdentity.mainTerm T| ≤
      BacklundAngularCoefficients.slopeA * Real.log (T + radius) +
      BacklundAngularCoefficients.slopeB * heightLog T +
      BacklundAngularCoefficients.intercept 0.1361 +
      (BacklundAngularCoefficients.beta - BacklundAngularCoefficients.alpha) * stripLog T /
        (2 * Real.pi * BacklundAngularCoefficients.q) +
      2 / (Real.pi * T) + 1 / (4 * Real.pi * T) := by
    rw [hp] at hmean
    unfold BacklundAngularCoefficients.intercept
    linarith
  have hA := mul_le_mul_of_nonneg_right BacklundAngularCoefficients.slopeA_bounds.2
    (log_height_pos hT).le
  have hB := mul_le_mul_of_nonneg_right BacklundAngularCoefficients.slopeB_le
    (heightLog_nonneg hT)
  have hK := BacklundAngularCoefficients.intercept_le_strong
  have hV := mul_le_mul_of_nonneg_right correction_coefficient_le_one (stripLog_nonneg hT)
  have hVe : ((BacklundAngularCoefficients.beta - BacklundAngularCoefficients.alpha) /
      (2 * Real.pi * BacklundAngularCoefficients.q)) * stripLog T =
      (BacklundAngularCoefficients.beta - BacklundAngularCoefficients.alpha) * stripLog T /
        (2 * Real.pi * BacklundAngularCoefficients.q) := by ring
  rw [hVe, one_mul] at hV
  change _ ≤ 0.1361 * Real.log (T + radius) + 0.4423 * heightLog T + 1.5803 +
    stripLog T + 2 / (Real.pi * T) + 1 / (4 * Real.pi * T)
  linarith

end TernaryGoldbach.RSBounds.BacklundCircleMajorant
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCountEndpoint
section
open Complex MeasureTheory Set Filter
open scoped Real Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundCountIdentity

noncomputable def closedPositiveZeros (T : ℝ) : Finset ℂ :=
  (positiveZeros (T + 1)).filter (fun ρ => ρ.im ≤ T)

noncomputable def N_le (T : ℝ) : ℕ :=
  ∑ ρ ∈ closedPositiveZeros T, (analyticOrderAt riemannZeta ρ).toNat

theorem mem_closedPositiveZeros_iff {T : ℝ} (hT : 0 < T) {ρ : ℂ} :
    ρ ∈ closedPositiveZeros T ↔ riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T := by
  rw [closedPositiveZeros, Finset.mem_filter, mem_positiveZeros_iff_zeta (by linarith)]
  constructor
  · rintro ⟨⟨hz, h0, _⟩, hT⟩
    exact ⟨hz, h0, hT⟩
  · rintro ⟨hz, h0, hT⟩
    exact ⟨⟨hz, h0, by linarith⟩, hT⟩

private theorem finite_right_gap (S : Finset ℂ) (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ρ ∈ S, T < ρ.im → T + δ ≤ ρ.im := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, le_rfl, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨δ, hδ0, hδ1, hgap⟩ := ih
    by_cases haT : T < a.im
    · refine ⟨min δ ((a.im - T) / 2), lt_min hδ0 (by linarith),
        (min_le_left _ _).trans hδ1, ?_⟩
      intro ρ hρ hρT
      rcases Finset.mem_insert.mp hρ with rfl | hρ
      · linarith [min_le_right δ ((ρ.im - T) / 2)]
      · exact (add_le_add le_rfl (min_le_left _ _)).trans (hgap ρ hρ hρT)
    · refine ⟨δ, hδ0, hδ1, ?_⟩
      intro ρ hρ hρT
      rcases Finset.mem_insert.mp hρ with rfl | hρ
      · exact (haT hρT).elim
      · exact hgap ρ hρ hρT

theorem exists_right_interval_good_count {T : ℝ} (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ S ∈ Ioo T (T + δ),
      zetaGoodHeight S ∧ N S = N_le T := by
  obtain ⟨δ, hδ0, hδ1, hgap⟩ := finite_right_gap (positiveZeros (T + 1)) T
  refine ⟨δ, hδ0, hδ1, ?_⟩
  intro S hS
  have hS0 : 0 < S := hT.trans hS.1
  have hS1 : S < T + 1 := lt_of_lt_of_le hS.2 (by linarith)
  have hg : zetaGoodHeight S := by
    intro ρ hz he
    have hρ : ρ ∈ positiveZeros (T + 1) :=
      (mem_positiveZeros_iff_zeta (by linarith)).mpr ⟨hz, by simpa [he] using hS0,
        by simpa [he] using hS1⟩
    have hh := hgap ρ hρ (by simpa [he] using hS.1)
    rw [he] at hh
    linarith [hS.2]
  refine ⟨hg, ?_⟩
  have hsets : positiveZeros S = closedPositiveZeros T := by
    apply Finset.ext
    intro ρ
    rw [mem_positiveZeros_iff_zeta hS0, mem_closedPositiveZeros_iff hT]
    constructor
    · rintro ⟨hz, h0, hρS⟩
      refine ⟨hz, h0, ?_⟩
      by_contra h
      have hTρ : T < ρ.im := lt_of_not_ge h
      have hρ : ρ ∈ positiveZeros (T + 1) :=
        (mem_positiveZeros_iff_zeta (by linarith)).mpr ⟨hz, h0, hρS.trans hS1⟩
      linarith [hgap ρ hρ hTρ, hS.2]
    · rintro ⟨hz, h0, hρT⟩
      exact ⟨hz, h0, hρT.trans_lt hS.1⟩
  rw [N_eq_sum_zetaMultiplicity hS0, hsets]
  rfl

theorem closed_count_abs_le_of_good_height_bound {T : ℝ} (hT : 0 < T)
    {M B : ℝ → ℝ} (hM : ContinuousAt M T) (hB : ContinuousAt B T)
    (hbound : ∀ S : ℝ, T < S → zetaGoodHeight S → |(N S : ℝ) - M S| ≤ B S) :
    |(N_le T : ℝ) - M T| ≤ B T := by
  obtain ⟨δ, hδ0, hδ1, hloc⟩ := exists_right_interval_good_count hT
  let S : ℕ → ℝ := fun n => T + (δ / 2) * (1 / ((n : ℝ) + 1))
  have hSmem (n : ℕ) : S n ∈ Ioo T (T + δ) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hrec : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr hn1
    have hp : 0 < (δ / 2) * (1 / ((n : ℝ) + 1)) := by positivity
    have hq := mul_le_mul_of_nonneg_left hrec (show 0 ≤ δ / 2 by positivity)
    dsimp [S]
    constructor <;> nlinarith
  have hlim : Tendsto S atTop (𝓝 T) := by
    have hh : Tendsto (fun n : ℕ => T + (δ / 2) * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (T + (δ / 2) * 0)) := tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 2))
    simpa [S] using hh
  have hb : ∀ n : ℕ, |(N_le T : ℝ) - M (S n)| ≤ B (S n) := by
    intro n
    have hl := hloc (S n) (hSmem n)
    rw [← hl.2]
    exact hbound (S n) (hSmem n).1 hl.1
  exact le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.sub (hM.tendsto.comp hlim)).abs)
    (hB.tendsto.comp hlim) (Eventually.of_forall hb)

theorem closed_count_abs_lt_of_good_height_bound {T : ℝ} (hT : 0 < T)
    {M B : ℝ → ℝ} {C : ℝ} (hM : ContinuousAt M T) (hB : ContinuousAt B T)
    (hbound : ∀ S : ℝ, T < S → zetaGoodHeight S → |(N S : ℝ) - M S| ≤ B S)
    (hgap : B T < C) : |(N_le T : ℝ) - M T| < C :=
  (closed_count_abs_le_of_good_height_bound hT hM hB hbound).trans_lt hgap

end TernaryGoldbach.RSBounds.BacklundCountIdentity
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.RosserCountDefinition
section
open Complex Real MeasureTheory

namespace TernaryGoldbach.RSBounds.Rosser1941
open BacklundCountIdentity

noncomputable def positiveZeroCount (T : ℝ) : ℝ := by
  classical
  exact ∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0

lemma positiveZeroCount_eq {T : ℝ} (hT : 0 < T) :
    positiveZeroCount T = (N_le T : ℝ) := by
  classical
  have hs : ∀ ρ ∉ closedPositiveZeros T,
      (if 0 < ρ.im ∧ ρ.im ≤ T then
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) = 0 := by
    intro ρ hρ
    by_cases hi : 0 < ρ.im ∧ ρ.im ≤ T
    · have hz : riemannZeta ρ ≠ 0 := by
        intro hz
        exact hρ ((mem_closedPositiveZeros_iff hT).mpr ⟨hz, hi.1, hi.2⟩)
      rw [if_pos hi, analyticOrderAt_eq_zero.mpr (Or.inr hz)]
      simp
    · simp [hi]
  unfold positiveZeroCount
  rw [tsum_eq_sum hs]
  unfold N_le
  push_cast
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hi := (mem_closedPositiveZeros_iff hT).mp hρ
  simp only [if_pos (show 0 < ρ.im ∧ ρ.im ≤ T from ⟨hi.2.1, hi.2.2⟩)]

end TernaryGoldbach.RSBounds.Rosser1941
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundHighCount
section
open Complex Real MeasureTheory

namespace TernaryGoldbach.RSBounds.BacklundCountIdentity

lemma continuous_roundedEnvelope {T : ℝ} (hT : 100 ≤ T) :
    ContinuousAt BacklundFinalScalar.roundedEnvelope T := by
  have hT0 : 0 < T := by linarith
  have hTr : 0 < T - 33 / 25 := by linarith
  have hD : 0 < (T - 33 / 25) ^ 2 - 4 := by nlinarith
  have hL : 0 < Real.log (T + 33 / 25) := Real.log_pos (by linarith)
  unfold BacklundFinalScalar.roundedEnvelope
  fun_prop (disch := positivity)

theorem rosser_bound_high {T : ℝ} (hT : 100 ≤ T) :
    |(N_le T : ℝ) - mainTerm T| < rosserR 1.588 T := by
  have hT0 : 0 < T := by linarith
  apply closed_count_abs_lt_of_good_height_bound hT0
    (M := mainTerm) (B := BacklundFinalScalar.roundedEnvelope)
  · change ContinuousAt rosserF T
    exact (hasDerivAt_rosserF hT0).continuousAt
  · exact continuous_roundedEnvelope hT
  · intro S hTS hg
    exact BacklundCircleMajorant.count_le_roundedEnvelope (hT.trans hTS.le) hg
  · exact BacklundFinalScalar.roundedEnvelope_lt_rosser hT

end TernaryGoldbach.RSBounds.BacklundCountIdentity

namespace TernaryGoldbach.RSBounds.Rosser1941

theorem zero_count_bounds_high (T : ℝ) (hT : 100 ≤ T) :
    |positiveZeroCount T -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 := by
  rw [positiveZeroCount_eq (by linarith)]
  exact BacklundCountIdentity.rosser_bound_high hT

end TernaryGoldbach.RSBounds.Rosser1941
end


end Conjectures.Goldbach.GmDirichletZeroCountAux
