import Conjectures.Goldbach.F8Direct.GmZcGroup10

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace DirichletCountIdentity
open TernaryGoldbach.Explicit

noncomputable def dirHArg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T a σ : ℝ) : ℝ :=
  (Complex.log (DirichletCharacter.LFunction χ ((a : ℂ) + T * I))).im +
    ∫ x in a..σ, (logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + T * I)).im

noncomputable def dirHReInt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T a σ : ℝ) : ℝ :=
  Real.log ‖DirichletCharacter.LFunction χ ((a : ℂ) + T * I)‖ +
    ∫ x in a..σ, (logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + T * I)).re

lemma continuous_logDeriv_dir_horiz {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) {T : ℝ} (hT : 0 < T) (hgood : dirGoodHeight χ T) :
    Continuous fun σ : ℝ => logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T * I) := by
  have hL_ana : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) Set.univ := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt z
  refine Continuous.div ?_ ?_ (LFunction_horizontal_ne_zero hχ hχ1 hT hgood)
  · exact (hL_ana.deriv.continuousOn.comp_continuous
      (Complex.continuous_ofReal.add continuous_const) fun _ => Set.mem_univ _)
  · exact (DirichletCharacter.differentiable_LFunction hχ1).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)

lemma dirHArg_continuous {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) {T : ℝ} (hT : 0 < T) (hgood : dirGoodHeight χ T) (a : ℝ) :
    Continuous (dirHArg χ T a) :=
  continuous_const.add
    (intervalIntegral.continuous_primitive
      (fun u v => (Complex.continuous_im.comp (continuous_logDeriv_dir_horiz hχ hχ1 hT hgood)).intervalIntegrable u v) a)

lemma dirHArg_sub_eq_integral {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) {T : ℝ} (hT : 0 < T) (hgood : dirGoodHeight χ T) (a u v : ℝ) :
    dirHArg χ T a u - dirHArg χ T a v =
      ∫ x in v..u, (logDeriv (DirichletCharacter.LFunction χ) ((x : ℂ) + T * I)).im := by
  unfold dirHArg
  have hc : Continuous (fun σ : ℝ => (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T * I)).im) :=
    Complex.continuous_im.comp (continuous_logDeriv_dir_horiz hχ hχ1 hT hgood)
  rw [add_sub_add_left_eq_sub, sub_eq_iff_eq_add, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a v) (hc.intervalIntegrable v u)]

set_option maxHeartbeats 800000 in
lemma dir_eq_norm_mul_cis {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) {T : ℝ} (hT : 0 < T) (hgood : dirGoodHeight χ T) (a σ : ℝ) :
    DirichletCharacter.LFunction χ ((σ : ℂ) + T * I) =
      (‖DirichletCharacter.LFunction χ ((σ : ℂ) + T * I)‖ : ℂ) *
        Complex.exp (I * (dirHArg χ T a σ : ℂ)) := by
  let L := DirichletCharacter.LFunction χ
  let ψ : ℝ → ℂ := fun x => (dirHReInt χ T a x : ℂ) + I * (dirHArg χ T a x : ℂ)
  let G : ℝ → ℂ := fun x => L ((x : ℂ) + T * I) * Complex.exp (-ψ x)
  have hc := continuous_logDeriv_dir_horiz hχ hχ1 hT hgood
  have hc_re : Continuous fun x : ℝ => (logDeriv L ((x : ℂ) + T * I)).re :=
    Complex.continuous_re.comp hc
  have hc_im : Continuous fun x : ℝ => (logDeriv L ((x : ℂ) + T * I)).im :=
    Complex.continuous_im.comp hc
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (logDeriv L ((x : ℂ) + T * I)) x := by
    intro x
    have hre : HasDerivAt (dirHReInt χ T a) ((logDeriv L ((x : ℂ) + T * I)).re) x := by
      unfold dirHReInt
      exact ((hasDerivAt_const x (Real.log ‖L ((a : ℂ) + T * I)‖)).add
        (intervalIntegral.integral_hasDerivAt_right
          (hc_re.intervalIntegrable a x) hc_re.stronglyMeasurable.stronglyMeasurableAtFilter
          hc_re.continuousAt)).congr_deriv (zero_add _)
    have him : HasDerivAt (dirHArg χ T a) ((logDeriv L ((x : ℂ) + T * I)).im) x := by
      unfold dirHArg
      exact ((hasDerivAt_const x (Complex.log (L ((a : ℂ) + T * I))).im).add
        (intervalIntegral.integral_hasDerivAt_right
          (hc_im.intervalIntegrable a x) hc_im.stronglyMeasurable.stronglyMeasurableAtFilter
          hc_im.continuousAt)).congr_deriv (zero_add _)
    have h := hre.ofReal_comp.add ((him.ofReal_comp).const_mul I)
    refine h.congr_deriv ?_
    apply Complex.ext <;> simp
  have hG_deriv : ∀ x : ℝ, HasDerivAt G 0 x := by
    intro x
    have hL_hd : HasDerivAt (fun t : ℝ => L ((t : ℂ) + T * I))
        (deriv L ((x : ℂ) + T * I) * 1) x := by
      have hd := ((DirichletCharacter.differentiable_LFunction hχ1) ((x : ℂ) + T * I)).hasDerivAt
      exact hd.comp x ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const (T * I))
    have hE_hd : HasDerivAt (fun t : ℝ => Complex.exp (-ψ t))
        (Complex.exp (-ψ x) * -(logDeriv L ((x : ℂ) + T * I))) x :=
      ((hψ_deriv x).neg).cexp
    refine (hL_hd.mul hE_hd).congr_deriv ?_
    rw [logDeriv_apply]
    have hnz : L ((x : ℂ) + T * I) ≠ 0 := LFunction_horizontal_ne_zero hχ hχ1 hT hgood x
    field_simp [hnz]
    ring
  have hG_const : G σ = G a :=
    is_const_of_deriv_eq_zero (fun x => (hG_deriv x).differentiableAt)
      (fun x => (hG_deriv x).deriv) σ a
  have hGa : G a = 1 := by
    have hLa : L ((a : ℂ) + T * I) ≠ 0 := LFunction_horizontal_ne_zero hχ hχ1 hT hgood a
    dsimp [G, ψ, dirHReInt, dirHArg]
    rw [intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero, add_zero]
    have hlog : Complex.log (L ((a : ℂ) + T * I)) =
        (Real.log ‖L ((a : ℂ) + T * I)‖ : ℂ) +
          I * ((Complex.log (L ((a : ℂ) + T * I))).im : ℂ) := by
      rw [← Complex.log_re, mul_comm I _, ← Complex.re_add_im (Complex.log _)]
      simp [Complex.log_im]
    rw [← hlog, Complex.exp_neg, Complex.exp_log hLa, mul_inv_cancel₀ hLa]
  have hGσ : L ((σ : ℂ) + T * I) = Complex.exp (ψ σ) := by
    have := hG_const.trans hGa
    dsimp [G] at this
    rw [Complex.exp_neg] at this
    exact eq_of_mul_inv_eq_one this
  have hnorm : ‖L ((σ : ℂ) + T * I)‖ = Real.exp (dirHReInt χ T a σ) := by
    rw [hGσ, Complex.norm_exp]
    simp [ψ]
  change L ((σ : ℂ) + T * I) = (‖L ((σ : ℂ) + T * I)‖ : ℂ) *
    Complex.exp (I * (dirHArg χ T a σ : ℂ))
  rw [hnorm, hGσ, show ψ σ = (dirHReInt χ T a σ : ℂ) + I * (dirHArg χ T a σ : ℂ) from rfl,
    Complex.exp_add, Complex.ofReal_exp]

lemma powerAverage_dir_eq_zero_of_cos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) {T : ℝ} (hT : 0 < T) (hgood : dirGoodHeight χ T)
    (a x : ℝ) (n : ℕ) (hcos : Real.cos ((n : ℝ) * dirHArg χ T a x) = 0) :
    TernaryGoldbach.RSBounds.BacklundJensen.powerAverage
      (fun z : ℂ => DirichletCharacter.LFunction χ (z + T * I))
      (fun z : ℂ => DirichletCharacter.LFunction χ⁻¹ (z - T * I)) n (x : ℂ) = 0 := by
  have hχ1' : χ⁻¹ ≠ 1 := fun h => hχ1 (by simpa using congrArg Inv.inv h)
  have hf := dir_eq_norm_mul_cis hχ hχ1 hT hgood a x
  have hg : DirichletCharacter.LFunction χ⁻¹ ((x : ℂ) - T * I) =
      (‖DirichletCharacter.LFunction χ ((x : ℂ) + T * I)‖ : ℂ) *
        Complex.exp (-I * (dirHArg χ T a x : ℂ)) := by
    have hc : (x : ℂ) - T * I = conj ((x : ℂ) + T * I) := by apply Complex.ext <;> simp
    rw [hc, DirichletBasics.LFunction_conj χ⁻¹ hχ1' ((x : ℂ) + T * I), inv_inv, hf, map_mul,
      Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_I]
  unfold TernaryGoldbach.RSBounds.BacklundJensen.powerAverage
  dsimp
  rw [hf, hg, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← mul_add,
    show (n : ℂ) * (I * (dirHArg χ T a x : ℂ)) = ((n * dirHArg χ T a x : ℝ) : ℂ) * I by push_cast; ring,
    show (n : ℂ) * (-I * (dirHArg χ T a x : ℂ)) = ((-(n * dirHArg χ T a x) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, hcos]
  simp

theorem horizontal_argument_bound_dir {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T R : ℝ} {B : ℂ → ℝ}
    (hT : 2 ≤ T) (hgood : dirGoodHeight χ T) (hR : 3 / 4 < R)
    (hB : CircleIntegrable B (5 / 4 : ℂ) R)
    (hB0 : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) R, 0 ≤ B z)
    (hfb : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) R,
      ‖DirichletCharacter.LFunction χ (z + T * I)‖ ≤ Real.exp (B z))
    (hgb : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) R,
      ‖DirichletCharacter.LFunction χ⁻¹ (z - T * I)‖ ≤ Real.exp (B z)) :
    |∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
      (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T * I)).im| / Real.pi ≤
      (circleAverage B (5 / 4 : ℂ) R -
        Real.log ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + T * I)‖) /
          (2 * Real.log (R / (3 / 4))) + 2 / (Real.pi * T) := by
  have hχ1 : χ ≠ 1 := DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hχ1' : χ⁻¹ ≠ 1 := fun h => hχ1 (by simpa using congrArg Inv.inv h)
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hf_ana : AnalyticOnNhd ℂ (fun z : ℂ => DirichletCharacter.LFunction χ (z + T * I))
      (Metric.closedBall (5 / 4 : ℂ) R) := fun z _ =>
    ((DirichletCharacter.differentiable_LFunction hχ1).analyticAt _).comp
      (analyticAt_id.add analyticAt_const)
  have hg_ana : AnalyticOnNhd ℂ (fun z : ℂ => DirichletCharacter.LFunction χ⁻¹ (z - T * I))
      (Metric.closedBall (5 / 4 : ℂ) R) := fun z _ =>
    ((DirichletCharacter.differentiable_LFunction hχ1').analyticAt _).comp
      (analyticAt_id.sub analyticAt_const)
  have hdelta : ∀ δ : ℝ, 0 < δ → δ ≤ 3 / 4 →
      |(dirHArg χ T (5 / 4) (1 / 2 + δ) - dirHArg χ T (5 / 4) (1 / 2)) -
        (dirHArg χ T (5 / 4) (1 / 2) - dirHArg χ T (5 / 4) (1 / 2 - δ))| ≤ 4 / T := by
    intro δ hδ0 hδ1
    rw [dirHArg_sub_eq_integral hχ hχ1 hT0 hgood (5 / 4) (1 / 2 + δ) (1 / 2),
      dirHArg_sub_eq_integral hχ hχ1 hT0 hgood (5 / 4) (1 / 2) (1 / 2 - δ)]
    let f : ℝ → ℝ := fun σ => (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T * I)).im
    have hc : Continuous f := Complex.continuous_im.comp (continuous_logDeriv_dir_horiz hχ hχ1 hT0 hgood)
    have hsub_int : (∫ σ in (1 / 2 - δ : ℝ)..(1 / 2 : ℝ), f σ) =
        ∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), f (1 - σ) := by
      have h := intervalIntegral.integral_comp_sub_left f (a := (1 / 2 : ℝ)) (b := (1 / 2 + δ)) 1
      rw [show (1 : ℝ) - (1 / 2 + δ) = 1 / 2 - δ by ring,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at h
      exact h.symm
    change |(∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), f σ) - ∫ σ in (1 / 2 - δ : ℝ)..(1 / 2 : ℝ), f σ| ≤ 4 / T
    have hc2 : Continuous (fun σ : ℝ => f (1 - σ)) := hc.comp (continuous_const.sub continuous_id)
    rw [hsub_int, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _)]
    have hpt_diff : ∀ σ : ℝ,
        f σ - f (1 - σ) =
        (logDeriv (DirichletCharacter.gammaFactor χ) (((1 - σ : ℝ) : ℂ) + T * I)).im -
        (logDeriv (DirichletCharacter.gammaFactor χ) ((σ : ℂ) + T * I)).im := by
      intro σ
      have him1 : ((σ : ℂ) + T * I).im ≠ 0 := by simp [hT0.ne']
      have him2 : (((1 - σ : ℝ) : ℂ) + T * I).im ≠ 0 := by simp [hT0.ne']
      have hL1 := LFunction_horizontal_ne_zero hχ hχ1 hT0 hgood σ
      have hL2 := LFunction_horizontal_ne_zero hχ hχ1 hT0 hgood (1 - σ)
      have hc1 : 1 - (((1 - σ : ℝ) : ℂ) + T * I) = conj ((σ : ℂ) + T * I) := by
        apply Complex.ext <;> simp
      have hΛnz : DirichletCharacter.completedLFunction χ ((σ : ℂ) + T * I) ≠ 0 := by
        have hs0 : (σ : ℂ) + T * I ≠ 0 := fun h => him1 (by rw [h]; simp)
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inl hs0)] at hL1
        exact left_ne_zero_of_mul hL1
      have hΛnz' : DirichletCharacter.completedLFunction χ⁻¹ (1 - (((1 - σ : ℝ) : ℂ) + T * I)) ≠ 0 := by
        rw [hc1, DirichletBasics.completedLFunction_conj χ⁻¹ hχ1' ((σ : ℂ) + T * I), inv_inv]
        exact (map_ne_zero _).mpr hΛnz
      have hfe := logDeriv_completedLFunction_one_sub hχ hχ1 hΛnz'
      rw [hc1, logDeriv_completedLFunction_conj χ⁻¹ hχ1' ((σ : ℂ) + T * I), inv_inv] at hfe
      have him_eq : (logDeriv (DirichletCharacter.completedLFunction χ) (((1 - σ : ℝ) : ℂ) + T * I)).im =
          (logDeriv (DirichletCharacter.completedLFunction χ) ((σ : ℂ) + T * I)).im := by
        rw [hfe]
        simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.conj_im]
        ring
      rw [logDeriv_completed_eq_add_of_re_pos_or_im_ne_zero χ hχ1 (.inr him1) hL1,
        logDeriv_completed_eq_add_of_re_pos_or_im_ne_zero χ hχ1 (.inr him2) hL2,
        Complex.add_im, Complex.add_im] at him_eq
      dsimp [f]
      linarith
    have hcongr_diff : (∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), f σ - f (1 - σ)) =
        ∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ),
          ((logDeriv (DirichletCharacter.gammaFactor χ) (((1 - σ : ℝ) : ℂ) + T * I)).im -
          (logDeriv (DirichletCharacter.gammaFactor χ) ((σ : ℂ) + T * I)).im) :=
      intervalIntegral.integral_congr fun σ _ => hpt_diff σ
    rw [hcongr_diff]
    by_cases hev : χ.Even
    · have hgam_eq : ∀ σ : ℝ,
          (logDeriv (DirichletCharacter.gammaFactor χ) (((1 - σ : ℝ) : ℂ) + T * I)).im -
          (logDeriv (DirichletCharacter.gammaFactor χ) ((σ : ℂ) + T * I)).im =
          TernaryGoldbach.RSBounds.BacklundGammaReflection.gammaReflectionDifference σ T := by
        intro σ
        rw [logDeriv_gammaFactor_of_re_pos_or_im_ne_zero χ (.inr (by simp [hT0.ne'])),
          logDeriv_gammaFactor_of_re_pos_or_im_ne_zero χ (.inr (by simp [hT0.ne']))]
        simp only [hev, ↓reduceIte]
        simp [Complex.add_im, Complex.neg_im, Complex.mul_im,
          TernaryGoldbach.RSBounds.BacklundGammaReflection.gammaReflectionDifference,
          TernaryGoldbach.RSBounds.BacklundGammaReflection.reflectedArg,
          TernaryGoldbach.RSBounds.BacklundGammaReflection.directArg]
        ring
      simp_rw [hgam_eq]
      exact (TernaryGoldbach.RSBounds.BacklundGammaReflection.abs_integral_gammaReflectionDifference_le
        hT1 hδ0.le hδ1).trans (div_le_div_of_nonneg_right (by nlinarith) hT0.le)
    · have hgam_eq : ∀ σ : ℝ,
          (logDeriv (DirichletCharacter.gammaFactor χ) (((1 - σ : ℝ) : ℂ) + T * I)).im -
          (logDeriv (DirichletCharacter.gammaFactor χ) ((σ : ℂ) + T * I)).im =
          (1 / 2) *
            ((Complex.digamma ((((2 - σ : ℝ) : ℂ) + T * I) / 2)).im -
             (Complex.digamma ((((σ + 1 : ℝ) : ℂ) + T * I) / 2)).im) := by
        intro σ
        rw [logDeriv_gammaFactor_of_re_pos_or_im_ne_zero χ (.inr (by simp [hT0.ne'])),
          logDeriv_gammaFactor_of_re_pos_or_im_ne_zero χ (.inr (by simp [hT0.ne']))]
        simp only [hev, ↓reduceIte]
        simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
        have h1 : (((((1 - σ : ℝ) : ℂ) + T * I) + 1) / 2) = (((2 - σ : ℝ) : ℂ) + T * I) / 2 := by
          congr 1; push_cast; ring
        have h2 : ((((σ : ℂ) + T * I) + 1) / 2) = (((σ + 1 : ℝ) : ℂ) + T * I) / 2 := by
          congr 1; push_cast; ring
        rw [h1, h2]
        ring
      simp_rw [hgam_eq]
      exact DirichletGammaPhaseOdd.abs_integral_oddGammaReflectionDifference_le hT1 hδ0.le hδ1
  have h := TernaryGoldbach.RSBounds.BacklundPairedPower.argument_bound
    (f := fun z => DirichletCharacter.LFunction χ (z + T * I))
    (g := fun z => DirichletCharacter.LFunction χ⁻¹ (z - T * I))
    (θ := dirHArg χ T (5 / 4)) (E := 4 / T) hR (by positivity) hf_ana hg_ana
    (by simpa using LFunction_horizontal_ne_zero hχ hχ1 hT0 hgood (5 / 4))
    (by
      have hc : (5 / 4 : ℂ) - T * I = conj ((5 / 4 : ℂ) + T * I) := by
        rw [map_add, map_mul, Complex.conj_I, map_div₀, map_ofNat, map_ofNat, Complex.conj_ofReal]
        ring
      rw [hc, DirichletBasics.LFunction_conj χ⁻¹ hχ1' ((5 / 4 : ℂ) + T * I), inv_inv])
    hB hB0 hfb hgb
    (dirHArg_continuous hχ hχ1 hT0 hgood (5 / 4)).continuousOn
    (fun n x _ hcos => powerAverage_dir_eq_zero_of_cos hχ hχ1 hT0 hgood (5 / 4) x n hcos)
    hdelta
  rw [dirHArg_sub_eq_integral hχ hχ1 hT0 hgood (5 / 4) (5 / 4) (1 / 2)] at h
  convert h using 1 <;> ring


end DirichletCountIdentity
end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace DirichletCircleMajorant
open TernaryGoldbach.RSBounds.BacklundLowScalar
open TernaryGoldbach.RSBounds.SmallTotientProduct

private lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0))
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x)
    (h0 : 0 ≤ f 0) (hf' : ∀ x : ℝ, 0 < x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf
      (fun y hy => (hd y (by simpa [interior_Ici] using hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy0 : 0 < y := by simpa [interior_Ici] using hy
        rw [(hd y hy0).deriv]
        exact hf' y hy0)
  exact h0.trans (hm (by simp) hx hx)

lemma cos_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    nonneg_of_hasDerivAt (f := fun u : ℝ => u - Real.sin u) (f' := fun u : ℝ => 1 - Real.cos u)
      (by fun_prop) (fun u _ => (hasDerivAt_id u).sub (Real.hasDerivAt_sin u))
      (by norm_num) (fun u _ => sub_nonneg.mpr (Real.cos_le_one u)) ht
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_hasDerivAt (f := fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2))
      (f' := fun u : ℝ => u - Real.sin u) (by fun_prop)
      (fun u _ => ((Real.hasDerivAt_cos u).sub ((hasDerivAt_const u (1 : ℝ)).sub
        ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv (by push_cast; ring))
      (by norm_num) (fun u hu => h1 u hu.le) ht
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_hasDerivAt (f := fun u : ℝ => Real.sin u - (u - u ^ 3 / 6))
      (f' := fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (by fun_prop)
      (fun u _ => ((Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub
        ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv (by push_cast; ring))
      (by norm_num) (fun u hu => h2 u hu.le) ht
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht =>
    nonneg_of_hasDerivAt (f := fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (f' := fun u : ℝ => Real.sin u - (u - u ^ 3 / 6)) (by fun_prop)
      (fun u _ => ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)).congr_deriv
          (by push_cast; ring))
      (by norm_num) (fun u hu => h3 u hu.le) ht
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht =>
    nonneg_of_hasDerivAt (f := fun u : ℝ => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
      (f' := fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (by fun_prop)
      (fun u _ => ((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)).congr_deriv
          (by push_cast; ring))
      (by norm_num) (fun u hu => h4 u hu.le) ht
  have h6 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
    fun t ht =>
    nonneg_of_hasDerivAt (f := fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
      (f' := fun u : ℝ => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) (by fun_prop)
      (fun u _ => ((Real.hasDerivAt_cos u).sub ((((hasDerivAt_const u (1 : ℝ)).sub
        ((hasDerivAt_pow 2 u).div_const 2)).add ((hasDerivAt_pow 4 u).div_const 24)).sub
        ((hasDerivAt_pow 6 u).div_const 720))).congr_deriv (by push_cast; ring))
      (by norm_num) (fun u hu => h5 u hu.le) ht
  have h7 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := fun t ht =>
    nonneg_of_hasDerivAt (f := fun u : ℝ => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040))
      (f' := fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)) (by fun_prop)
      (fun u _ => ((Real.hasDerivAt_sin u).sub ((((hasDerivAt_id u).sub
        ((hasDerivAt_pow 3 u).div_const 6)).add ((hasDerivAt_pow 5 u).div_const 120)).sub
        ((hasDerivAt_pow 7 u).div_const 5040))).congr_deriv (by push_cast; ring))
      (by norm_num) (fun u hu => h6 u hu.le) ht
  have h8 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t := fun t ht =>
    nonneg_of_hasDerivAt
      (f := fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u)
      (f' := fun u : ℝ => Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)) (by fun_prop)
      (fun u _ => (((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720)).add
        ((hasDerivAt_pow 8 u).div_const 40320)).sub (Real.hasDerivAt_cos u) |>.congr_deriv
          (by push_cast; ring))
      (by norm_num) (fun u hu => h7 u hu.le) ht
  exact ⟨sub_nonneg.mp (h6 x hx), sub_nonneg.mp (h8 x hx)⟩

noncomputable def Rdir : ℝ := 8 / 5
noncomputable def sigmaDir (θ : ℝ) : ℝ := 5 / 4 + Rdir * Real.cos θ
noncomputable def a2 : ℝ := Real.arccos (15 / 32)
noncomputable def a65 : ℝ := Real.arccos (-(1 / 32))
noncomputable def a15 : ℝ := Real.arccos (-(29 / 32))

private lemma arccos_bounds_of_cos_bounds {y l u : ℝ}
    (hl0 : 0 ≤ l) (hlπ : l ≤ Real.pi) (hu0 : 0 ≤ u) (huπ : u ≤ Real.pi)
    (hlo : y ≤ Real.cos l) (hhi : Real.cos u ≤ y) :
    l ≤ Real.arccos y ∧ Real.arccos y ≤ u := by
  constructor
  · have h := Real.arccos_le_arccos hlo
    rwa [Real.arccos_cos hl0 hlπ] at h
  · have h := Real.arccos_le_arccos hhi
    rwa [Real.arccos_cos hu0 huπ] at h

lemma a2_bounds : (1.080 : ℝ) ≤ a2 ∧ a2 ≤ 1.086 := by
  have h1 := (cos_taylor_bounds (x := 1.080) (by norm_num)).1
  have h2 := (cos_taylor_bounds (x := 1.086) (by norm_num)).2
  norm_num at h1 h2
  have hlo : (15 / 32 : ℝ) ≤ Real.cos 1.080 := by linarith
  have hhi : Real.cos 1.086 ≤ (15 / 32 : ℝ) := by linarith
  have h := arccos_bounds_of_cos_bounds (by norm_num) (by linarith [Real.pi_gt_three])
    (by norm_num) (by linarith [Real.pi_gt_three]) hlo hhi
  simpa [a2] using h

lemma a65_bounds : Real.pi - 1.542 ≤ a65 ∧ a65 ≤ Real.pi - 1.538 := by
  have h1 := (cos_taylor_bounds (x := 1.538) (by norm_num)).1
  have h2 := (cos_taylor_bounds (x := 1.542) (by norm_num)).2
  norm_num at h1 h2
  have hb := arccos_bounds_of_cos_bounds (by norm_num) (by linarith [Real.pi_gt_three])
    (by norm_num) (by linarith [Real.pi_gt_three])
    (by linarith : (1 / 32 : ℝ) ≤ Real.cos 1.538) (by linarith : Real.cos 1.542 ≤ (1 / 32 : ℝ))
  have heq : a65 = Real.pi - Real.arccos (1 / 32) := by
    unfold a65
    rw [show (-(1 / 32 : ℝ)) = -(1 / 32) from rfl, Real.arccos_neg]
  rw [heq]
  constructor <;> linarith

lemma a15_bounds : Real.pi - 0.438 ≤ a15 ∧ a15 ≤ Real.pi - 0.435 := by
  have h1 := (cos_taylor_bounds (x := 0.435) (by norm_num)).1
  have h2 := (cos_taylor_bounds (x := 0.438) (by norm_num)).2
  norm_num at h1 h2
  have hb := arccos_bounds_of_cos_bounds (by norm_num) (by linarith [Real.pi_gt_three])
    (by norm_num) (by linarith [Real.pi_gt_three])
    (by linarith : (29 / 32 : ℝ) ≤ Real.cos 0.435) (by linarith : Real.cos 0.438 ≤ (29 / 32 : ℝ))
  have heq : a15 = Real.pi - Real.arccos (29 / 32) := by
    unfold a15
    rw [show (-(29 / 32 : ℝ)) = -(29 / 32) from rfl, Real.arccos_neg]
  rw [heq]
  constructor <;> linarith

lemma cos_a2 : Real.cos a2 = 15 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
lemma cos_a65 : Real.cos a65 = -(1 / 32) := Real.cos_arccos (by norm_num) (by norm_num)
lemma cos_a15 : Real.cos a15 = -(29 / 32) := Real.cos_arccos (by norm_num) (by norm_num)

lemma a2_nonneg : 0 ≤ a2 := Real.arccos_nonneg _
lemma a2_le_a65 : a2 ≤ a65 := Real.arccos_le_arccos (by norm_num)
lemma a65_le_a15 : a65 ≤ a15 := Real.arccos_le_arccos (by norm_num)
lemma a15_le_pi : a15 ≤ Real.pi := Real.arccos_le_pi _
lemma a65_le_pi : a65 ≤ Real.pi := a65_le_a15.trans a15_le_pi
lemma a2_le_pi : a2 ≤ Real.pi := a2_le_a65.trans a65_le_pi

lemma sin_a65_bounds : (0.9995 : ℝ) ≤ Real.sin a65 ∧ Real.sin a65 ≤ 0.9996 := by
  have h : Real.sin a65 = Real.sqrt (1 - (-(1 / 32 : ℝ)) ^ 2) := Real.sin_arccos _
  rw [h]
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

lemma sin_a15_bounds : (0.4227 : ℝ) ≤ Real.sin a15 ∧ Real.sin a15 ≤ 0.4228 := by
  have h : Real.sin a15 = Real.sqrt (1 - (-(29 / 32 : ℝ)) ^ 2) := Real.sin_arccos _
  rw [h]
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.sqrt_le_iff]
    norm_num

private lemma log_cert_lt {c : LogCert} (hc : c.Valid) {u : ℚ} (hu : c.upper < u) :
    Real.log (c.ratio : ℝ) < (u : ℝ) :=
  (LogCert.log_bounds hc).2.trans_lt (by exact_mod_cast hu)

lemma log_cert_32_15_lo : (0.7576 : ℝ) ≤ Real.log (32 / 15) := by
  have h := LogCert.log_gt (c := ⟨1, 15, 1⟩) (by decide) (l := (7576 / 10000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at h ⊢
  linarith

lemma log_cert_165_hi : Real.log 1.65 ≤ 0.501 := by
  have h := log_cert_lt (c := ⟨0, 100, 65⟩) (by decide) (u := (501 / 1000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at h ⊢
  exact h.le

lemma log_cert_6_bounds : (1.791 : ℝ) ≤ Real.log 6 ∧ Real.log 6 ≤ 1.792 := by
  have hl := LogCert.log_gt (c := ⟨2, 2, 1⟩) (by decide) (l := (1791 / 1000 : ℚ)) (by decide +kernel)
  have hu := log_cert_lt (c := ⟨2, 2, 1⟩) (by decide) (u := (1792 / 1000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at hl hu ⊢
  exact ⟨hl.le, hu.le⟩

lemma log_cert_1326_bounds : (2.584 : ℝ) ≤ Real.log 13.26 ∧ Real.log 13.26 ≤ 2.585 := by
  have hl := LogCert.log_gt (c := ⟨3, 400, 263⟩) (by decide) (l := (2584 / 1000 : ℚ)) (by decide +kernel)
  have hu := log_cert_lt (c := ⟨3, 400, 263⟩) (by decide) (u := (2585 / 1000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at hl hu ⊢
  exact ⟨hl.le, hu.le⟩

lemma log_cert_1433_bounds : (2.662 : ℝ) ≤ Real.log 14.33 ∧ Real.log 14.33 ≤ 2.663 := by
  have hl := LogCert.log_gt (c := ⟨3, 800, 633⟩) (by decide) (l := (2662 / 1000 : ℚ)) (by decide +kernel)
  have hu := log_cert_lt (c := ⟨3, 800, 633⟩) (by decide) (u := (2663 / 1000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at hl hu ⊢
  exact ⟨hl.le, hu.le⟩

lemma log_cert_15_bounds : (2.708 : ℝ) ≤ Real.log 15 ∧ Real.log 15 ≤ 2.709 := by
  have hl := LogCert.log_gt (c := ⟨3, 8, 7⟩) (by decide) (l := (2708 / 1000 : ℚ)) (by decide +kernel)
  have hu := log_cert_lt (c := ⟨3, 8, 7⟩) (by decide) (u := (2709 / 1000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at hl hu ⊢
  exact ⟨hl.le, hu.le⟩

lemma log_cert_3426_hi : Real.log 3.426 ≤ 1.232 := by
  have hu := log_cert_lt (c := ⟨1, 1000, 713⟩) (by decide) (u := (1232 / 1000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at hu ⊢
  exact hu.le

lemma log_cert_4_lo : (1.386 : ℝ) ≤ Real.log 4 := by
  have hl := LogCert.log_gt (c := ⟨1, 1, 1⟩) (by decide) (l := (1386 / 1000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at hl ⊢
  exact hl.le

lemma log_cert_10_bounds : (2.302 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.303 := by
  have hl := LogCert.log_gt (c := ⟨3, 4, 1⟩) (by decide) (l := (2302 / 1000 : ℚ)) (by decide +kernel)
  have hu := log_cert_lt (c := ⟨3, 4, 1⟩) (by decide) (u := (2303 / 1000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at hl hu ⊢
  exact ⟨hl.le, hu.le⟩

lemma log_cert_12_hi : Real.log 12 ≤ 2.485 := by
  have hu := log_cert_lt (c := ⟨3, 2, 1⟩) (by decide) (u := (2485 / 1000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at hu ⊢
  exact hu.le

lemma log_cert_43_div_2pi_hi : Real.log (4.3 / (2 * Real.pi)) ≤ -0.379 := by
  have h43 := log_cert_lt (c := ⟨2, 40, 3⟩) (by decide) (u := (14587 / 10000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at h43
  rw [show (4.3 : ℝ) = 43 / 10 by norm_num, Real.log_div (by norm_num) (by positivity)]
  linarith [TernaryGoldbach.RSBounds.BacklundAngularCoefficients.log_two_pi_lower]

lemma log_cert_166_div_2pi_hi : Real.log (1.66 / (2 * Real.pi)) ≤ -1.3309 := by
  have h166 := log_cert_lt (c := ⟨0, 100, 66⟩) (by decide) (u := (50685 / 100000 : ℚ)) (by decide +kernel)
  norm_num [LogCert.ratio] at h166
  rw [show (1.66 : ℝ) = 83 / 50 by norm_num, Real.log_div (by norm_num) (by positivity)]
  linarith [TernaryGoldbach.RSBounds.BacklundAngularCoefficients.log_two_pi_lower]


end DirichletCircleMajorant
end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace DirichletCircleMajorant
open TernaryGoldbach.RSBounds.BacklundLowScalar
open TernaryGoldbach.RSBounds.SmallTotientProduct

noncomputable def fourPieceScalar (cStrip P σ : ℝ) : ℝ :=
  if 2 ≤ σ then Real.log 1.65
  else if 6 / 5 ≤ σ then Real.log 6
  else if -(1 / 5) ≤ σ then Real.log cStrip + ((6 / 5 - σ) / 2) * P
  else Real.log 15 + (1 / 2 - σ) * P

lemma fourPieceScalar_nonneg {cStrip P σ : ℝ} (hc : 1 ≤ cStrip) (hP : 0 ≤ P) :
    0 ≤ fourPieceScalar cStrip P σ := by
  unfold fourPieceScalar
  split_ifs with h1 h2 h3
  · exact Real.log_nonneg (by norm_num)
  · exact Real.log_nonneg (by norm_num)
  · have := Real.log_nonneg hc
    nlinarith [show 0 ≤ (6 / 5 - σ) / 2 by linarith]
  · have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 15)
    nlinarith [show 0 ≤ 1 / 2 - σ by linarith]

private lemma fourPiece_sector_values (cStrip P : ℝ) :
    (∀ θ ∈ Set.Ioo 0 a2, fourPieceScalar cStrip P (sigmaDir θ) = Real.log 1.65) ∧
    (∀ θ ∈ Set.Ioo a2 a65, fourPieceScalar cStrip P (sigmaDir θ) = Real.log 6) ∧
    (∀ θ ∈ Set.Ioo a65 a15, fourPieceScalar cStrip P (sigmaDir θ) =
      Real.log cStrip + ((6 / 5 - sigmaDir θ) / 2) * P) ∧
    (∀ θ ∈ Set.Ioo a15 Real.pi, fourPieceScalar cStrip P (sigmaDir θ) =
      Real.log 15 + (1 / 2 - sigmaDir θ) * P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ hθ
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le a2_le_pi hθ.2
    rw [cos_a2] at hcos
    have hs : 2 < sigmaDir θ := by dsimp [sigmaDir, Rdir]; linarith
    simp [fourPieceScalar, hs.le]
  · intro θ hθ
    have hcos1 := Real.cos_lt_cos_of_nonneg_of_le_pi a2_nonneg (hθ.2.le.trans a65_le_pi) hθ.1
    have hcos2 := Real.cos_lt_cos_of_nonneg_of_le_pi (a2_nonneg.trans hθ.1.le) a65_le_pi hθ.2
    rw [cos_a2] at hcos1
    rw [cos_a65] at hcos2
    have h1 : sigmaDir θ < 2 := by dsimp [sigmaDir, Rdir]; linarith
    have h2 : 6 / 5 < sigmaDir θ := by dsimp [sigmaDir, Rdir]; linarith
    simp [fourPieceScalar, not_le.mpr h1, h2.le]
  · intro θ hθ
    have hcos1 := Real.cos_lt_cos_of_nonneg_of_le_pi (a2_nonneg.trans a2_le_a65)
      (hθ.2.le.trans a15_le_pi) hθ.1
    have hcos2 := Real.cos_lt_cos_of_nonneg_of_le_pi ((a2_nonneg.trans a2_le_a65).trans hθ.1.le)
      a15_le_pi hθ.2
    rw [cos_a65] at hcos1
    rw [cos_a15] at hcos2
    have h1 : sigmaDir θ < 6 / 5 := by dsimp [sigmaDir, Rdir]; linarith
    have h2 : sigmaDir θ < 2 := by linarith
    have h3 : -(1 / 5 : ℝ) ≤ sigmaDir θ := by dsimp [sigmaDir, Rdir]; linarith
    simp only [fourPieceScalar, if_neg (not_le.mpr h2), if_neg (not_le.mpr h1), if_pos h3]
  · intro θ hθ
    have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (a2_nonneg.trans (a2_le_a65.trans a65_le_a15))
      hθ.2.le hθ.1
    rw [cos_a15] at hcos
    have h1 : sigmaDir θ < -(1 / 5 : ℝ) := by dsimp [sigmaDir, Rdir]; linarith
    have h2 : sigmaDir θ < 6 / 5 := by linarith
    have h3 : sigmaDir θ < 2 := by linarith
    simp only [fourPieceScalar, if_neg (not_le.mpr h3), if_neg (not_le.mpr h2), if_neg (not_le.mpr h1)]

private lemma fourPiece_sector_integrable (cStrip P : ℝ) :
    IntervalIntegrable (fun θ => fourPieceScalar cStrip P (sigmaDir θ)) volume 0 a2 ∧
    IntervalIntegrable (fun θ => fourPieceScalar cStrip P (sigmaDir θ)) volume a2 a65 ∧
    IntervalIntegrable (fun θ => fourPieceScalar cStrip P (sigmaDir θ)) volume a65 a15 ∧
    IntervalIntegrable (fun θ => fourPieceScalar cStrip P (sigmaDir θ)) volume a15 Real.pi := by
  have hv := fourPiece_sector_values cStrip P
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (intervalIntegrable_const (c := Real.log 1.65)).congr_uIoo
    rw [Set.uIoo_of_le a2_nonneg]
    exact fun θ hθ => (hv.1 θ hθ).symm
  · apply (intervalIntegrable_const (c := Real.log 6)).congr_uIoo
    rw [Set.uIoo_of_le a2_le_a65]
    exact fun θ hθ => (hv.2.1 θ hθ).symm
  · have hc : Continuous (fun θ : ℝ => Real.log cStrip + ((6 / 5 - sigmaDir θ) / 2) * P) := by
      unfold sigmaDir; fun_prop
    apply (hc.intervalIntegrable a65 a15).congr_uIoo
    rw [Set.uIoo_of_le a65_le_a15]
    exact fun θ hθ => (hv.2.2.1 θ hθ).symm
  · have hc : Continuous (fun θ : ℝ => Real.log 15 + (1 / 2 - sigmaDir θ) * P) := by
      unfold sigmaDir; fun_prop
    apply (hc.intervalIntegrable a15 Real.pi).congr_uIoo
    rw [Set.uIoo_of_le a15_le_pi]
    exact fun θ hθ => (hv.2.2.2 θ hθ).symm

lemma fourPiece_intervalIntegrable (cStrip P : ℝ) :
    IntervalIntegrable (fun θ => fourPieceScalar cStrip P (sigmaDir θ)) volume 0 Real.pi := by
  obtain ⟨h1, h2, h3, h4⟩ := fourPiece_sector_integrable cStrip P
  exact ((h1.trans h2).trans h3).trans h4

lemma fourPiece_circleIntegrable (cStrip P : ℝ) :
    CircleIntegrable (fun z : ℂ => fourPieceScalar cStrip P z.re) (5 / 4 : ℂ) Rdir := by
  have hi := fourPiece_intervalIntegrable cStrip P
  unfold sigmaDir at hi
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
    TernaryGoldbach.RSBounds.BacklundCircleMajorant.circleIntegrable_re_of_upper hi

lemma fourPiece_circleAverage_eq (cStrip P : ℝ) :
    circleAverage (fun z : ℂ => fourPieceScalar cStrip P z.re) (5 / 4 : ℂ) Rdir =
      (a2 * Real.log 1.65 + (a65 - a2) * Real.log 6 + (a15 - a65) * Real.log cStrip +
        (Real.pi - a15) * Real.log 15 +
        (P / 2 * (-(1 / 20 : ℝ) * (a15 - a65) - Rdir * (Real.sin a15 - Real.sin a65)) +
          P * (-(3 / 4 : ℝ) * (Real.pi - a15) + Rdir * Real.sin a15))) / Real.pi := by
  have hi := fourPiece_intervalIntegrable cStrip P
  have he := TernaryGoldbach.RSBounds.BacklundCircleMajorant.circleAverage_re_eq_upper
    (c := 5 / 4) (r := Rdir) (f := fourPieceScalar cStrip P) (by
      simpa only [sigmaDir] using hi)
  norm_num only [Complex.ofReal_div, Complex.ofReal_ofNat] at he
  change circleAverage (fun z : ℂ => fourPieceScalar cStrip P z.re) (5 / 4 : ℂ) Rdir = _ at he
  rw [he]
  congr 1
  obtain ⟨h1, h2, h3, h4⟩ := fourPiece_sector_integrable cStrip P
  have hv := fourPiece_sector_values cStrip P
  have he1 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) a2_nonneg hv.1
  have he2 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) a2_le_a65 hv.2.1
  have he3 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) a65_le_a15 hv.2.2.1
  have he4 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) a15_le_pi hv.2.2.2
  change (∫ θ in (0 : ℝ)..Real.pi, fourPieceScalar cStrip P (sigmaDir θ)) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals ((h1.trans h2).trans h3) h4,
    ← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2, he1, he2, he3, he4]
  have i1 : (∫ θ in (0 : ℝ)..a2, Real.log 1.65) = a2 * Real.log 1.65 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have i2 : (∫ θ in a2..a65, Real.log 6) = (a65 - a2) * Real.log 6 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have i3 : (∫ θ in a65..a15, Real.log cStrip + ((6 / 5 - sigmaDir θ) / 2) * P) =
      (a15 - a65) * Real.log cStrip +
        P / 2 * (-(1 / 20 : ℝ) * (a15 - a65) - Rdir * (Real.sin a15 - Real.sin a65)) := by
    have hpt : ∀ θ : ℝ, Real.log cStrip + ((6 / 5 - sigmaDir θ) / 2) * P =
        (Real.log cStrip - P / 40) + (-Rdir * P / 2) * Real.cos θ := fun θ => by
      unfold sigmaDir; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add intervalIntegrable_const
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos,
      smul_eq_mul]
    ring
  have i4 : (∫ θ in a15..Real.pi, Real.log 15 + (1 / 2 - sigmaDir θ) * P) =
      (Real.pi - a15) * Real.log 15 +
        P * (-(3 / 4 : ℝ) * (Real.pi - a15) + Rdir * Real.sin a15) := by
    have hpt : ∀ θ : ℝ, Real.log 15 + (1 / 2 - sigmaDir θ) * P =
        (Real.log 15 - 3 / 4 * P) + (-Rdir * P) * Real.cos θ := fun θ => by
      unfold sigmaDir; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add intervalIntegrable_const
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos,
      Real.sin_pi, smul_eq_mul]
    ring
  rw [i1, i2, i3, i4]
  ring

private lemma fourPiece_slope_num_le :
    -(1 / 20 : ℝ) * (a15 - a65) - Rdir * (Real.sin a15 - Real.sin a65) +
      2 * (-(3 / 4 : ℝ) * (Real.pi - a15) + Rdir * Real.sin a15) ≤ 1.569 := by
  have ha65 := a65_bounds
  have ha15 := a15_bounds
  have hs65 := sin_a65_bounds
  have hs15 := sin_a15_bounds
  unfold Rdir
  linarith

lemma fourPiece_average_dir_le {P : ℝ} (hP : 0 ≤ P) :
    circleAverage (fun z : ℂ => fourPieceScalar 13.26 P z.re) (5 / 4 : ℂ) Rdir /
        Real.log (32 / 15) ≤ 2.3186 + 0.3297 * P := by
  rw [fourPiece_circleAverage_eq]
  have ha2 := a2_bounds
  have ha65 := a65_bounds
  have ha15 := a15_bounds
  have hl1 := log_cert_165_hi
  have hl6 := log_cert_6_bounds
  have hl13 := log_cert_1326_bounds
  have hl15 := log_cert_15_bounds
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi ≤ 3.1416 := by linarith [Real.pi_lt_d4]
  have hC : a2 * Real.log 1.65 + (a65 - a2) * Real.log 6 + (a15 - a65) * Real.log 13.26 +
      (Real.pi - a15) * Real.log 15 ≤ 5.51806 := by
    have hm1 : a2 * (Real.log 1.65 - Real.log 6) ≤ 1.080 * (0.501 - 1.791) := by nlinarith
    have hm2 : a65 * (Real.log 6 - Real.log 13.26) ≤ (3.1415 - 1.542) * (1.792 - 2.584) := by nlinarith
    have hm3 : a15 * (Real.log 13.26 - Real.log 15) ≤ (3.1415 - 0.438) * (2.585 - 2.708) := by nlinarith
    have hm4 : Real.pi * Real.log 15 ≤ 3.1416 * 2.709 := by nlinarith
    nlinarith
  have hS : P / 2 * (-(1 / 20 : ℝ) * (a15 - a65) - Rdir * (Real.sin a15 - Real.sin a65)) +
      P * (-(3 / 4 : ℝ) * (Real.pi - a15) + Rdir * Real.sin a15) ≤ (1.569 / 2) * P := by
    nlinarith [fourPiece_slope_num_le]
  have hq : 0.7576 ≤ Real.log (32 / 15) := log_cert_32_15_lo
  have hden : (3.1415 : ℝ) * 0.7576 ≤ Real.pi * Real.log (32 / 15) := by nlinarith
  rw [div_div, div_le_iff₀ (mul_pos Real.pi_pos (Real.log_pos (by norm_num)))]
  nlinarith

lemma fourPiece_average_zeta_le {P : ℝ} (hP : 0 ≤ P) :
    circleAverage (fun z : ℂ => fourPieceScalar 14.33 P z.re) (5 / 4 : ℂ) Rdir /
        Real.log (32 / 15) ≤ 2.355 + 0.3297 * P := by
  rw [fourPiece_circleAverage_eq]
  have ha2 := a2_bounds
  have ha65 := a65_bounds
  have ha15 := a15_bounds
  have hl1 := log_cert_165_hi
  have hl6 := log_cert_6_bounds
  have hl14 := log_cert_1433_bounds
  have hl15 := log_cert_15_bounds
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi ≤ 3.1416 := by linarith [Real.pi_lt_d4]
  have hC : a2 * Real.log 1.65 + (a65 - a2) * Real.log 6 + (a15 - a65) * Real.log 14.33 +
      (Real.pi - a15) * Real.log 15 ≤ 5.60418 := by
    have hm1 : a2 * (Real.log 1.65 - Real.log 6) ≤ 1.080 * (0.501 - 1.791) := by nlinarith
    have hm2 : a65 * (Real.log 6 - Real.log 14.33) ≤ (3.1415 - 1.542) * (1.792 - 2.662) := by nlinarith
    have hm3 : a15 * (Real.log 14.33 - Real.log 15) ≤ (3.1415 - 0.438) * (2.663 - 2.708) := by nlinarith
    have hm4 : Real.pi * Real.log 15 ≤ 3.1416 * 2.709 := by nlinarith
    nlinarith
  have hS : P / 2 * (-(1 / 20 : ℝ) * (a15 - a65) - Rdir * (Real.sin a15 - Real.sin a65)) +
      P * (-(3 / 4 : ℝ) * (Real.pi - a15) + Rdir * Real.sin a15) ≤ (1.569 / 2) * P := by
    nlinarith [fourPiece_slope_num_le]
  have hq : 0.7576 ≤ Real.log (32 / 15) := log_cert_32_15_lo
  have hden : (3.1415 : ℝ) * 0.7576 ≤ Real.pi * Real.log (32 / 15) := by nlinarith
  rw [div_div, div_le_iff₀ (mul_pos Real.pi_pos (Real.log_pos (by norm_num)))]
  nlinarith


end DirichletCircleMajorant
end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace DirichletCircleMajorant
open TernaryGoldbach.RSBounds.BacklundLowScalar
open TernaryGoldbach.RSBounds.SmallTotientProduct

lemma zeta_norm_le_165_of_two_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 1.65 := by
  have hs1 : 1 < s.re := by linarith
  have hax := TernaryGoldbach.RSBounds.BacklundZetaBoundary.zeta_norm_le_real_axis hs1
  have hsum_le : ‖riemannZeta (s.re : ℂ)‖ ≤ ‖riemannZeta ((2 : ℝ) : ℂ)‖ := by
    rw [TernaryGoldbach.RSBounds.CenterNumerics.norm_zeta_eq_tsum_rpow hs1,
      TernaryGoldbach.RSBounds.CenterNumerics.norm_zeta_eq_tsum_rpow (by norm_num)]
    apply Summable.tsum_le_tsum _ (Real.summable_nat_rpow.mpr (by linarith))
      (Real.summable_nat_rpow.mpr (by norm_num))
    intro n
    rcases n with _ | _ | k
    · simp [Real.zero_rpow (by linarith : -s.re ≠ 0)]
    · simp
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k + 2)) (by linarith)
  have hz := TernaryGoldbach.RSBounds.CenterNumerics.zeta_tail_upper (σ := 2)
    (by norm_num) (N := 10) (by norm_num)
  norm_num [TernaryGoldbach.RSBounds.CenterNumerics.rpowSum] at hz
  rw [Complex.ofReal_ofNat] at hsum_le
  exact hax.trans (hsum_le.trans (by linarith))

lemma zeta_norm_le_6_of_six_fifths_le {s : ℂ} (hs : 6 / 5 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 6 := by
  have hs1 : 1 < s.re := by linarith
  have hax := TernaryGoldbach.RSBounds.BacklundZetaBoundary.zeta_norm_le_real_axis hs1
  have hsum_le : ‖riemannZeta (s.re : ℂ)‖ ≤ ‖riemannZeta ((6 / 5 : ℝ) : ℂ)‖ := by
    rw [TernaryGoldbach.RSBounds.CenterNumerics.norm_zeta_eq_tsum_rpow hs1,
      TernaryGoldbach.RSBounds.CenterNumerics.norm_zeta_eq_tsum_rpow (by norm_num)]
    apply Summable.tsum_le_tsum _ (Real.summable_nat_rpow.mpr (by linarith))
      (Real.summable_nat_rpow.mpr (by norm_num))
    intro n
    rcases n with _ | _ | k
    · simp [Real.zero_rpow (by linarith : -s.re ≠ 0)]
    · simp
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k + 2)) (by linarith)
  have hz := TernaryGoldbach.RSBounds.CenterNumerics.zeta_tail_upper (σ := 6 / 5)
    (by norm_num) (N := 1) (by norm_num)
  norm_num [TernaryGoldbach.RSBounds.CenterNumerics.rpowSum] at hz
  exact hax.trans (hsum_le.trans (by convert hz using 2; norm_num))

lemma sphere_dir_bounds {z : ℂ} (hz : z ∈ Metric.sphere (5 / 4 : ℂ) Rdir) :
    -(7 / 20 : ℝ) ≤ z.re ∧ z.re ≤ 57 / 20 ∧ |z.im| ≤ 8 / 5 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hre : |z.re - 5 / 4| ≤ 8 / 5 := by
    have := Complex.abs_re_le_norm (z - (5 / 4 : ℂ))
    rw [hz] at this
    simpa [Rdir, Complex.sub_re] using this
  have him : |z.im| ≤ 8 / 5 := by
    have := Complex.abs_im_le_norm (z - (5 / 4 : ℂ))
    rw [hz] at this
    simpa [Rdir, Complex.sub_im] using this
  rcases abs_le.mp hre with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith, him⟩

lemma LFunction_sphere_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T)
    {z : ℂ} (hz : z ∈ Metric.sphere (5 / 4 : ℂ) Rdir) {t : ℝ} (ht : |t| ≤ T + 8 / 5) :
    ‖DirichletCharacter.LFunction χ ((z.re : ℂ) + t * I)‖ ≤
      Real.exp (fourPieceScalar 13.26 (Real.log ((q : ℝ) * (T + 6.6) / (2 * Real.pi))) z.re) := by
  have hb := sphere_dir_bounds hz
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  set P := Real.log ((q : ℝ) * (T + 6.6) / (2 * Real.pi))
  have hP0 : 0 ≤ P := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [Real.pi_lt_d4]
  have him5 : (|((z.re : ℂ) + t * I).im| + 5) ≤ T + 6.6 := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
    linarith
  have hbase_le : ((q : ℝ) * (|((z.re : ℂ) + t * I).im| + 5) / (2 * Real.pi)) ≤
      (q : ℝ) * (T + 6.6) / (2 * Real.pi) := by gcongr
  have hbase_pos : 0 < (q : ℝ) * (|((z.re : ℂ) + t * I).im| + 5) / (2 * Real.pi) := by positivity
  unfold fourPieceScalar
  by_cases h2 : 2 ≤ z.re
  · rw [if_pos h2, Real.exp_log (by norm_num)]
    have hs : 1 < ((z.re : ℂ) + t * I).re := by simp; linarith
    exact (DirichletBasics.norm_LFunction_le_zeta χ hs).trans
      (zeta_norm_le_165_of_two_le (by simp; exact h2))
  · by_cases h65 : 6 / 5 ≤ z.re
    · rw [if_neg h2, if_pos h65, Real.exp_log (by norm_num)]
      have hs : 1 < ((z.re : ℂ) + t * I).re := by simp; linarith
      exact (DirichletBasics.norm_LFunction_le_zeta χ hs).trans
        (zeta_norm_le_6_of_six_fifths_le (by simp; exact h65))
    · by_cases h15 : -(1 / 5 : ℝ) ≤ z.re
      · rw [if_neg h2, if_neg h65, if_pos h15, Real.exp_add, Real.exp_log (by norm_num)]
        have hstrip := StripPhragmenLindelof.norm_LFunction_strip_le hq hχ
          (s := (z.re : ℂ) + t * I) (by simp; linarith) (by simp; linarith)
        have hpow : ((q : ℝ) * (|((z.re : ℂ) + t * I).im| + 5) / (2 * Real.pi)) ^
            ((6 / 5 - ((z.re : ℂ) + t * I).re) / 2) ≤ Real.exp (((6 / 5 - z.re) / 2) * P) := by
          have hex : 0 ≤ (6 / 5 - z.re) / 2 := by linarith
          calc ((q : ℝ) * (|((z.re : ℂ) + t * I).im| + 5) / (2 * Real.pi)) ^
                ((6 / 5 - ((z.re : ℂ) + t * I).re) / 2)
              ≤ ((q : ℝ) * (T + 6.6) / (2 * Real.pi)) ^ ((6 / 5 - z.re) / 2) := by
                  simpa [Complex.add_re] using Real.rpow_le_rpow hbase_pos.le hbase_le hex
            _ = Real.exp (((6 / 5 - z.re) / 2) * P) := by
                  rw [Real.rpow_def_of_pos (by positivity), mul_comm]
        exact hstrip.trans ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_eq (by norm_num))
      · rw [if_neg h2, if_neg h65, if_neg h15, Real.exp_add, Real.exp_log (by norm_num)]
        have hleft := StripPhragmenLindelof.norm_LFunction_left_le hq hχ
          (s := (z.re : ℂ) + t * I) (by simp; exact hb.1) (by simp; linarith)
        have hpow : ((q : ℝ) * (|((z.re : ℂ) + t * I).im| + 5) / (2 * Real.pi)) ^
            (1 / 2 - ((z.re : ℂ) + t * I).re) ≤ Real.exp ((1 / 2 - z.re) * P) := by
          have hex : 0 ≤ 1 / 2 - z.re := by linarith
          calc ((q : ℝ) * (|((z.re : ℂ) + t * I).im| + 5) / (2 * Real.pi)) ^
                (1 / 2 - ((z.re : ℂ) + t * I).re)
              ≤ ((q : ℝ) * (T + 6.6) / (2 * Real.pi)) ^ (1 / 2 - z.re) := by
                  simpa [Complex.add_re] using Real.rpow_le_rpow hbase_pos.le hbase_le hex
            _ = Real.exp ((1 / 2 - z.re) * P) := by
                  rw [Real.rpow_def_of_pos (by positivity), mul_comm]
        exact hleft.trans ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_eq (by norm_num))


end DirichletCircleMajorant
end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
open Complex Real MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate Interval

namespace DirichletCircleMajorant
open TernaryGoldbach.RSBounds.BacklundLowScalar
open TernaryGoldbach.RSBounds.SmallTotientProduct

open Classical in
theorem dir_zero_count_good {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T)
    (hgood : DirichletCountIdentity.dirGoodHeight χ T) :
    |((∑ ρ ∈ DirichletCountIdentity.dirZeros χ T,
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) -
      (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
      0.35 * Real.log ((q : ℝ) * T) + 6.5 := by
  have hχ1 : χ ≠ 1 := DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hχ1' : χ⁻¹ ≠ 1 := fun h => hχ1 (by simpa using congrArg Inv.inv h)
  have hT0 : 0 < T := by linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  let P : ℝ := Real.log ((q : ℝ) * (T + 6.6) / (2 * Real.pi))
  have hP0 : 0 ≤ P := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d4]
  let B : ℂ → ℝ := fun z => fourPieceScalar 13.26 P z.re
  have hB : CircleIntegrable B (5 / 4 : ℂ) Rdir := fourPiece_circleIntegrable 13.26 P
  have hB0 : ∀ z ∈ Metric.sphere (5 / 4 : ℂ) Rdir, 0 ≤ B z := fun z _ =>
    fourPieceScalar_nonneg (by norm_num) hP0
  have hfb : ∀ χ0 : DirichletCharacter ℂ q, χ0.IsPrimitive →
      ∀ z ∈ Metric.sphere (5 / 4 : ℂ) Rdir,
      ‖DirichletCharacter.LFunction χ0 (z + T * I)‖ ≤ Real.exp (B z) := by
    intro χ0 hχ0 z hz
    have hsp := sphere_dir_bounds hz
    have ht : |T + z.im| ≤ T + 8 / 5 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hsp.2.2]
    have heq : z + T * I = (z.re : ℂ) + ((T + z.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [add_comm]
    rw [heq]
    exact LFunction_sphere_le hq hχ0 hT hz ht
  have hgb : ∀ χ0 : DirichletCharacter ℂ q, χ0.IsPrimitive →
      ∀ z ∈ Metric.sphere (5 / 4 : ℂ) Rdir,
      ‖DirichletCharacter.LFunction χ0⁻¹ (z - T * I)‖ ≤ Real.exp (B z) := by
    intro χ0 hχ0 z hz
    have hsp := sphere_dir_bounds hz
    have ht : |z.im - T| ≤ T + 8 / 5 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hsp.2.2]
    have heq : z - T * I = (z.re : ℂ) + ((z.im - T : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [heq]
    exact LFunction_sphere_le hq hχ0.inv hT hz ht
  have hhor1 := DirichletCountIdentity.horizontal_argument_bound_dir hq hχ (R := Rdir) hT hgood
    (by norm_num [Rdir]) hB hB0 (hfb χ hχ) (hgb χ hχ)
  have hhor2 := DirichletCountIdentity.horizontal_argument_bound_dir hq hχ.inv (R := Rdir) hT
    (DirichletCountIdentity.dirGoodHeight_inv hχ1 hgood) (by norm_num [Rdir]) hB hB0
    (hfb χ⁻¹ hχ.inv) (hgb χ⁻¹ hχ.inv)
  have hanchor : ∀ χ0 : DirichletCharacter ℂ q,
      -Real.log 3.426 ≤ Real.log ‖DirichletCharacter.LFunction χ0 ((5 / 4 : ℂ) + T * I)‖ := by
    intro χ0
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 3.426)
      (DirichletBasics.LFunction_norm_lower_five_fourths_3426 χ0 T)
    simpa [Real.log_div, Real.log_one] using hl
  have hqlog : Real.log (Rdir / (3 / 4)) = Real.log (32 / 15) := by
    unfold Rdir; norm_num
  have hqlog_pos : 0 < Real.log (32 / 15) := Real.log_pos (by norm_num)
  have hcnt := DirichletCountIdentity.count_identity_dir hq hχ hT hgood
  have havg := fourPiece_average_dir_le hP0
  have hl3426 : Real.log 3.426 / Real.log (32 / 15) ≤ 1.6262 := by
    rw [div_le_iff₀ hqlog_pos]
    nlinarith [log_cert_3426_hi, log_cert_32_15_lo]
  have hP_upper : P ≤ Real.log ((q : ℝ) * T) - 0.379 := by
    have heq : (q : ℝ) * (T + 6.6) / (2 * Real.pi) =
        ((q : ℝ) * T) * ((1 + 6.6 / T) / (2 * Real.pi)) := by field_simp
    rw [show P = Real.log ((q : ℝ) * (T + 6.6) / (2 * Real.pi)) from rfl, heq,
      Real.log_mul (by positivity) (by positivity)]
    have hrat : (1 + 6.6 / T) / (2 * Real.pi) ≤ 4.3 / (2 * Real.pi) := by
      gcongr
      have h66 : 6.6 / T ≤ 3.3 := by rw [div_le_iff₀ hT0]; linarith
      linarith
    have hl := (Real.log_le_log (by positivity) hrat).trans log_cert_43_div_2pi_hi
    linarith
  have hlog_qT : (1.386 : ℝ) ≤ Real.log ((q : ℝ) * T) :=
    log_cert_4_lo.trans (Real.log_le_log (by norm_num) (by nlinarith))
  have hpiT : 4 / (Real.pi * T) ≤ 0.637 := by
    rw [div_le_iff₀ (by positivity)]
    have := Real.pi_gt_d2
    nlinarith
  have hif : (if χ.Even then (0.33 : ℝ) else 0.70) ≤ 0.70 := by
    by_cases h : χ.Even <;> simp [h] <;> norm_num
  have hcomb : |∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
        (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T * I)).im| / Real.pi +
      |∫ σ in (1 / 2 : ℝ)..(5 / 4 : ℝ),
        (logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + T * I)).im| / Real.pi ≤
      (circleAverage B (5 / 4 : ℂ) Rdir + Real.log 3.426) / Real.log (32 / 15) +
        4 / (Real.pi * T) := by
    rw [hqlog] at hhor1 hhor2
    have ha1 := hanchor χ
    have ha2 := hanchor χ⁻¹
    have hdiv1 : (circleAverage B (5 / 4 : ℂ) Rdir -
        Real.log ‖DirichletCharacter.LFunction χ ((5 / 4 : ℂ) + T * I)‖) /
        (2 * Real.log (32 / 15)) ≤
        (circleAverage B (5 / 4 : ℂ) Rdir + Real.log 3.426) / (2 * Real.log (32 / 15)) := by
      gcongr; linarith
    have hdiv2 : (circleAverage B (5 / 4 : ℂ) Rdir -
        Real.log ‖DirichletCharacter.LFunction χ⁻¹ ((5 / 4 : ℂ) + T * I)‖) /
        (2 * Real.log (32 / 15)) ≤
        (circleAverage B (5 / 4 : ℂ) Rdir + Real.log 3.426) / (2 * Real.log (32 / 15)) := by
      gcongr; linarith
    have hhalf : (circleAverage B (5 / 4 : ℂ) Rdir + Real.log 3.426) / (2 * Real.log (32 / 15)) +
        (circleAverage B (5 / 4 : ℂ) Rdir + Real.log 3.426) / (2 * Real.log (32 / 15)) =
        (circleAverage B (5 / 4 : ℂ) Rdir + Real.log 3.426) / Real.log (32 / 15) := by ring
    have hpi_sum : 2 / (Real.pi * T) + 2 / (Real.pi * T) = 4 / (Real.pi * T) := by ring
    linarith [hhalf, hpi_sum]
  rw [add_div] at hcomb
  change _ ≤ _ at hcnt
  have h1 : circleAverage B (5 / 4 : ℂ) Rdir / Real.log (32 / 15) ≤ 2.3186 + 0.3297 * P := havg
  have hslope : 0.3297 * Real.log ((q : ℝ) * T) ≤ 0.35 * Real.log ((q : ℝ) * T) - 0.0203 * 1.386 := by
    linarith
  linarith

private lemma finite_right_gap_dir (S : Finset ℂ) (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ρ ∈ S, T < |ρ.im| → T + δ ≤ |ρ.im| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, le_rfl, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨δ, hδ0, hδ1, hgap⟩ := ih
    by_cases haT : T < |a.im|
    · refine ⟨min δ ((|a.im| - T) / 2), lt_min hδ0 (by linarith),
        (min_le_left _ _).trans hδ1, ?_⟩
      intro ρ hρ hρT
      rcases Finset.mem_insert.mp hρ with rfl | hρ
      · linarith [min_le_right δ ((|ρ.im| - T) / 2)]
      · exact (add_le_add le_rfl (min_le_left _ _)).trans (hgap ρ hρ hρT)
    · refine ⟨δ, hδ0, hδ1, ?_⟩
      intro ρ hρ hρT
      rcases Finset.mem_insert.mp hρ with rfl | hρ
      · exact (haT hρT).elim
      · exact hgap ρ hρ hρT

theorem dir_zero_count_all {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T : ℝ} (hT : 2 ≤ T) :
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0) ∧
      |((∑ ρ ∈ Z, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) -
        (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
        0.35 * Real.log ((q : ℝ) * T) + 6.5 := by
  have hχ1 : χ ≠ 1 := DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hT0 : 0 < T := by linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  refine ⟨DirichletCountIdentity.dirZeros χ T, fun s =>
    DirichletCountIdentity.mem_dirZeros_iff hχ1 hT0, ?_⟩
  obtain ⟨δ, hδ0, hδ1, hgap⟩ := finite_right_gap_dir (DirichletCountIdentity.dirZeros χ (T + 1)) T
  let S : ℕ → ℝ := fun n => T + (δ / 2) * (1 / ((n : ℝ) + 1))
  have hSmem : ∀ n : ℕ, S n ∈ Set.Ioo T (T + δ) := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hrec : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr hn1
    have hp : 0 < (δ / 2) * (1 / ((n : ℝ) + 1)) := by positivity
    have hq_le := mul_le_mul_of_nonneg_left hrec (show 0 ≤ δ / 2 by positivity)
    dsimp [S]
    constructor <;> nlinarith
  have hloc : ∀ R ∈ Set.Ioo T (T + δ),
      DirichletCountIdentity.dirGoodHeight χ R ∧
      DirichletCountIdentity.dirZeros χ R = DirichletCountIdentity.dirZeros χ T := by
    intro R hR
    have hR0 : 0 < R := hT0.trans hR.1
    have hR1 : R < T + 1 := lt_of_lt_of_le hR.2 (by linarith)
    have hg : DirichletCountIdentity.dirGoodHeight χ R := by
      intro ρ h1 h2 he hz
      have hρ : ρ ∈ DirichletCountIdentity.dirZeros χ (T + 1) :=
        (DirichletCountIdentity.mem_dirZeros_iff hχ1 (by linarith)).mpr
          ⟨h1, h2, by rw [he]; exact hR1.le, hz⟩
      have hh := hgap ρ hρ (by rw [he]; exact hR.1)
      rw [he] at hh
      linarith [hR.2]
    refine ⟨hg, ?_⟩
    apply Finset.ext
    intro ρ
    rw [DirichletCountIdentity.mem_dirZeros_iff hχ1 hR0,
      DirichletCountIdentity.mem_dirZeros_iff hχ1 hT0]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hRle, hz⟩
      refine ⟨?_, hz⟩
      by_contra h
      have hTρ : T < |ρ.im| := lt_of_not_ge h
      have hρ : ρ ∈ DirichletCountIdentity.dirZeros χ (T + 1) :=
        (DirichletCountIdentity.mem_dirZeros_iff hχ1 (by linarith)).mpr
          ⟨by assumption, by assumption, hRle.trans hR1.le, hz⟩
      linarith [hgap ρ hρ hTρ, hR.2]
    · rintro ⟨hTle, hz⟩
      exact ⟨hTle.trans hR.1.le, hz⟩
  have hlim : Filter.Tendsto S Filter.atTop (𝓝 T) := by
    have hh : Filter.Tendsto (fun n : ℕ => T + (δ / 2) * (1 / ((n : ℝ) + 1))) Filter.atTop
        (𝓝 (T + (δ / 2) * 0)) := tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 2))
    simpa [S] using hh
  let M : ℝ → ℝ := fun t => (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1))
  let Bnd : ℝ → ℝ := fun t => 0.35 * Real.log ((q : ℝ) * t) + 6.5
  have hqT0 : (q : ℝ) * T ≠ 0 := mul_ne_zero hq0.ne' hT0.ne'
  have hM : ContinuousAt M T := by
    have harg0 : (q : ℝ) * T / (2 * Real.pi * Real.exp 1) ≠ 0 := by positivity
    dsimp only [M]
    fun_prop (disch := assumption)
  have hB : ContinuousAt Bnd T := by
    dsimp only [Bnd]
    fun_prop (disch := assumption)
  have hb : ∀ n : ℕ,
      |((∑ ρ ∈ DirichletCountIdentity.dirZeros χ T,
          analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) - M (S n)| ≤
        Bnd (S n) := fun n => by
    have hl := hloc (S n) (hSmem n)
    have hbd := dir_zero_count_good hq hχ (by linarith [(hSmem n).1, hT]) hl.1
    rw [hl.2] at hbd
    exact hbd
  exact le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.sub (hM.tendsto.comp hlim)).abs)
    (hB.tendsto.comp hlim) (Filter.Eventually.of_forall hb)


end DirichletCircleMajorant
end Conjectures.Goldbach.GmDirichletZeroCountAux
