import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureErCoreContinuedScores

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace ClosureHwSmoothedAbelRankStageAux

open Conjectures.Bsd.SeedTests.Window

private lemma polyBound_primitive {f : ℝ → ℝ} (hpoly : polyBound f) :
    polyBound (fun T => ∫ t in (0 : ℝ)..T, f t) := by
  rcases hpoly with ⟨C, n, hC, hfn⟩
  refine ⟨C, n + 1, hC, fun T hT => ?_⟩
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) T, ‖f t‖ ≤ C * (1 + T) ^ n := by
    intro t ht
    rw [Set.uIoc_of_le hT] at ht
    rw [Real.norm_eq_abs]
    calc |f t| ≤ C * (1 + t) ^ n := hfn t ht.1.le
      _ ≤ C * (1 + T) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) n) hC.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at hint
  calc |∫ t in (0 : ℝ)..T, f t| ≤ C * (1 + T) ^ n * T := hint
    _ ≤ C * (1 + T) ^ n * (1 + T) := by
      gcongr
      linarith
    _ = C * (1 + T) ^ (n + 1) := by rw [pow_succ]; ring

private lemma one_add_pow_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ n ≤ 2 ^ n * (1 + t ^ n) := by
  by_cases h1 : t ≤ 1
  · calc (1 + t) ^ n ≤ (1 + 1) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * 1 := by norm_num
      _ ≤ 2 ^ n * (1 + t ^ n) := by
        gcongr
        have : (0 : ℝ) ≤ t ^ n := pow_nonneg ht n
        linarith
  · have hgt : 1 < t := not_le.mp h1
    calc (1 + t) ^ n ≤ (t + t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = 2 ^ n * t ^ n := by rw [← two_mul, mul_pow]
      _ ≤ 2 ^ n * (1 + t ^ n) := by
        gcongr
        linarith

private lemma integrableOn_pow_mul_exp_neg (a : ℝ) (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-a * t)) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := a)
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg n)) (by norm_num) ha
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast, Real.rpow_one]

private lemma integrableOn_exp_neg_mul_real {g : ℝ → ℝ} (hg : Continuous g) (hpoly : polyBound g)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t) * g t) (Set.Ioi (0 : ℝ)) := by
  rcases hpoly with ⟨C, n, hC, hgn⟩
  have h0 : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Set.Ioi (0 : ℝ)) := by
    simpa [pow_zero] using integrableOn_pow_mul_exp_neg a ha 0
  have hn : IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-a * t)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_pow_mul_exp_neg a ha n
  have hdom : IntegrableOn (fun t : ℝ => C * 2 ^ n * (Real.exp (-a * t) + t ^ n * Real.exp (-a * t)))
      (Set.Ioi (0 : ℝ)) := (h0.add hn).const_mul (C * 2 ^ n)
  refine hdom.mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-a * t) * |g t|
      ≤ Real.exp (-a * t) * (C * (1 + t) ^ n) :=
        mul_le_mul_of_nonneg_left (hgn t ht0) (Real.exp_pos _).le
    _ ≤ Real.exp (-a * t) * (C * (2 ^ n * (1 + t ^ n))) := by
        gcongr
        exact one_add_pow_le n ht0
    _ = C * 2 ^ n * (Real.exp (-a * t) + t ^ n * Real.exp (-a * t)) := by ring

private lemma integrableOn_exp_neg_mul_complex {g : ℝ → ℝ} (hg : Continuous g) (hpoly : polyBound g)
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) (Set.Ioi (0 : ℝ)) := by
  have hdom := integrableOn_exp_neg_mul_real (g := fun t => |g t|) hg.abs (by
    rcases hpoly with ⟨C, n, hC, hgn⟩
    exact ⟨C, n, hC, fun x hx => by simpa [abs_abs] using hgn x hx⟩) hz
  have hcont : Continuous (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (g t : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp hg)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-z * (t : ℂ)).re = -z.re * t := by simp [Complex.mul_re]
  rw [hre]

private lemma tendsto_pow_mul_exp_neg_zero (n : ℕ) :
    Tendsto (fun u : ℝ => u ^ n * Real.exp (-u)) atTop (nhds 0) := by
  have h1 : Tendsto (fun u : ℝ => Real.exp u / u ^ n) atTop atTop :=
    Real.tendsto_exp_div_pow_atTop n
  have h2 : Tendsto (fun u : ℝ => (Real.exp u / u ^ n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [inv_div, Real.exp_neg, div_eq_mul_inv]

private lemma tendsto_poly_mul_exp_neg_zero {g : ℝ → ℝ} (hpoly : polyBound g)
    {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun R : ℝ => Complex.exp (-z * (R : ℂ)) * (g R : ℂ)) atTop (nhds 0) := by
  rcases hpoly with ⟨C, n, hC, hgn⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun R : ℝ => Real.exp (-z.re * R)) atTop (nhds 0) := by
    have h1 : Tendsto (fun R : ℝ => -z.re * R) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id
    exact Real.tendsto_exp_atBot.comp h1
  have hn : Tendsto (fun R : ℝ => R ^ n * Real.exp (-z.re * R)) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ n * Real.exp (-u)) atTop (nhds 0) :=
      tendsto_pow_mul_exp_neg_zero n
    have h2 : Tendsto (fun R : ℝ => z.re * R) atTop atTop :=
      Tendsto.const_mul_atTop hz tendsto_id
    have h3 : Tendsto (fun R : ℝ => (z.re * R) ^ n * Real.exp (-(z.re * R))) atTop (nhds 0) :=
      h1.comp h2
    have h4 : Tendsto (fun R : ℝ => (z.re ^ n)⁻¹ * ((z.re * R) ^ n * Real.exp (-(z.re * R))))
        atTop (nhds ((z.re ^ n)⁻¹ * 0)) := h3.const_mul _
    rw [mul_zero] at h4
    refine h4.congr (fun R => ?_)
    have hne : z.re ^ n ≠ 0 := pow_ne_zero n hz.ne'
    rw [mul_pow, show -(z.re * R) = -z.re * R by ring]
    field_simp [hne]
  have hdom : Tendsto (fun R : ℝ => C * 2 ^ n * (Real.exp (-z.re * R) + R ^ n * Real.exp (-z.re * R)))
      atTop (nhds 0) := by
    simpa using (h0.add hn).const_mul (C * 2 ^ n)
  refine squeeze_zero' (Filter.Eventually.of_forall fun R => norm_nonneg _) ?_ hdom
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-z * (R : ℂ)).re = -z.re * R := by simp [Complex.mul_re]
  rw [hre]
  calc Real.exp (-z.re * R) * |g R|
      ≤ Real.exp (-z.re * R) * (C * (1 + R) ^ n) :=
        mul_le_mul_of_nonneg_left (hgn R hR) (Real.exp_pos _).le
    _ ≤ Real.exp (-z.re * R) * (C * (2 ^ n * (1 + R ^ n))) := by
        gcongr
        exact one_add_pow_le n hR
    _ = C * 2 ^ n * (Real.exp (-z.re * R) + R ^ n * Real.exp (-z.re * R)) := by ring

private lemma cLap_eq_mul_cLap_primitive {f : ℝ → ℝ} (hf : Continuous f) (hpoly : polyBound f)
    {z : ℂ} (hz : 0 < z.re) :
    ContinuedLaplaceAux.CLap f z = z * ContinuedLaplaceAux.CLap (fun T => ∫ t in (0 : ℝ)..T, f t) z := by
  let B : ℝ → ℝ := fun T => ∫ t in (0 : ℝ)..T, f t
  have hBcont : Continuous B :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  have hBpoly : polyBound B := polyBound_primitive hpoly
  have hf_int : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_complex hf hpoly hz
  have hB_int : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (B t : ℂ)) (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_complex hBcont hBpoly hz
  have hstep : ∀ R : ℝ,
      ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (f t : ℂ) =
        Complex.exp (-z * (R : ℂ)) * (B R : ℂ) +
        z * ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (B t : ℂ) := by
    intro R
    let F : ℝ → ℂ := fun t => Complex.exp (-z * (t : ℂ)) * (B t : ℂ)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt F ((-z * Complex.exp (-z * (t : ℂ))) * (B t : ℂ) +
          Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-z * (x : ℂ)))
          (Complex.exp (-z * (t : ℂ)) * (-z)) t := h1.cexp
      have h3 : HasDerivAt B (f t) t :=
        intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
          (hf.stronglyMeasurableAtFilter volume (nhds t)) hf.continuousAt
      have h4 : HasDerivAt (fun x : ℝ => (B x : ℂ)) (f t : ℂ) t := h3.ofReal_comp
      have hmul : HasDerivAt F ((Complex.exp (-z * (t : ℂ)) * (-z)) * (B t : ℂ) +
          Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) t := h2.mul h4
      convert hmul using 1
      ring
    have hcont1 : Continuous (fun t : ℝ => (-z * Complex.exp (-z * (t : ℂ))) * (B t : ℂ)) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).mul
        (Complex.continuous_ofReal.comp hBcont)
    have hcont2 : Continuous (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp hf)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont1.add hcont2).intervalIntegrable 0 R)
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 R)
      (hcont2.intervalIntegrable 0 R)] at hftc
    have h0 : F 0 = 0 := by simp [F, B]
    have h1 : ∫ t in (0 : ℝ)..R, (-z * Complex.exp (-z * (t : ℂ))) * (B t : ℂ) =
        (-z) * ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (B t : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    rw [h0, sub_zero, h1] at hftc
    linear_combination hftc
  have hL : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (f t : ℂ))
      atTop (nhds (ContinuedLaplaceAux.CLap f z)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hf_int tendsto_id
  have hR1 : Tendsto (fun R : ℝ => Complex.exp (-z * (R : ℂ)) * (B R : ℂ)) atTop (nhds 0) :=
    tendsto_poly_mul_exp_neg_zero hBpoly hz
  have hR2 : Tendsto (fun R : ℝ => z * ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (B t : ℂ))
      atTop (nhds (z * ContinuedLaplaceAux.CLap B z)) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hB_int tendsto_id).const_mul z
  have hR : Tendsto (fun R : ℝ => Complex.exp (-z * (R : ℂ)) * (B R : ℂ) +
      z * ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * (B t : ℂ))
      atTop (nhds (z * ContinuedLaplaceAux.CLap B z)) := by
    simpa using hR1.add hR2
  exact tendsto_nhds_unique hL (hR.congr (fun R => (hstep R).symm))

private lemma cLap_const_one {z : ℂ} (hz : 0 < z.re) :
    ContinuedLaplaceAux.CLap (fun _ => (1 : ℝ)) z = z⁻¹ := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * ((1 : ℝ) : ℂ)) (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_complex continuous_const ⟨1, 0, one_pos, fun _ _ => by simp⟩ hz
  have hstep : ∀ R : ℝ,
      ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * ((1 : ℝ) : ℂ) =
        (-z)⁻¹ * Complex.exp (-z * (R : ℂ)) + z⁻¹ := by
    intro R
    let F : ℝ → ℂ := fun t => (-z)⁻¹ * Complex.exp (-z * (t : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt F (Complex.exp (-z * (t : ℂ)) * ((1 : ℝ) : ℂ)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
      have h2 : HasDerivAt F ((-z)⁻¹ * (Complex.exp (-z * (t : ℂ)) * (-z))) t :=
        h1.cexp.const_mul (-z)⁻¹
      convert h2 using 1
      push_cast
      field_simp [hz0]
    have hcont : Continuous (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, inv_neg] at hftc
    linear_combination hftc
  have hL : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ)) * ((1 : ℝ) : ℂ))
      atTop (nhds (ContinuedLaplaceAux.CLap (fun _ => (1 : ℝ)) z)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have h0 : Tendsto (fun R : ℝ => Complex.exp (-z * (R : ℂ)) * ((1 : ℝ) : ℂ)) atTop (nhds 0) :=
    tendsto_poly_mul_exp_neg_zero ⟨1, 0, one_pos, fun _ _ => by simp⟩ hz
  have hR : Tendsto (fun R : ℝ => (-z)⁻¹ * Complex.exp (-z * (R : ℂ)) + z⁻¹)
      atTop (nhds z⁻¹) := by
    have h1 := (h0.const_mul (-z)⁻¹).add (tendsto_const_nhds (x := z⁻¹))
    simpa [mul_one] using h1
  exact tendsto_nhds_unique hL (hR.congr (fun R => (hstep R).symm))

private lemma cLap_id {z : ℂ} (hz : 0 < z.re) :
    ContinuedLaplaceAux.CLap (fun t : ℝ => t) z = (z ^ 2)⁻¹ := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  have h1 := cLap_eq_mul_cLap_primitive (f := fun _ => (1 : ℝ)) continuous_const
    ⟨1, 0, one_pos, fun _ _ => by simp⟩ hz
  have hprim : (fun T : ℝ => ∫ _ in (0 : ℝ)..T, (1 : ℝ)) = fun t : ℝ => t := by
    ext T; simp
  rw [hprim, cLap_const_one hz] at h1
  have h2 : z * (z * ContinuedLaplaceAux.CLap (fun t : ℝ => t) z) = z * z⁻¹ :=
    congrArg (z * ·) h1.symm
  rw [mul_inv_cancel₀ hz0, ← mul_assoc, ← sq] at h2
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  calc ContinuedLaplaceAux.CLap (fun t : ℝ => t) z
      = (z ^ 2)⁻¹ * (z ^ 2 * ContinuedLaplaceAux.CLap (fun t : ℝ => t) z) := by
        rw [← mul_assoc, inv_mul_cancel₀ hz2, one_mul]
    _ = (z ^ 2)⁻¹ := by rw [h2, mul_one]

private lemma lap_id {σ : ℝ} (hσ : 0 < σ) :
    lap (fun t : ℝ => t) σ = (σ ^ 2)⁻¹ := by
  have hre : (σ : ℂ).re = σ := Complex.ofReal_re σ
  have h1 := ContinuedLaplaceAux.cLap_ofReal_re (fun t : ℝ => t) σ
  have h2 := cLap_id (z := (σ : ℂ)) (by rwa [hre])
  rw [h2] at h1
  have h3 : (((σ : ℂ) ^ 2)⁻¹).re = (σ ^ 2)⁻¹ := by
    rw [show ((σ : ℂ) ^ 2)⁻¹ = (((σ ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [h3] at h1
  exact h1.symm

private lemma lap_eq_mul_lap_primitive {f : ℝ → ℝ} (hf : Continuous f) (hpoly : polyBound f)
    {σ : ℝ} (hσ : 0 < σ) :
    lap f σ = σ * lap (fun T => ∫ t in (0 : ℝ)..T, f t) σ := by
  have h1 := cLap_eq_mul_cLap_primitive hf hpoly (z := (σ : ℂ)) (by simpa using hσ)
  have h2 := congrArg Complex.re h1
  rw [ContinuedLaplaceAux.cLap_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ContinuedLaplaceAux.cLap_ofReal_re] at h2
  exact h2

private lemma real_abel_upper {f : ℝ → ℝ} (hf : Continuous f) (hpoly : polyBound f)
    (a : ℝ)
    (hB : ∀ ε : ℝ, 0 < ε →
      Filter.Eventually (fun T : ℝ => (∫ t in (0 : ℝ)..T, f t) ≤ (a + ε) * T) atTop) :
    ∀ ε : ℝ, 0 < ε →
      Filter.Eventually (fun σ : ℝ => σ * lap f σ ≤ a + ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
  intro ε hε
  let B : ℝ → ℝ := fun T => ∫ t in (0 : ℝ)..T, f t
  have hBcont : Continuous B :=
    intervalIntegral.continuous_primitive (fun x y => hf.intervalIntegrable x y) 0
  have hBpoly : polyBound B := polyBound_primitive hpoly
  rcases hBpoly with ⟨CB, nB, hCB, hBbd⟩
  have hEv := hB (ε / 2) (by linarith)
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨T1, hT1⟩
  let T0 : ℝ := max T1 1
  have hT0_pos : 0 < T0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT0_ge : ∀ t : ℝ, T0 ≤ t → B t ≤ (a + ε / 2) * t :=
    fun t ht => hT1 t (le_trans (le_max_left _ _) ht)
  let M0 : ℝ := CB * (1 + T0) ^ nB + |a + ε / 2| * T0 + 1
  have hM0_pos : 0 < M0 := by positivity
  let δ : ℝ := Real.sqrt (ε / (2 * (T0 * M0)))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hmem : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT hδ_pos
  refine Filter.mem_of_superset hmem ?_
  intro σ ⟨hσ0, hσδ⟩
  have hlap_eq : σ * lap f σ = σ ^ 2 * lap B σ := by
    rw [lap_eq_mul_lap_primitive hf hpoly hσ0]; ring
  have hB_int : IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * B t) (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_real hBcont ⟨CB, nB, hCB, hBbd⟩ hσ0
  have hid_int : IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * ((a + ε / 2) * t)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * t) (Set.Ioi 0) :=
      integrableOn_exp_neg_mul_real (g := fun t : ℝ => t) continuous_id ⟨1, 1, one_pos, fun x hx => by
        dsimp only
        rw [abs_of_nonneg hx]; linarith⟩ hσ0
    have h2 : IntegrableOn (fun t : ℝ => (a + ε / 2) * (Real.exp (-σ * t) * t)) (Set.Ioi 0) :=
      h1.const_mul (a + ε / 2)
    exact h2.congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hdiff_int : IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * (B t - (a + ε / 2) * t))
      (Set.Ioi 0) := by
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (-σ * t) * B t -
        Real.exp (-σ * t) * ((a + ε / 2) * t)) (Set.Ioi 0) := hB_int.sub hid_int
    exact h2.congr_fun (fun t _ => by ring) measurableSet_Ioi
  have hdiff_eq : σ * lap f σ - (a + ε / 2) =
      σ ^ 2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-σ * t) * (B t - (a + ε / 2) * t) := by
    rw [hlap_eq]
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-σ * t) * (B t - (a + ε / 2) * t) =
        lap B σ - (a + ε / 2) * lap (fun t => t) σ := by
      have hsub := integral_sub hB_int hid_int
      have hcm : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-σ * t) * ((a + ε / 2) * t) =
          (a + ε / 2) * lap (fun t => t) σ := by
        rw [lap, ← integral_const_mul]
        congr 1; ext t; ring
      rw [← hcm]
      unfold lap
      rw [← hsub]
      congr 1; ext t; ring
    rw [hsplit, lap_id hσ0]
    field_simp [hσ0.ne']
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) T0 ∪ Set.Ioi T0 :=
    (Set.Ioc_union_Ioi_eq_Ioi hT0_pos.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T0) (Set.Ioi T0) := Set.Ioc_disjoint_Ioi_same
  have hsplit_int : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-σ * t) * (B t - (a + ε / 2) * t) =
      (∫ t in Set.Ioc (0 : ℝ) T0, Real.exp (-σ * t) * (B t - (a + ε / 2) * t)) +
      (∫ t in Set.Ioi T0, Real.exp (-σ * t) * (B t - (a + ε / 2) * t)) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hdiff_int.mono_set (Set.Ioc_subset_Ioi_self))
      (hdiff_int.mono_set (Set.Ioi_subset_Ioi hT0_pos.le))]
  have htail_le : ∫ t in Set.Ioi T0, Real.exp (-σ * t) * (B t - (a + ε / 2) * t) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioi fun t ht => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hT0_ge t (le_of_lt ht)))
  have hhead_le : ∫ t in Set.Ioc (0 : ℝ) T0, Real.exp (-σ * t) * (B t - (a + ε / 2) * t) ≤
      T0 * M0 := by
    have hconst_int : IntegrableOn (fun _ : ℝ => M0) (Set.Ioc (0 : ℝ) T0) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hle := setIntegral_mono_on (hdiff_int.mono_set Set.Ioc_subset_Ioi_self) hconst_int
      measurableSet_Ioc (fun t ht => ?_)
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), sub_zero] at hle
      exact hle
    · have hexp_le : Real.exp (-σ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hBt : |B t| ≤ CB * (1 + T0) ^ nB :=
        (hBbd t ht.1.le).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) nB) hCB.le)
      have habs : B t - (a + ε / 2) * t ≤ M0 := by
        calc B t - (a + ε / 2) * t ≤ |B t - (a + ε / 2) * t| := le_abs_self _
          _ ≤ |B t| + |(a + ε / 2) * t| := abs_sub _ _
          _ = |B t| + |a + ε / 2| * t := by rw [abs_mul, abs_of_nonneg ht.1.le]
          _ ≤ CB * (1 + T0) ^ nB + |a + ε / 2| * T0 := by
            gcongr; exact ht.2
          _ ≤ M0 := by dsimp [M0]; linarith
      by_cases hsign : 0 ≤ B t - (a + ε / 2) * t
      · calc Real.exp (-σ * t) * (B t - (a + ε / 2) * t)
            ≤ 1 * (B t - (a + ε / 2) * t) := mul_le_mul_of_nonneg_right hexp_le hsign
          _ ≤ M0 := by linarith
      · have hneg : B t - (a + ε / 2) * t < 0 := not_le.mp hsign
        exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg.le) hM0_pos.le
  have hσ2 : σ ^ 2 * (T0 * M0) ≤ ε / 2 := by
    have hsq : σ ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith) hσδ.le
    have hδsq : δ ^ 2 = ε / (2 * (T0 * M0)) := Real.sq_sqrt (by positivity)
    rw [hδsq] at hsq
    have hTM : 0 < T0 * M0 := by positivity
    calc σ ^ 2 * (T0 * M0) ≤ (ε / (2 * (T0 * M0))) * (T0 * M0) :=
        mul_le_mul_of_nonneg_right hsq hTM.le
      _ = ε / 2 := by field_simp [hTM.ne']
  have htot : σ * lap f σ - (a + ε / 2) ≤ ε / 2 := by
    rw [hdiff_eq, hsplit_int]
    calc σ ^ 2 * ((∫ t in Set.Ioc (0 : ℝ) T0, Real.exp (-σ * t) * (B t - (a + ε / 2) * t)) +
          (∫ t in Set.Ioi T0, Real.exp (-σ * t) * (B t - (a + ε / 2) * t)))
        ≤ σ ^ 2 * (T0 * M0 + 0) :=
          mul_le_mul_of_nonneg_left (add_le_add hhead_le htail_le) (sq_nonneg σ)
      _ = σ ^ 2 * (T0 * M0) := by ring
      _ ≤ ε / 2 := hσ2
  change σ * lap f σ ≤ a + ε
  linarith

private lemma complex_abel_cone {f : ℝ → ℝ} (hf : Continuous f) (hpoly : polyBound f)
    (a : ℝ) (hlim : Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, f t) / T) atTop (nhds a))
    (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ C * z.re → ‖z‖ < δ →
      ‖z * ContinuedLaplaceAux.CLap f z - (a : ℂ)‖ ≤ ε := by
  let B : ℝ → ℝ := fun T => ∫ t in (0 : ℝ)..T, f t
  have hBcont : Continuous B :=
    intervalIntegral.continuous_primitive (fun x y => hf.intervalIntegrable x y) 0
  have hBpoly : polyBound B := polyBound_primitive hpoly
  rcases hBpoly with ⟨CB, nB, hCB, hBbd⟩
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hC
  have hε' : 0 < ε / (2 * C ^ 2) := by positivity
  have hEv := (Metric.tendsto_atTop.mp hlim) (ε / (2 * C ^ 2)) hε'
  rcases hEv with ⟨T1, hT1⟩
  let T0 : ℝ := max T1 1
  have hT0_pos : 0 < T0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT0_tail : ∀ t : ℝ, T0 ≤ t → |B t - a * t| ≤ (ε / (2 * C ^ 2)) * t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hT0_pos ht
    have hdist := hT1 t (le_trans (le_max_left _ _) ht)
    rw [Real.dist_eq] at hdist
    have hmul : |B t / t - a| * t ≤ (ε / (2 * C ^ 2)) * t :=
      mul_le_mul_of_nonneg_right hdist.le htpos.le
    have heq : |B t / t - a| * t = |B t - a * t| := by
      calc |B t / t - a| * t = |B t / t - a| * |t| := by rw [abs_of_pos htpos]
        _ = |(B t / t - a) * t| := (abs_mul _ _).symm
        _ = |B t - a * t| := by congr 1; field_simp [htpos.ne']
    rwa [heq] at hmul
  let M0 : ℝ := CB * (1 + T0) ^ nB + |a| * T0 + 1
  have hM0_pos : 0 < M0 := by positivity
  let δ : ℝ := Real.sqrt (ε / (2 * (T0 * M0)))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨δ, hδ_pos, fun z hz hcone hznorm => ?_⟩
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hB_int : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * (B t : ℂ)) (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_complex hBcont ⟨CB, nB, hCB, hBbd⟩ hz
  have hid_int : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * ((a * t : ℝ) : ℂ))
      (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_complex (g := fun t : ℝ => a * t) (continuous_const.mul continuous_id)
      ⟨|a| + 1, 1, by positivity, fun x hx => by
        dsimp only
        rw [abs_mul, abs_of_nonneg hx, pow_one]
        nlinarith [abs_nonneg a]⟩ hz
  have hdiff_eq : z * ContinuedLaplaceAux.CLap f z - (a : ℂ) =
      z ^ 2 * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((B t - a * t : ℝ) : ℂ) := by
    rw [cLap_eq_mul_cLap_primitive hf hpoly hz]
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((B t - a * t : ℝ) : ℂ) =
        ContinuedLaplaceAux.CLap B z - (a : ℂ) * ContinuedLaplaceAux.CLap (fun t : ℝ => t) z := by
      have hsub := integral_sub hB_int hid_int
      have hcm : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((a * t : ℝ) : ℂ) =
          (a : ℂ) * ContinuedLaplaceAux.CLap (fun t : ℝ => t) z := by
        rw [ContinuedLaplaceAux.CLap, ← integral_const_mul]
        congr 1; ext t; push_cast; ring
      rw [← hcm]
      unfold ContinuedLaplaceAux.CLap
      rw [← hsub]
      congr 1; ext t; push_cast; ring
    rw [hsplit, cLap_id hz]
    change z * (z * ContinuedLaplaceAux.CLap B z) - (a : ℂ) =
      z ^ 2 * (ContinuedLaplaceAux.CLap B z - (a : ℂ) * (z ^ 2)⁻¹)
    field_simp [hz0]
  have hnorm_int : IntegrableOn (fun t : ℝ => Real.exp (-z.re * t) * |B t - a * t|) (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_real (g := fun t : ℝ => |B t - a * t|)
      (hBcont.sub (continuous_const.mul continuous_id)).abs
      ⟨CB + |a| + 1, max nB 1, by positivity, fun x hx => by
        dsimp only
        rw [abs_abs]
        have h1 : |B x| ≤ CB * (1 + x) ^ max nB 1 :=
          (hBbd x hx).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith) (le_max_left nB 1)) hCB.le)
        have h2 : |a * x| ≤ |a| * (1 + x) ^ max nB 1 := by
          rw [abs_mul, abs_of_nonneg hx]
          have h1x : 1 + x ≤ (1 + x) ^ max nB 1 :=
            le_self_pow₀ (by linarith) (Nat.ne_of_gt (lt_of_lt_of_le one_pos (le_max_right nB 1)))
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a)
        calc |B x - a * x| ≤ |B x| + |a * x| := abs_sub _ _
          _ ≤ CB * (1 + x) ^ max nB 1 + |a| * (1 + x) ^ max nB 1 := add_le_add h1 h2
          _ ≤ (CB + |a| + 1) * (1 + x) ^ max nB 1 := by
            have : (0 : ℝ) ≤ (1 + x) ^ max nB 1 := pow_nonneg (by linarith) _
            nlinarith⟩ hz
  have hnorm_le : ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((B t - a * t : ℝ) : ℂ)‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z.re * t) * |B t - a * t| := by
    have h1 := norm_integral_le_integral_norm
      (f := fun t : ℝ => Complex.exp (-z * (t : ℂ)) * ((B t - a * t : ℝ) : ℂ))
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    refine h1.trans_eq ?_
    congr 1; ext t
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp [Complex.mul_re]
    rw [hre]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) T0 ∪ Set.Ioi T0 :=
    (Set.Ioc_union_Ioi_eq_Ioi hT0_pos.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T0) (Set.Ioi T0) := Set.Ioc_disjoint_Ioi_same
  have hsplit_norm : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z.re * t) * |B t - a * t| =
      (∫ t in Set.Ioc (0 : ℝ) T0, Real.exp (-z.re * t) * |B t - a * t|) +
      (∫ t in Set.Ioi T0, Real.exp (-z.re * t) * |B t - a * t|) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hnorm_int.mono_set Set.Ioc_subset_Ioi_self)
      (hnorm_int.mono_set (Set.Ioi_subset_Ioi hT0_pos.le))]
  have hhead_le : ∫ t in Set.Ioc (0 : ℝ) T0, Real.exp (-z.re * t) * |B t - a * t| ≤ T0 * M0 := by
    have hconst_int : IntegrableOn (fun _ : ℝ => M0) (Set.Ioc (0 : ℝ) T0) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hle := setIntegral_mono_on (hnorm_int.mono_set Set.Ioc_subset_Ioi_self)
      hconst_int measurableSet_Ioc (fun t ht => ?_)
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), sub_zero] at hle
      exact hle
    · have hexp_le : Real.exp (-z.re * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hBt : |B t| ≤ CB * (1 + T0) ^ nB :=
        (hBbd t ht.1.le).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) nB) hCB.le)
      calc Real.exp (-z.re * t) * |B t - a * t|
          ≤ 1 * |B t - a * t| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ ≤ |B t| + |a * t| := by rw [one_mul]; exact abs_sub _ _
        _ = |B t| + |a| * t := by rw [abs_mul, abs_of_nonneg ht.1.le]
        _ ≤ CB * (1 + T0) ^ nB + |a| * T0 := by gcongr; exact ht.2
        _ ≤ M0 := by dsimp [M0]; linarith
  have htail_le : ∫ t in Set.Ioi T0, Real.exp (-z.re * t) * |B t - a * t| ≤
      (ε / (2 * C ^ 2)) * (z.re ^ 2)⁻¹ := by
    have hid_int_re : IntegrableOn (fun t : ℝ => (ε / (2 * C ^ 2)) * (Real.exp (-z.re * t) * t))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_neg_mul_real (g := fun t : ℝ => t) continuous_id ⟨1, 1, one_pos, fun x hx => by
        dsimp only
        rw [abs_of_nonneg hx]; linarith⟩ hz).const_mul (ε / (2 * C ^ 2))
    have hle1 := setIntegral_mono_on (hnorm_int.mono_set (Set.Ioi_subset_Ioi hT0_pos.le))
      (hid_int_re.mono_set (Set.Ioi_subset_Ioi hT0_pos.le)) measurableSet_Ioi (fun t ht => by
        calc Real.exp (-z.re * t) * |B t - a * t|
            ≤ Real.exp (-z.re * t) * ((ε / (2 * C ^ 2)) * t) :=
              mul_le_mul_of_nonneg_left (hT0_tail t (le_of_lt ht)) (Real.exp_pos _).le
          _ = (ε / (2 * C ^ 2)) * (Real.exp (-z.re * t) * t) := by ring)
    have hle2 : ∫ t in Set.Ioi T0, (ε / (2 * C ^ 2)) * (Real.exp (-z.re * t) * t) ≤
        ∫ t in Set.Ioi (0 : ℝ), (ε / (2 * C ^ 2)) * (Real.exp (-z.re * t) * t) := by
      refine setIntegral_mono_set hid_int_re ?_ (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hT0_pos.le))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hε'.le (mul_nonneg (Real.exp_pos _).le ht.le)
    have hlap_re : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z.re * t) * t = (z.re ^ 2)⁻¹ := by
      simpa [lap] using lap_id hz
    have hle3 : ∫ t in Set.Ioi (0 : ℝ), (ε / (2 * C ^ 2)) * (Real.exp (-z.re * t) * t) =
        (ε / (2 * C ^ 2)) * (z.re ^ 2)⁻¹ := by
      rw [integral_const_mul, hlap_re]
    exact hle1.trans (hle2.trans_eq hle3)
  have hterm1 : ‖z‖ ^ 2 * (T0 * M0) ≤ ε / 2 := by
    have hsq : ‖z‖ ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [norm_nonneg z]) hznorm.le
    have hδsq : δ ^ 2 = ε / (2 * (T0 * M0)) := Real.sq_sqrt (by positivity)
    rw [hδsq] at hsq
    have hTM : 0 < T0 * M0 := by positivity
    calc ‖z‖ ^ 2 * (T0 * M0) ≤ (ε / (2 * (T0 * M0))) * (T0 * M0) :=
        mul_le_mul_of_nonneg_right hsq hTM.le
      _ = ε / 2 := by field_simp [hTM.ne']
  have hterm2 : ‖z‖ ^ 2 * ((ε / (2 * C ^ 2)) * (z.re ^ 2)⁻¹) ≤ ε / 2 := by
    have hsq : ‖z‖ ^ 2 ≤ (C * z.re) ^ 2 := sq_le_sq' (by nlinarith [norm_nonneg z]) hcone
    calc ‖z‖ ^ 2 * ((ε / (2 * C ^ 2)) * (z.re ^ 2)⁻¹)
        ≤ (C * z.re) ^ 2 * ((ε / (2 * C ^ 2)) * (z.re ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = ε / 2 := by field_simp [hCpos.ne', hz.ne']
  rw [hdiff_eq, norm_mul, norm_pow]
  calc ‖z‖ ^ 2 * ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * ((B t - a * t : ℝ) : ℂ)‖
      ≤ ‖z‖ ^ 2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z.re * t) * |B t - a * t| :=
        mul_le_mul_of_nonneg_left hnorm_le (sq_nonneg _)
    _ = ‖z‖ ^ 2 * ((∫ t in Set.Ioc (0 : ℝ) T0, Real.exp (-z.re * t) * |B t - a * t|) +
        (∫ t in Set.Ioi T0, Real.exp (-z.re * t) * |B t - a * t|)) := by rw [hsplit_norm]
    _ ≤ ‖z‖ ^ 2 * (T0 * M0 + (ε / (2 * C ^ 2)) * (z.re ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add hhead_le htail_le) (sq_nonneg _)
    _ = ‖z‖ ^ 2 * (T0 * M0) + ‖z‖ ^ 2 * ((ε / (2 * C ^ 2)) * (z.re ^ 2)⁻¹) := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
    _ = ε := by ring

private lemma continuous_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | insert a s ha ih =>
    have h1 : Continuous (g a) := hg a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x : ℝ => ∑ i ∈ s, g i x) :=
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hsum : (fun x : ℝ => ∑ i ∈ insert a s, g i x) = fun x : ℝ => g a x + ∑ i ∈ s, g i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

private lemma continuous_filtered_kernel (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (flag : Bool) :
    Continuous (fun d : ℝ =>
      ∑ q ∈ (patch S d).filter (fun q => q.2 = flag),
        weight q * tent (d - shift q) * (2 * Real.cos (ppAngle θ q))) := by
  classical
  rw [continuous_iff_continuousAt]
  intro d0
  let g : PPIdx → ℝ → ℝ := fun q d => weight q * tent (d - shift q) * (2 * Real.cos (ppAngle θ q))
  have hcont_g : ∀ q : PPIdx, Continuous (g q) := fun q =>
    ((continuous_const.mul
      ((continuous_const.sub (continuous_id.sub continuous_const).abs).max continuous_const)).mul
      continuous_const)
  have hcont_sum : Continuous (fun d : ℝ =>
      ∑ q ∈ (patch S d0).filter (fun q => q.2 = flag), g q d) :=
    continuous_sum_finset _ g (fun q _ => hcont_g q)
  have hmem : Set.Ioo (d0 - 1 / 2) (d0 + 1 / 2) ∈ nhds d0 :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have heq : (fun d : ℝ => ∑ q ∈ (patch S d).filter (fun q => q.2 = flag), g q d) =ᶠ[nhds d0]
      (fun d : ℝ => ∑ q ∈ (patch S d0).filter (fun q => q.2 = flag), g q d) := by
    refine Filter.mem_of_superset hmem ?_
    intro d hd
    have hdist : |d - d0| < 1 / 2 := abs_lt.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
    have hzero : ∀ q : PPIdx, 1 < |d - shift q| → g q d = 0 := by
      intro q hq
      have ht : tent (d - shift q) = 0 := by
        unfold tent width
        exact max_eq_right (by linarith)
      simp [g, ht]
    have hs1 : ∑ q ∈ (patch S d).filter (fun q => q.2 = flag), g q d =
        ∑ q ∈ ((patch S d).filter (fun q => q.2 = flag)) ∪ ((patch S d0).filter (fun q => q.2 = flag)),
          g q d := by
      refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_left ?_ (fun _ _ => rfl)
      intro q hq
      rw [Finset.mem_sdiff] at hq
      have hnot : q ∉ (patch S d).filter (fun q => q.2 = flag) := hq.2
      have hin0 : q ∈ (patch S d0).filter (fun q => q.2 = flag) := by
        rcases Finset.mem_union.mp hq.1 with h | h
        · exact absurd h hnot
        · exact h
      rw [Finset.mem_filter] at hin0 hnot
      have hqS : q.1 ∈ S := ((Set.Finite.mem_toFinset _).mp hin0.1).1
      have hgt : 1 < |d - shift q| := by
        by_contra hle
        have hle' : |d - shift q| ≤ 1 := not_lt.mp hle
        apply hnot
        refine ⟨(Set.Finite.mem_toFinset _).mpr ⟨hqS, hle'⟩, hin0.2⟩
      exact hzero q hgt
    have hs2 : ∑ q ∈ (patch S d0).filter (fun q => q.2 = flag), g q d =
        ∑ q ∈ ((patch S d).filter (fun q => q.2 = flag)) ∪ ((patch S d0).filter (fun q => q.2 = flag)),
          g q d := by
      refine Finset.sum_subset_zero_on_sdiff Finset.subset_union_right ?_ (fun _ _ => rfl)
      intro q hq
      rw [Finset.mem_sdiff] at hq
      have hnot0 : q ∉ (patch S d0).filter (fun q => q.2 = flag) := hq.2
      have hin : q ∈ (patch S d).filter (fun q => q.2 = flag) := by
        rcases Finset.mem_union.mp hq.1 with h | h
        · exact h
        · exact absurd h hnot0
      rw [Finset.mem_filter] at hin hnot0
      have hqS : q.1 ∈ S := ((Set.Finite.mem_toFinset _).mp hin.1).1
      have hgt0 : 1 < |d0 - shift q| := by
        by_contra hle
        have hle' : |d0 - shift q| ≤ 1 := not_lt.mp hle
        apply hnot0
        refine ⟨(Set.Finite.mem_toFinset _).mpr ⟨hqS, hle'⟩, hin.2⟩
      have hgt : width < |d - shift q| := by
        have htri : |d0 - shift q| ≤ |d0 - d| + |d - shift q| := by
          simpa using abs_sub_le d0 d (shift q)
        rw [abs_sub_comm d0 d] at htri
        unfold width
        linarith
      have ht : tent (d - shift q) = 0 := by
        unfold tent
        exact max_eq_right (by linarith)
      simp [g, ht]
    exact hs1.trans hs2.symm
  exact hcont_sum.continuousAt.congr heq.symm

private lemma polyBound_add {f g : ℝ → ℝ} (hf : polyBound f) (hg : polyBound g) :
    polyBound (fun x => f x + g x) := by
  rcases hf with ⟨Cf, nf, hCf, hfb⟩
  rcases hg with ⟨Cg, ng, hCg, hgb⟩
  refine ⟨Cf + Cg, max nf ng, by positivity, fun x hx => ?_⟩
  have h1 : |f x| ≤ Cf * (1 + x) ^ max nf ng :=
    (hfb x hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (le_max_left nf ng)) hCf.le)
  have h2 : |g x| ≤ Cg * (1 + x) ^ max nf ng :=
    (hgb x hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (le_max_right nf ng)) hCg.le)
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ Cf * (1 + x) ^ max nf ng + Cg * (1 + x) ^ max nf ng := add_le_add h1 h2
    _ = (Cf + Cg) * (1 + x) ^ max nf ng := by ring

end ClosureHwSmoothedAbelRankStageAux

open ClosureHwSmoothedAbelRankStageAux in
theorem Conjectures.Bsd.ClosureHwSmoothedAbelRankStage : ((∀ f : ℝ → ℝ, Continuous f → Conjectures.Bsd.SeedTests.Window.polyBound f →
    let B : ℝ → ℝ := fun T => ∫ t in (0:ℝ)..T, f t;
    (Continuous B ∧ Conjectures.Bsd.SeedTests.Window.polyBound B ∧
      (∀ z : ℂ, 0 < z.re →
        MeasureTheory.IntegrableOn (fun t : ℝ => Complex.exp (-z*(t : ℂ)) * (f t : ℂ))
          (Set.Ioi (0:ℝ)) ∧
        MeasureTheory.IntegrableOn (fun t : ℝ => Complex.exp (-z*(t : ℂ)) * (B t : ℂ))
          (Set.Ioi (0:ℝ)) ∧
        ContinuedLaplaceAux.CLap f z = z * ContinuedLaplaceAux.CLap B z)) ∧
    (∀ a : ℝ,
      (∀ ε : ℝ, 0 < ε → Filter.Eventually (fun T : ℝ => B T ≤ (a+ε)*T) Filter.atTop) →
      ∀ ε : ℝ, 0 < ε →
        Filter.Eventually (fun σ : ℝ =>
          σ * Conjectures.Bsd.SeedTests.Window.lap f σ ≤ a+ε)
          (nhdsWithin (0:ℝ) (Set.Ioi 0))) ∧
    (∀ a : ℝ, Filter.Tendsto (fun T : ℝ => B T/T) Filter.atTop (nhds a) →
      ∀ C ε : ℝ, 1 ≤ C → 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ C*z.re →
          ‖z‖ < δ → ‖z * ContinuedLaplaceAux.CLap f z - (a : ℂ)‖ ≤ ε)) ∧
  (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (r : ℕ),
    let w : ℝ := Conjectures.Bsd.SeedTests.Window.width;
    let K1 : ℝ → ℝ := fun d =>
      ∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d).filter (fun q => q.2 = false),
        Conjectures.Bsd.SeedTests.Window.weight q *
        Conjectures.Bsd.SeedTests.Window.tent (d-Conjectures.Bsd.SeedTests.Window.shift q) *
        (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q));
    let K2 : ℝ → ℝ := fun d =>
      ∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d).filter (fun q => q.2 = true),
        Conjectures.Bsd.SeedTests.Window.weight q *
        Conjectures.Bsd.SeedTests.Window.tent (d-Conjectures.Bsd.SeedTests.Window.shift q) *
        (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q));
    let B1 : ℝ → ℝ := fun T => ∫ t in (0:ℝ)..T, K1 t;
    Conjectures.Bsd.SeedTests.Window.polyBound K1 →
    Conjectures.Bsd.SeedTests.Window.polyBound K2 →
    (∀ a : ℝ, a < (r : ℝ)-1/2 →
      Filter.Eventually (fun T : ℝ => B1 T ≤ -(w^2)*a*T) Filter.atTop) →
    Filter.Tendsto (fun σ : ℝ => σ * Conjectures.Bsd.SeedTests.Window.lap K2 σ)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (-(w^2)/2)) →
    Continuous K1 ∧ Continuous K2 ∧
    (∀ d : ℝ, Conjectures.Bsd.SeedTests.Window.K S θ d = K1 d + K2 d) ∧
    Conjectures.Bsd.SeedTests.Window.RadialScores S θ r)) := by
  constructor
  · intro f hf hpoly
    dsimp only
    have hBcont : Continuous (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) :=
      intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
    have hBpoly : Conjectures.Bsd.SeedTests.Window.polyBound
        (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) :=
      polyBound_primitive hpoly
    refine ⟨⟨hBcont, hBpoly, fun z hz => ?_⟩, ?_, ?_⟩
    · exact ⟨integrableOn_exp_neg_mul_complex hf hpoly hz,
        integrableOn_exp_neg_mul_complex hBcont hBpoly hz,
        cLap_eq_mul_cLap_primitive hf hpoly hz⟩
    · intro a hB ε hε
      exact real_abel_upper hf hpoly a hB ε hε
    · intro a hlim C ε hC hε
      exact complex_abel_cone hf hpoly a hlim C ε hC hε
  · intro S θ r
    dsimp only
    intro hpoly1 hpoly2 hB1 hK2lim
    let w : ℝ := Conjectures.Bsd.SeedTests.Window.width
    let K1 : ℝ → ℝ := fun d =>
      ∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d).filter (fun q => q.2 = false),
        Conjectures.Bsd.SeedTests.Window.weight q *
        Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
        (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))
    let K2 : ℝ → ℝ := fun d =>
      ∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S d).filter (fun q => q.2 = true),
        Conjectures.Bsd.SeedTests.Window.weight q *
        Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
        (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q))
    have hcont1 : Continuous K1 := continuous_filtered_kernel S θ false
    have hcont2 : Continuous K2 := continuous_filtered_kernel S θ true
    have hsplit : ∀ d : ℝ, Conjectures.Bsd.SeedTests.Window.K S θ d = K1 d + K2 d := by
      intro d
      unfold Conjectures.Bsd.SeedTests.Window.K Conjectures.Bsd.SeedTests.Window.kernel
      have hpart := (Finset.sum_filter_add_sum_filter_not
        (Conjectures.Bsd.SeedTests.Window.patch S d) (fun q => q.2 = false)
        (fun q => Conjectures.Bsd.SeedTests.Window.weight q *
          Conjectures.Bsd.SeedTests.Window.tent (d - Conjectures.Bsd.SeedTests.Window.shift q) *
          (2 * Real.cos (Conjectures.Bsd.SeedTests.Window.ppAngle θ q)))).symm
      rw [hpart]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q
      simp
    refine ⟨hcont1, hcont2, hsplit, ?_⟩
    refine ⟨?_, ?_⟩
    · have hadd : Conjectures.Bsd.SeedTests.Window.polyBound (fun d => K1 d + K2 d) :=
        polyBound_add hpoly1 hpoly2
      have hfun : Conjectures.Bsd.SeedTests.Window.K S θ = fun d => K1 d + K2 d := funext hsplit
      rw [hfun]
      exact hadd
    · intro c hc
      have hwpos : 0 < w := Conjectures.Bsd.SeedTests.Window.width_pos
      have hw2pos : 0 < w ^ 2 := sq_pos_of_pos hwpos
      have hrc : 0 < (r : ℝ) - c := sub_pos.mpr hc
      have hB1_abel : ∀ ε : ℝ, 0 < ε →
          Filter.Eventually (fun T : ℝ =>
            (∫ t in (0 : ℝ)..T, K1 t) ≤ (-(w ^ 2) * ((r : ℝ) - 1 / 2) + ε) * T) Filter.atTop := by
        intro ε hε
        let a : ℝ := ((r : ℝ) - 1 / 2) - ε / w ^ 2
        have ha : a < (r : ℝ) - 1 / 2 := by
          dsimp [a]
          have : 0 < ε / w ^ 2 := div_pos hε hw2pos
          linarith
        filter_upwards [hB1 a ha] with T hT
        have heq : -(w ^ 2) * a = -(w ^ 2) * ((r : ℝ) - 1 / 2) + ε := by
          dsimp [a]
          field_simp [hw2pos.ne']
          ring
        rwa [heq] at hT
      have hK1_ev := real_abel_upper hcont1 hpoly1 (-(w ^ 2) * ((r : ℝ) - 1 / 2)) hB1_abel
        (w ^ 2 * ((r : ℝ) - c) / 2) (by positivity)
      have hK2_ev : Filter.Eventually (fun σ : ℝ =>
          σ * Conjectures.Bsd.SeedTests.Window.lap K2 σ ≤ -(w ^ 2) / 2 + w ^ 2 * ((r : ℝ) - c) / 3)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
        have hopen : Set.Iio (-(w ^ 2) / 2 + w ^ 2 * ((r : ℝ) - c) / 3) ∈
            nhds (-(w ^ 2) / 2) :=
          Iio_mem_nhds (by nlinarith)
        filter_upwards [hK2lim.eventually hopen] with σ hσ
        exact le_of_lt hσ
      filter_upwards [self_mem_nhdsWithin, hK1_ev, hK2_ev] with σ hσpos h1 h2
      have hlap_add : Conjectures.Bsd.SeedTests.Window.lap (Conjectures.Bsd.SeedTests.Window.K S θ) σ =
          Conjectures.Bsd.SeedTests.Window.lap K1 σ + Conjectures.Bsd.SeedTests.Window.lap K2 σ := by
        unfold Conjectures.Bsd.SeedTests.Window.lap
        have hi1 := integrableOn_exp_neg_mul_real hcont1 hpoly1 hσpos
        have hi2 := integrableOn_exp_neg_mul_real hcont2 hpoly2 hσpos
        rw [← MeasureTheory.integral_add hi1 hi2]
        congr 1; ext t
        rw [hsplit t]; ring
      rw [hlap_add, left_distrib]
      nlinarith [hw2pos, hrc]
