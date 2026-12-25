import Mathlib

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set
open scoped Classical

def B1 (a : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 1
  else (Complex.exp ((a : ℂ) * z) - Complex.exp (-(a : ℂ) * z)) / (2 * (a : ℂ) * z)

lemma B1_zero (a : ℝ) : B1 a 0 = 1 := if_pos rfl

lemma B1_neg (a : ℝ) (z : ℂ) : B1 a (-z) = B1 a z := by
  unfold B1
  by_cases hz : z = 0
  · simp [hz]
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    simp only [hnz, hz, ↓reduceIte, mul_neg, neg_mul, neg_neg]
    ring

lemma B1_eq_avg_integral {a : ℝ} (ha : 0 < a) (z : ℂ) :
    B1 a z = (1 / (2 * (a : ℂ))) * ∫ u in (-a)..a, Complex.exp (z * (u : ℂ)) := by
  unfold B1
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    push_cast; field_simp; ring
  · simp only [hz, ↓reduceIte]
    have hd : ∀ u ∈ Set.uIcc (-a) a,
        HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ)) / z) (Complex.exp (z * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => z * (x : ℂ)) z u := by
        simpa using h1.const_mul z
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ))) (Complex.exp (z * (u : ℂ)) * z) u :=
        h2.cexp
      exact (h3.div_const z).congr_deriv (mul_div_cancel_right₀ _ hz)
    have hcont : Continuous (fun u : ℝ => Complex.exp (z * (u : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (-a) a)]
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [Complex.ofReal_neg, show z * (a : ℂ) = (a : ℂ) * z by ring,
      show z * -(a : ℂ) = -(a : ℂ) * z by ring]
    field_simp

lemma B1_analyticAt {a : ℝ} (ha : 0 < a) (z : ℂ) : AnalyticAt ℂ (B1 a) z := by
  by_cases hz : z = 0
  · subst hz
    have h1 : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (B1 a) w := fun w hw => by
      have heq : B1 a =ᶠ[𝓝 w] fun s =>
          (Complex.exp ((a : ℂ) * s) - Complex.exp (-(a : ℂ) * s)) / (2 * (a : ℂ) * s) := by
        filter_upwards [eventually_ne_nhds hw] with s hs; unfold B1; exact if_neg hs
      have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hd : DifferentiableAt ℂ
          (fun s => (Complex.exp ((a : ℂ) * s) - Complex.exp (-(a : ℂ) * s)) / (2 * (a : ℂ) * s)) w := by
        have hlin1 : DifferentiableAt ℂ (fun s : ℂ => (a : ℂ) * s) w := differentiableAt_id.const_mul _
        have hlin2 : DifferentiableAt ℂ (fun s : ℂ => -(a : ℂ) * s) w := differentiableAt_id.const_mul _
        have hden : DifferentiableAt ℂ (fun s : ℂ => 2 * (a : ℂ) * s) w := differentiableAt_id.const_mul _
        exact (hlin1.cexp.sub hlin2.cexp).div hden (mul_ne_zero (mul_ne_zero (by norm_num) ha0) hw)
      exact hd.congr_of_eventuallyEq heq
    have hcont : ContinuousAt (B1 a) 0 := by
      have hderiv := (Complex.hasDerivAt_exp (0 : ℂ))
      have hlim : Tendsto (fun w : ℂ =>
          ((Complex.exp ((a : ℂ) * w) - 1) / ((a : ℂ) * w) +
            (Complex.exp (-(a : ℂ) * w) - 1) / (-(a : ℂ) * w)) / 2) (𝓝[≠] 0) (𝓝 1) := by
        have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        have hslope : Tendsto (fun u : ℂ => (Complex.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
          have := hderiv.tendsto_slope_zero
          simpa [slope_def_field, Complex.exp_zero, div_eq_inv_mul] using this
        have hid : Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        have ht1 : Tendsto (fun w : ℂ => (a : ℂ) * w) (𝓝[≠] 0) (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using tendsto_const_nhds.mul hid)
            (by filter_upwards [self_mem_nhdsWithin] with w hw; exact mul_ne_zero ha0 hw)
        have ht2 : Tendsto (fun w : ℂ => -(a : ℂ) * w) (𝓝[≠] 0) (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (tendsto_const_nhds (x := -(a : ℂ))).mul hid)
            (by filter_upwards [self_mem_nhdsWithin] with w hw; exact mul_ne_zero (neg_ne_zero.mpr ha0) hw)
        have := ((hslope.comp ht1).add (hslope.comp ht2)).div_const 2
        simpa using this
      have heq_f : ∀ w : ℂ, w ≠ 0 → B1 a w =
          ((Complex.exp ((a : ℂ) * w) - 1) / ((a : ℂ) * w) +
            (Complex.exp (-(a : ℂ) * w) - 1) / (-(a : ℂ) * w)) / 2 := fun w hw => by
        have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
        unfold B1; rw [if_neg hw]; field_simp; ring
      have hlimB : Tendsto (B1 a) (𝓝[≠] 0) (𝓝 1) :=
        hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (heq_f w hw).symm)
      rw [ContinuousAt, B1_zero]
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      rcases Metric.tendsto_nhdsWithin_nhds.mp hlimB ε hε with ⟨δ, hδ, hδ'⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with w hw
      by_cases hw0 : w = 0
      · subst hw0; simp [B1_zero, hε]
      · exact hδ' hw0 (Metric.mem_ball.mp hw)
    exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (by filter_upwards [self_mem_nhdsWithin] with w hw; exact h1 w hw) hcont
  · have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hd : DifferentiableOn ℂ (B1 a) ({(0 : ℂ)}ᶜ) := fun w hw => by
      have hw0 : w ≠ 0 := hw
      have heq : B1 a =ᶠ[𝓝 w] fun s =>
          (Complex.exp ((a : ℂ) * s) - Complex.exp (-(a : ℂ) * s)) / (2 * (a : ℂ) * s) := by
        filter_upwards [eventually_ne_nhds hw0] with s hs; unfold B1; exact if_neg hs
      have hdw : DifferentiableAt ℂ
          (fun s => (Complex.exp ((a : ℂ) * s) - Complex.exp (-(a : ℂ) * s)) / (2 * (a : ℂ) * s)) w := by
        have hlin1 : DifferentiableAt ℂ (fun s : ℂ => (a : ℂ) * s) w := differentiableAt_id.const_mul _
        have hlin2 : DifferentiableAt ℂ (fun s : ℂ => -(a : ℂ) * s) w := differentiableAt_id.const_mul _
        have hden : DifferentiableAt ℂ (fun s : ℂ => 2 * (a : ℂ) * s) w := differentiableAt_id.const_mul _
        exact (hlin1.cexp.sub hlin2.cexp).div hden (mul_ne_zero (mul_ne_zero (by norm_num) ha0) hw0)
      exact (hdw.congr_of_eventuallyEq heq).differentiableWithinAt
    exact hd.analyticOnNhd isOpen_compl_singleton z hz

lemma norm_B1_le {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ‖B1 a z‖ ≤ 2 * Real.exp (a * |z.re|) / (1 + a * ‖z‖) := by
  have h1 : ‖B1 a z‖ ≤ Real.exp (a * |z.re|) := by
    rw [B1_eq_avg_integral ha z, norm_mul, norm_div, norm_one, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hint : ‖∫ u in (-a)..a, Complex.exp (z * (u : ℂ))‖ ≤ (2 * a) * Real.exp (a * |z.re|) := by
      calc ‖∫ u in (-a)..a, Complex.exp (z * (u : ℂ))‖
          ≤ ∫ u in (-a)..a, ‖Complex.exp (z * (u : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ _u in (-a)..a, Real.exp (a * |z.re|) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (Continuous.intervalIntegrable (by fun_prop) (-a) a)
              (Continuous.intervalIntegrable continuous_const (-a) a) fun u hu => ?_
            rw [Complex.norm_exp]
            apply Real.exp_le_exp.mpr
            have hre : (z * (u : ℂ)).re = z.re * u := by simp
            rw [hre]
            calc z.re * u ≤ |z.re * u| := le_abs_self _
              _ = |z.re| * |u| := abs_mul _ _
              _ ≤ |z.re| * a := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hu.1, hu.2⟩) (abs_nonneg _)
              _ = a * |z.re| := mul_comm _ _
        _ = (2 * a) * Real.exp (a * |z.re|) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc 1 / (2 * a) * ‖∫ u in (-a)..a, Complex.exp (z * (u : ℂ))‖
        ≤ 1 / (2 * a) * ((2 * a) * Real.exp (a * |z.re|)) := by gcongr
      _ = Real.exp (a * |z.re|) := by field_simp
  have h2 : a * ‖z‖ * ‖B1 a z‖ ≤ Real.exp (a * |z.re|) := by
    by_cases hz : z = 0
    · subst hz; simp
    · unfold B1; rw [if_neg hz, norm_div, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        Complex.norm_real, Real.norm_of_nonneg ha.le]
      have hnum : ‖Complex.exp ((a : ℂ) * z) - Complex.exp (-(a : ℂ) * z)‖ ≤ 2 * Real.exp (a * |z.re|) := by
        calc ‖Complex.exp ((a : ℂ) * z) - Complex.exp (-(a : ℂ) * z)‖
            ≤ ‖Complex.exp ((a : ℂ) * z)‖ + ‖Complex.exp (-(a : ℂ) * z)‖ := norm_sub_le _ _
          _ = Real.exp (a * z.re) + Real.exp (-a * z.re) := by
              rw [Complex.norm_exp, Complex.norm_exp]; congr 2 <;> simp
          _ ≤ Real.exp (a * |z.re|) + Real.exp (a * |z.re|) := add_le_add
              (Real.exp_le_exp.mpr (by nlinarith [le_abs_self z.re]))
              (Real.exp_le_exp.mpr (by nlinarith [neg_le_abs z.re]))
          _ = 2 * Real.exp (a * |z.re|) := by ring
      have hpos : 0 < a * ‖z‖ := mul_pos ha (norm_pos_iff.mpr hz)
      have heq : a * ‖z‖ * (‖Complex.exp ((a : ℂ) * z) - Complex.exp (-(a : ℂ) * z)‖ / (2 * a * ‖z‖)) =
          ‖Complex.exp ((a : ℂ) * z) - Complex.exp (-(a : ℂ) * z)‖ / 2 := by field_simp
      rw [heq]; linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma norm_B1_sub_one_le {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : a * ‖z‖ ≤ 1) :
    ‖B1 a z - 1‖ ≤ a ^ 2 * ‖z‖ ^ 2 := by
  rw [B1_eq_avg_integral ha z]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h1_eq : (1 : ℂ) = (1 / (2 * (a : ℂ))) * ∫ u in (-a)..a, (1 + z * (u : ℂ)) := by
    have hlin : ∫ u in (-a)..a, (u : ℂ) = 0 := by
      have hd : ∀ u ∈ Set.uIcc (-a) a,
          HasDerivAt (fun x : ℝ => ((x : ℂ) ^ 2) / 2) (u : ℂ) u := fun u _ => by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        exact ((h1.pow 2).div_const (2 : ℂ)).congr_deriv (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable continuous_const _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hlin, mul_zero, add_zero,
      Complex.real_smul]
    push_cast; field_simp; ring
  have hdiff : (1 / (2 * (a : ℂ))) * (∫ u in (-a)..a, Complex.exp (z * (u : ℂ))) - 1 =
      (1 / (2 * (a : ℂ))) * ∫ u in (-a)..a, (Complex.exp (z * (u : ℂ)) - (1 + z * (u : ℂ))) := by
    nth_rw 2 [h1_eq]
    rw [← mul_sub, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) (-a) a)
      (Continuous.intervalIntegrable (by fun_prop) (-a) a)]
  rw [hdiff, norm_mul, norm_div, norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hint : ‖∫ u in (-a)..a, (Complex.exp (z * (u : ℂ)) - (1 + z * (u : ℂ)))‖ ≤
      (2 * a) * (a ^ 2 * ‖z‖ ^ 2) := by
    calc ‖∫ u in (-a)..a, (Complex.exp (z * (u : ℂ)) - (1 + z * (u : ℂ)))‖
        ≤ ∫ u in (-a)..a, ‖Complex.exp (z * (u : ℂ)) - (1 + z * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ _u in (-a)..a, (a ^ 2 * ‖z‖ ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (Continuous.intervalIntegrable (by fun_prop) (-a) a)
            (Continuous.intervalIntegrable continuous_const (-a) a) fun u hu => ?_
          have hzu : ‖z * (u : ℂ)‖ ≤ a * ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm a]
            exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hu.1, hu.2⟩) (norm_nonneg _)
          have hb := Complex.exp_bound (x := z * (u : ℂ)) (n := 2) (by linarith) (by norm_num)
          have hsum2 : (∑ m ∈ Finset.range 2, (z * (u : ℂ)) ^ m / (m.factorial : ℂ)) = 1 + z * (u : ℂ) := by
            simp [Finset.sum_range_succ]
          rw [hsum2] at hb
          have hcoeff : ((2 : ℕ).succ : ℝ) * (((2 : ℕ).factorial * (2 : ℕ) : ℝ))⁻¹ = 3 / 4 := by
            norm_num [Nat.factorial]
          rw [hcoeff] at hb
          calc ‖Complex.exp (z * (u : ℂ)) - (1 + z * (u : ℂ))‖
              ≤ ‖z * (u : ℂ)‖ ^ 2 * (3 / 4) := hb
            _ ≤ (a * ‖z‖) ^ 2 * 1 := by
                nlinarith [pow_le_pow_left₀ (norm_nonneg _) hzu 2]
            _ = a ^ 2 * ‖z‖ ^ 2 := by ring
      _ = (2 * a) * (a ^ 2 * ‖z‖ ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc 1 / (2 * a) * ‖∫ u in (-a)..a, (Complex.exp (z * (u : ℂ)) - (1 + z * (u : ℂ)))‖
      ≤ 1 / (2 * a) * ((2 * a) * (a ^ 2 * ‖z‖ ^ 2)) := by gcongr
    _ = a ^ 2 * ‖z‖ ^ 2 := by field_simp

private lemma rect_integral_inv_eq {ε : ℝ} (hε : 0 < ε) :
    (∫ x in (-ε)..ε, (1 / ((x : ℂ) - (ε : ℂ) * Complex.I))) -
    (∫ x in (-ε)..ε, (1 / ((x : ℂ) + (ε : ℂ) * Complex.I))) +
    Complex.I * (∫ y in (-ε)..ε, (1 / ((ε : ℂ) + (y : ℂ) * Complex.I))) -
    Complex.I * (∫ y in (-ε)..ε, (1 / (-(ε : ℂ) + (y : ℂ) * Complex.I))) =
      2 * Real.pi * Complex.I := by
  have hatan : ∫ t in (-ε)..ε, ε / (t ^ 2 + ε ^ 2) = Real.pi / 2 := by
    have hd : ∀ t ∈ Set.uIcc (-ε) ε,
        HasDerivAt (fun x : ℝ => Real.arctan (x / ε)) (ε / (t ^ 2 + ε ^ 2)) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
      have h2 := (Real.hasDerivAt_arctan (t / ε)).comp t h1
      exact h2.congr_deriv (by field_simp; ring)
    have hcd : Continuous (fun t : ℝ => t ^ 2 + ε ^ 2) := (continuous_pow 2).add continuous_const
    have hne : ∀ t : ℝ, t ^ 2 + ε ^ 2 ≠ 0 := fun t => ne_of_gt (by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.div hcd hne).intervalIntegrable (-ε) ε)]
    rw [div_self hε.ne', neg_div, div_self hε.ne', Real.arctan_neg, Real.arctan_one]
    ring
  have hodd : ∫ t in (-ε)..ε, t / (t ^ 2 + ε ^ 2) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -ε) (b := ε) (fun t : ℝ => t / (t ^ 2 + ε ^ 2))
    simp only [neg_neg] at h
    have h2 : ∫ t in (-ε)..ε, (-t) / ((-t) ^ 2 + ε ^ 2) = -(∫ t in (-ε)..ε, t / (t ^ 2 + ε ^ 2)) := by
      have heq : (fun t : ℝ => (-t) / ((-t) ^ 2 + ε ^ 2)) = fun t => -(t / (t ^ 2 + ε ^ 2)) := by
        ext t; ring
      rw [heq, intervalIntegral.integral_neg]
    linarith
  have hcd : Continuous (fun t : ℝ => t ^ 2 + ε ^ 2) := (continuous_pow 2).add continuous_const
  have hne : ∀ t : ℝ, t ^ 2 + ε ^ 2 ≠ 0 := fun t => ne_of_gt (by positivity)
  have hi_x : IntervalIntegrable (fun x : ℝ => ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ)) volume (-ε) ε :=
    (Complex.continuous_ofReal.comp (continuous_id.div hcd hne)).intervalIntegrable (-ε) ε
  have hi_ε : IntervalIntegrable (fun x : ℝ => ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ)) volume (-ε) ε :=
    (Complex.continuous_ofReal.comp (continuous_const.div hcd hne)).intervalIntegrable (-ε) ε
  have hbot : ∫ x in (-ε)..ε, (1 / ((x : ℂ) - (ε : ℂ) * Complex.I)) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hcongr : ∀ x : ℝ, (1 : ℂ) / ((x : ℂ) - (ε : ℂ) * Complex.I) =
        ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) + Complex.I * ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := fun x => by
      have hden : (x : ℂ) - (ε : ℂ) * Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have hdc : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (hne x)
      push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add hi_x (hi_ε.const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, hodd, hatan]
    simp; ring
  have htop : ∫ x in (-ε)..ε, (1 / ((x : ℂ) + (ε : ℂ) * Complex.I)) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    have hcongr : ∀ x : ℝ, (1 : ℂ) / ((x : ℂ) + (ε : ℂ) * Complex.I) =
        ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) - Complex.I * ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := fun x => by
      have hden : (x : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have hdc : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (hne x)
      push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_sub hi_x (hi_ε.const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, hodd, hatan]
    simp; ring
  have hright : ∫ y in (-ε)..ε, (1 / ((ε : ℂ) + (y : ℂ) * Complex.I)) = ((Real.pi / 2 : ℝ) : ℂ) := by
    have hcongr : ∀ y : ℝ, (1 : ℂ) / ((ε : ℂ) + (y : ℂ) * Complex.I) =
        ((ε / (y ^ 2 + ε ^ 2) : ℝ) : ℂ) - Complex.I * ((y / (y ^ 2 + ε ^ 2) : ℝ) : ℂ) := fun y => by
      have hden : (ε : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hdc : (y : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (hne y)
      push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_sub hi_ε (hi_x.const_mul Complex.I),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, hodd, hatan]
    simp
  have hleft : ∫ y in (-ε)..ε, (1 / (-(ε : ℂ) + (y : ℂ) * Complex.I)) = -((Real.pi / 2 : ℝ) : ℂ) := by
    have hcongr : ∀ y : ℝ, (1 : ℂ) / (-(ε : ℂ) + (y : ℂ) * Complex.I) =
        -((ε / (y ^ 2 + ε ^ 2) : ℝ) : ℂ) - Complex.I * ((y / (y ^ 2 + ε ^ 2) : ℝ) : ℂ) := fun y => by
      have hden : -(ε : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hdc : (y : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (hne y)
      push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
    simp_rw [hcongr]
    have hi_neg : IntervalIntegrable (fun y : ℝ => -((ε / (y ^ 2 + ε ^ 2) : ℝ) : ℂ)) volume (-ε) ε := hi_ε.neg
    rw [intervalIntegral.integral_sub hi_neg (hi_x.const_mul Complex.I),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hodd, hatan]
    simp
  rw [hbot, htop, hright, hleft]; push_cast; ring

lemma rect_residue_at_zero {f : ℂ → ℂ} {a b c d : ℝ} (ha : a < 0) (hb : 0 < b)
    (hc : c < 0) (hd : 0 < d) (r : ℂ)
    (hdiff : ∀ z ∈ Set.uIcc a b ×ℂ Set.uIcc c d, z ≠ 0 → DifferentiableAt ℂ f z)
    (hres : ContinuousAt (fun z => f z - r / z) 0) :
    (∫ x in a..b, f (x + c * Complex.I)) - (∫ x in a..b, f (x + d * Complex.I)) +
    Complex.I * (∫ y in c..d, f (b + y * Complex.I)) -
    Complex.I * (∫ y in c..d, f (a + y * Complex.I)) = 2 * Real.pi * Complex.I * r := by
  let rect := fun (x1 x2 y1 y2 : ℝ) =>
    (∫ x in x1..x2, f (x + y1 * Complex.I)) - (∫ x in x1..x2, f (x + y2 * Complex.I)) +
    Complex.I * (∫ y in y1..y2, f (x2 + y * Complex.I)) -
    Complex.I * (∫ y in y1..y2, f (x1 + y * Complex.I))
  have hsq_eq : ∀ ε : ℝ, 0 < ε → ε < min (-a) (min b (min (-c) d)) →
      rect a b c d = rect (-ε) ε (-ε) ε := by
    intro ε hε hεlt
    have haε : a < -ε := by linarith [lt_of_lt_of_le hεlt (min_le_left _ _)]
    have hεb : ε < b := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
    have hcε : c < -ε := by linarith [lt_of_lt_of_le hεlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
    have hεd : ε < d := lt_of_lt_of_le hεlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hzero : ∀ x1 x2 y1 y2 : ℝ, x1 ≤ x2 → y1 ≤ y2 →
        (∀ z ∈ Set.uIcc x1 x2 ×ℂ Set.uIcc y1 y2, z ∈ Set.uIcc a b ×ℂ Set.uIcc c d ∧ z ≠ 0) →
        rect x1 x2 y1 y2 = 0 := by
      intro x1 x2 y1 y2 hx hy hmem
      unfold rect
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x1 + y1 * Complex.I) (x2 + y2 * Complex.I)
        (fun z hz => (hdiff z (hmem z (by simpa using hz)).1 (hmem z (by simpa using hz)).2).differentiableWithinAt)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, mul_im, add_im, zero_add] at h0
      rw [show (∫ y in y1..y2, f (x2 + y * Complex.I)) = ∫ y in y1..y2, f (x2 + y * Complex.I) from rfl]
      linear_combination h0
    have hR1 : rect a (-ε) c d = 0 := hzero a (-ε) c d haε.le (by linarith) fun z hz => by
      simp only [Complex.mem_reProdIm, Set.uIcc_of_le haε.le, Set.uIcc_of_le (by linarith : c ≤ d)] at hz
      refine ⟨by simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : a ≤ b),
        Set.uIcc_of_le (by linarith : c ≤ d)]; exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩,
        fun h0 => by have := congrArg Complex.re h0; simp at this; linarith [hz.1.2]⟩
    have hR2 : rect ε b c d = 0 := hzero ε b c d hεb.le (by linarith) fun z hz => by
      simp only [Complex.mem_reProdIm, Set.uIcc_of_le hεb.le, Set.uIcc_of_le (by linarith : c ≤ d)] at hz
      refine ⟨by simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : a ≤ b),
        Set.uIcc_of_le (by linarith : c ≤ d)]; exact ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩,
        fun h0 => by have := congrArg Complex.re h0; simp at this; linarith [hz.1.1]⟩
    have hR3 : rect (-ε) ε c (-ε) = 0 := hzero (-ε) ε c (-ε) (by linarith) hcε.le fun z hz => by
      simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : -ε ≤ ε), Set.uIcc_of_le hcε.le] at hz
      refine ⟨by simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : a ≤ b),
        Set.uIcc_of_le (by linarith : c ≤ d)]; exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        ⟨hz.2.1, by linarith [hz.2.2]⟩⟩,
        fun h0 => by have := congrArg Complex.im h0; simp at this; linarith [hz.2.2]⟩
    have hR4 : rect (-ε) ε ε d = 0 := hzero (-ε) ε ε d (by linarith) hεd.le fun z hz => by
      simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : -ε ≤ ε), Set.uIcc_of_le hεd.le] at hz
      refine ⟨by simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : a ≤ b),
        Set.uIcc_of_le (by linarith : c ≤ d)]; exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        ⟨by linarith [hz.2.1], hz.2.2⟩⟩,
        fun h0 => by have := congrArg Complex.im h0; simp at this; linarith [hz.2.1]⟩
    have hint_h : ∀ y : ℝ, y ∈ Set.Icc c d → y ≠ 0 →
        ∀ x1 x2 : ℝ, a ≤ x1 → x1 ≤ x2 → x2 ≤ b →
        IntervalIntegrable (fun x : ℝ => f (x + y * Complex.I)) volume x1 x2 := fun y hy hyn x1 x2 h1 h2 h3 =>
      ContinuousOn.intervalIntegrable fun x hx => by
        rw [Set.uIcc_of_le h2] at hx
        have hmem : (x : ℂ) + (y : ℂ) * Complex.I ∈ Set.uIcc a b ×ℂ Set.uIcc c d := by
          simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : a ≤ b),
            Set.uIcc_of_le (by linarith : c ≤ d), add_re, ofReal_re, mul_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
          exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy⟩
        have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => hyn (by have := congrArg Complex.im h0; simpa using this)
        exact ((hdiff _ hmem hne).continuousAt.comp
          (f := fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I)
          (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
    have hint_v : ∀ x : ℝ, x ∈ Set.Icc a b → x ≠ 0 →
        ∀ y1 y2 : ℝ, c ≤ y1 → y1 ≤ y2 → y2 ≤ d →
        IntervalIntegrable (fun y : ℝ => f (x + y * Complex.I)) volume y1 y2 := fun x hx hxn y1 y2 h1 h2 h3 =>
      ContinuousOn.intervalIntegrable fun y hy => by
        rw [Set.uIcc_of_le h2] at hy
        have hmem : (x : ℂ) + (y : ℂ) * Complex.I ∈ Set.uIcc a b ×ℂ Set.uIcc c d := by
          simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : a ≤ b),
            Set.uIcc_of_le (by linarith : c ≤ d), add_re, ofReal_re, mul_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
          exact ⟨hx, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
        have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => hxn (by have := congrArg Complex.re h0; simpa using this)
        exact ((hdiff _ hmem hne).continuousAt.comp
          (f := fun v : ℝ => (x : ℂ) + (v : ℂ) * Complex.I)
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
    have hsplit_h : ∀ y ∈ Set.Icc c d, y ≠ 0 →
        ∫ x in a..b, f (x + y * Complex.I) =
          (∫ x in a..(-ε), f (x + y * Complex.I)) + (∫ x in (-ε)..ε, f (x + y * Complex.I)) +
          (∫ x in ε..b, f (x + y * Complex.I)) := fun y hy hyn => by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint_h y hy hyn a (-ε) le_rfl haε.le (by linarith))
        (hint_h y hy hyn (-ε) ε haε.le (by linarith) hεb.le),
        intervalIntegral.integral_add_adjacent_intervals (hint_h y hy hyn a ε le_rfl (by linarith) hεb.le)
        (hint_h y hy hyn ε b (by linarith) hεb.le le_rfl)]
    have hsplit_v : ∀ x ∈ Set.Icc a b, x ≠ 0 →
        ∫ y in c..d, f (x + y * Complex.I) =
          (∫ y in c..(-ε), f (x + y * Complex.I)) + (∫ y in (-ε)..ε, f (x + y * Complex.I)) +
          (∫ y in ε..d, f (x + y * Complex.I)) := fun x hx hxn => by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint_v x hx hxn c (-ε) le_rfl hcε.le (by linarith))
        (hint_v x hx hxn (-ε) ε hcε.le (by linarith) hεd.le),
        intervalIntegral.integral_add_adjacent_intervals (hint_v x hx hxn c ε le_rfl (by linarith) hεd.le)
        (hint_v x hx hxn ε d (by linarith) hεd.le le_rfl)]
    unfold rect at hR1 hR2 hR3 hR4 ⊢
    rw [hsplit_v (-ε) ⟨by linarith, by linarith⟩ (neg_ne_zero.mpr hε.ne'),
        hsplit_v a ⟨le_rfl, by linarith⟩ ha.ne] at hR1
    rw [hsplit_v ε ⟨by linarith, by linarith⟩ hε.ne',
        hsplit_v b ⟨by linarith, le_rfl⟩ hb.ne'] at hR2
    rw [hsplit_h c ⟨le_rfl, by linarith⟩ hc.ne, hsplit_h d ⟨by linarith, le_rfl⟩ hd.ne',
        hsplit_v b ⟨by linarith, le_rfl⟩ hb.ne', hsplit_v a ⟨le_rfl, by linarith⟩ ha.ne]
    linear_combination hR1 + hR2 + hR3 + hR4
  let ε0 := min (-a) (min b (min (-c) d)) / 2
  have hmin_pos : 0 < min (-a) (min b (min (-c) d)) :=
    lt_min (by linarith) (lt_min hb (lt_min (by linarith) hd))
  have hε0 : 0 < ε0 := half_pos hmin_pos
  let g : ℂ → ℂ := fun z => f z - r / z
  have hlim : Tendsto (fun ε : ℝ => rect (-ε) ε (-ε) ε) (𝓝[>] 0) (𝓝 (2 * Real.pi * Complex.I * r)) := by
    have hbound : ∃ M : ℝ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball (0 : ℂ) δ, ‖g z‖ ≤ M := by
      have hcb := hres.norm.eventually (Iio_mem_nhds (show ‖g 0‖ < ‖g 0‖ + 1 by linarith))
      rcases Metric.mem_nhds_iff.mp hcb with ⟨δ, hδ, hsub⟩
      exact ⟨‖g 0‖ + 1, by positivity, δ, hδ, fun z hz => le_of_lt (hsub hz)⟩
    obtain ⟨M, hM, δ, hδ, hgb⟩ := hbound
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    refine ⟨min (min ε0 (δ / 2)) (η / (8 * M + 1)), by positivity, fun ε hεpos hεdist => ?_⟩
    rw [Set.mem_Ioi] at hεpos
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos] at hεdist
    have hε_lt_ε0 : ε < ε0 := lt_of_lt_of_le hεdist ((min_le_left _ _).trans (min_le_left _ _))
    have hε_lt_δ : ε < δ / 2 := lt_of_lt_of_le hεdist ((min_le_left _ _).trans (min_le_right _ _))
    have hε_lt_η : ε < η / (8 * M + 1) := lt_of_lt_of_le hεdist (min_le_right _ _)
    have hε_in : ε < min (-a) (min b (min (-c) d)) := by unfold ε0 at hε_lt_ε0; linarith
    have hrect_g : rect (-ε) ε (-ε) ε - 2 * Real.pi * Complex.I * r =
        (∫ x in (-ε)..ε, g (x + (-ε) * Complex.I)) - (∫ x in (-ε)..ε, g (x + ε * Complex.I)) +
        Complex.I * (∫ y in (-ε)..ε, g (ε + y * Complex.I)) -
        Complex.I * (∫ y in (-ε)..ε, g ((-ε) + y * Complex.I)) := by
      have hpr := congrArg (· * r) (rect_integral_inv_eq hεpos)
      have hside : ∀ (z : ℝ → ℂ), Continuous (fun t => if t ∈ Set.Icc (-ε) ε then z t else 0) → True := fun _ _ => trivial
      have hfg : ∀ z : ℂ, z ≠ 0 → f z = g z + r / z := fun z _ => by simp [g]
      have hcont_g_side : ∀ x1 y1 : ℝ, (x1 = -ε ∨ x1 = ε ∨ y1 = -ε ∨ y1 = ε) → True := fun _ _ _ => trivial
      have h1 : (∫ x in (-ε)..ε, f (x + (-ε) * Complex.I)) =
          (∫ x in (-ε)..ε, g (x + (-ε) * Complex.I)) + r * (∫ x in (-ε)..ε, (1 / ((x : ℂ) - (ε : ℂ) * Complex.I))) := by
        have heq : ∀ x ∈ Set.uIcc (-ε) ε, f (x + (-ε) * Complex.I) =
            g (x + (-ε) * Complex.I) + r * (1 / ((x : ℂ) - (ε : ℂ) * Complex.I)) := fun x _ => by
          rw [show (x : ℂ) + -(ε : ℂ) * Complex.I = (x : ℂ) - (ε : ℂ) * Complex.I by ring]
          simp [g]; ring
        have hcg : ContinuousOn (fun x : ℝ => g ((x : ℂ) + -(ε : ℂ) * Complex.I)) (Set.uIcc (-ε) ε) := by
          intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
          have haε : a < -ε := by linarith [lt_of_lt_of_le hε_in (min_le_left _ _)]
          have hεb : ε < b := lt_of_lt_of_le hε_in ((min_le_right _ _).trans (min_le_left _ _))
          have hcε : c < -ε := by linarith [lt_of_lt_of_le hε_in ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
          have hεd : ε < d := lt_of_lt_of_le hε_in ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hmem : (x : ℂ) + -(ε : ℂ) * Complex.I ∈ Set.uIcc a b ×ℂ Set.uIcc c d := by
            simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : a ≤ b),
              Set.uIcc_of_le (by linarith : c ≤ d), add_re, ofReal_re, mul_re, neg_re, I_re, mul_zero,
              neg_im, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add, neg_zero]
            exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩
          have hne : (x : ℂ) + -(ε : ℂ) * Complex.I ≠ 0 := fun h0 => by
            have := congrArg Complex.im h0; simp at this; linarith
          exact (((hdiff _ hmem hne).continuousAt.sub (continuousAt_const.div continuousAt_id hne)).comp
            (f := fun u : ℝ => (u : ℂ) + -(ε : ℂ) * Complex.I)
            (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
        have hcr : ContinuousOn (fun x : ℝ => r * (1 / ((x : ℂ) - (ε : ℂ) * Complex.I))) (Set.uIcc (-ε) ε) :=
          fun x _ => (continuousAt_const.mul (continuousAt_const.div
            (Complex.continuous_ofReal.sub continuous_const).continuousAt (fun h0 => by
            have := congrArg Complex.im h0; simp at this; linarith))).continuousWithinAt
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add hcg.intervalIntegrable hcr.intervalIntegrable,
          intervalIntegral.integral_const_mul]
      have h2 : (∫ x in (-ε)..ε, f (x + ε * Complex.I)) =
          (∫ x in (-ε)..ε, g (x + ε * Complex.I)) + r * (∫ x in (-ε)..ε, (1 / ((x : ℂ) + (ε : ℂ) * Complex.I))) := by
        have heq : ∀ x ∈ Set.uIcc (-ε) ε, f (x + ε * Complex.I) =
            g (x + ε * Complex.I) + r * (1 / ((x : ℂ) + (ε : ℂ) * Complex.I)) := fun x _ => by simp [g]; ring
        have hcg : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (ε : ℂ) * Complex.I)) (Set.uIcc (-ε) ε) := by
          intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
          have haε : a < -ε := by linarith [lt_of_lt_of_le hε_in (min_le_left _ _)]
          have hεb : ε < b := lt_of_lt_of_le hε_in ((min_le_right _ _).trans (min_le_left _ _))
          have hcε : c < -ε := by linarith [lt_of_lt_of_le hε_in ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
          have hεd : ε < d := lt_of_lt_of_le hε_in ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hmem : (x : ℂ) + (ε : ℂ) * Complex.I ∈ Set.uIcc a b ×ℂ Set.uIcc c d := by
            simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : a ≤ b),
              Set.uIcc_of_le (by linarith : c ≤ d), add_re, ofReal_re, mul_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
            exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith, by linarith⟩⟩
          have hne : (x : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := fun h0 => by
            have := congrArg Complex.im h0; simp at this; linarith
          exact (((hdiff _ hmem hne).continuousAt.sub (continuousAt_const.div continuousAt_id hne)).comp
            (f := fun u : ℝ => (u : ℂ) + (ε : ℂ) * Complex.I)
            (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
        have hcr : ContinuousOn (fun x : ℝ => r * (1 / ((x : ℂ) + (ε : ℂ) * Complex.I))) (Set.uIcc (-ε) ε) :=
          fun x _ => (continuousAt_const.mul (continuousAt_const.div
            (Complex.continuous_ofReal.add continuous_const).continuousAt (fun h0 => by
            have := congrArg Complex.im h0; simp at this; linarith))).continuousWithinAt
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add hcg.intervalIntegrable hcr.intervalIntegrable,
          intervalIntegral.integral_const_mul]
      have h3 : (∫ y in (-ε)..ε, f (ε + y * Complex.I)) =
          (∫ y in (-ε)..ε, g (ε + y * Complex.I)) + r * (∫ y in (-ε)..ε, (1 / ((ε : ℂ) + (y : ℂ) * Complex.I))) := by
        have heq : ∀ y ∈ Set.uIcc (-ε) ε, f (ε + y * Complex.I) =
            g (ε + y * Complex.I) + r * (1 / ((ε : ℂ) + (y : ℂ) * Complex.I)) := fun y _ => by simp [g]; ring
        have hcg : ContinuousOn (fun y : ℝ => g ((ε : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-ε) ε) := by
          intro y hy; rw [Set.uIcc_of_le (by linarith)] at hy
          have haε : a < -ε := by linarith [lt_of_lt_of_le hε_in (min_le_left _ _)]
          have hεb : ε < b := lt_of_lt_of_le hε_in ((min_le_right _ _).trans (min_le_left _ _))
          have hcε : c < -ε := by linarith [lt_of_lt_of_le hε_in ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
          have hεd : ε < d := lt_of_lt_of_le hε_in ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hmem : (ε : ℂ) + (y : ℂ) * Complex.I ∈ Set.uIcc a b ×ℂ Set.uIcc c d := by
            simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : a ≤ b),
              Set.uIcc_of_le (by linarith : c ≤ d), add_re, ofReal_re, mul_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
          have hne : (ε : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => by
            have := congrArg Complex.re h0; simp at this; linarith
          exact (((hdiff _ hmem hne).continuousAt.sub (continuousAt_const.div continuousAt_id hne)).comp
            (f := fun v : ℝ => (ε : ℂ) + (v : ℂ) * Complex.I)
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
        have hcr : ContinuousOn (fun y : ℝ => r * (1 / ((ε : ℂ) + (y : ℂ) * Complex.I))) (Set.uIcc (-ε) ε) :=
          fun y _ => (continuousAt_const.mul (continuousAt_const.div
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt (fun h0 => by
            have := congrArg Complex.re h0; simp at this; linarith))).continuousWithinAt
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add hcg.intervalIntegrable hcr.intervalIntegrable,
          intervalIntegral.integral_const_mul]
      have h4 : (∫ y in (-ε)..ε, f ((-ε) + y * Complex.I)) =
          (∫ y in (-ε)..ε, g ((-ε) + y * Complex.I)) + r * (∫ y in (-ε)..ε, (1 / (-(ε : ℂ) + (y : ℂ) * Complex.I))) := by
        have heq : ∀ y ∈ Set.uIcc (-ε) ε, f ((-ε) + y * Complex.I) =
            g ((-ε) + y * Complex.I) + r * (1 / (-(ε : ℂ) + (y : ℂ) * Complex.I)) := fun y _ => by
          rw [show -(ε : ℂ) + (y : ℂ) * Complex.I = (-(ε : ℂ) + (y : ℂ) * Complex.I) by rfl]
          simp [g]; ring
        have hcg : ContinuousOn (fun y : ℝ => g (-(ε : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-ε) ε) := by
          intro y hy; rw [Set.uIcc_of_le (by linarith)] at hy
          have haε : a < -ε := by linarith [lt_of_lt_of_le hε_in (min_le_left _ _)]
          have hεb : ε < b := lt_of_lt_of_le hε_in ((min_le_right _ _).trans (min_le_left _ _))
          have hcε : c < -ε := by linarith [lt_of_lt_of_le hε_in ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
          have hεd : ε < d := lt_of_lt_of_le hε_in ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hmem : -(ε : ℂ) + (y : ℂ) * Complex.I ∈ Set.uIcc a b ×ℂ Set.uIcc c d := by
            simp only [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith : a ≤ b),
              Set.uIcc_of_le (by linarith : c ≤ d), add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero,
              neg_im, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add, neg_zero]
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
          have hne : -(ε : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => by
            have := congrArg Complex.re h0; simp at this; linarith
          exact (((hdiff _ hmem hne).continuousAt.sub (continuousAt_const.div continuousAt_id hne)).comp
            (f := fun v : ℝ => -(ε : ℂ) + (v : ℂ) * Complex.I)
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
        have hcr : ContinuousOn (fun y : ℝ => r * (1 / (-(ε : ℂ) + (y : ℂ) * Complex.I))) (Set.uIcc (-ε) ε) :=
          fun y _ => (continuousAt_const.mul (continuousAt_const.div
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt (fun h0 => by
            have := congrArg Complex.re h0; simp at this; linarith))).continuousWithinAt
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add hcg.intervalIntegrable hcr.intervalIntegrable,
          intervalIntegral.integral_const_mul]
      unfold rect; simp only [Complex.ofReal_neg] at *; rw [h1, h2, h3, h4]; linear_combination hpr
    have hside_norm : ∀ (γ : ℝ → ℂ), (∀ t ∈ Set.Icc (-ε) ε, ‖γ t‖ < δ) →
        ‖∫ t in (-ε)..ε, g (γ t)‖ ≤ 2 * ε * M := fun γ hγ => by
      calc ‖∫ t in (-ε)..ε, g (γ t)‖
          ≤ M * |ε - (-ε)| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
            rw [Set.uIoc_of_le (by linarith)] at ht
            exact hgb _ (by rw [Metric.mem_ball, dist_zero_right]; exact hγ t ⟨ht.1.le, ht.2⟩)
        _ = 2 * ε * M := by rw [show ε - (-ε) = 2 * ε by ring, abs_of_pos (by linarith)]; ring
    have hball_pt : ∀ u v : ℝ, |u| ≤ ε → |v| ≤ ε → ‖(u : ℂ) + (v : ℂ) * Complex.I‖ < δ := fun u v hu hv => by
      calc ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ≤ |u| + |v| := (norm_add_le _ _).trans (by simp)
        _ ≤ 2 * ε := by linarith
        _ < δ := by linarith
    rw [dist_eq_norm, hrect_g]
    have b1 := hside_norm (fun x => x + (-ε) * Complex.I) fun x hx =>
      hball_pt x (-ε) (abs_le.mpr hx) (by rw [abs_neg, abs_of_pos hεpos])
    have b2 := hside_norm (fun x => x + ε * Complex.I) fun x hx =>
      hball_pt x ε (abs_le.mpr hx) (by rw [abs_of_pos hεpos])
    have b3 := hside_norm (fun y => ε + y * Complex.I) fun y hy =>
      hball_pt ε y (by rw [abs_of_pos hεpos]) (abs_le.mpr hy)
    have b4 := hside_norm (fun y => (-ε) + y * Complex.I) fun y hy =>
      hball_pt (-ε) y (by rw [abs_neg, abs_of_pos hεpos]) (abs_le.mpr hy)
    have hsum_le : ‖(∫ x in (-ε)..ε, g (x + (-ε) * Complex.I)) - (∫ x in (-ε)..ε, g (x + ε * Complex.I)) +
        Complex.I * (∫ y in (-ε)..ε, g (ε + y * Complex.I)) -
        Complex.I * (∫ y in (-ε)..ε, g ((-ε) + y * Complex.I))‖ ≤ 8 * M * ε := by
      have t1 := norm_sub_le ((∫ x in (-ε)..ε, g (x + (-ε) * Complex.I)) - (∫ x in (-ε)..ε, g (x + ε * Complex.I)) +
        Complex.I * (∫ y in (-ε)..ε, g (ε + y * Complex.I)))
        (Complex.I * (∫ y in (-ε)..ε, g ((-ε) + y * Complex.I)))
      have t2 := norm_add_le ((∫ x in (-ε)..ε, g (x + (-ε) * Complex.I)) - (∫ x in (-ε)..ε, g (x + ε * Complex.I)))
        (Complex.I * (∫ y in (-ε)..ε, g (ε + y * Complex.I)))
      have t3 := norm_sub_le (∫ x in (-ε)..ε, g (x + (-ε) * Complex.I)) (∫ x in (-ε)..ε, g (x + ε * Complex.I))
      simp only [norm_mul, norm_I, one_mul] at t1 t2
      linarith
    have hfin : 8 * M * ε < η := by
      have := (lt_div_iff₀ (show 0 < 8 * M + 1 by positivity)).mp hε_lt_η
      linarith
    linarith
  have hconst : Tendsto (fun _ : ℝ => rect a b c d) (𝓝[>] 0) (𝓝 (2 * Real.pi * Complex.I * r)) :=
    hlim.congr' (by
      filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds (show 0 < min (-a) (min b (min (-c) d)) by positivity))]
        with ε ⟨hpos, hlt⟩
      exact (hsq_eq ε hpos hlt).symm)
  exact tendsto_nhds_unique tendsto_const_nhds hconst

end BN02
end
