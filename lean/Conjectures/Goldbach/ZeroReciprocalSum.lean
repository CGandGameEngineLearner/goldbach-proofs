import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit

/-!
# A reciprocal zero-height sum bound

For `T ≥ 100`, assuming the Riemann zeta function has no zeros with imaginary part in
`(0, 14)`, the zero-height reciprocal sum satisfies

`∑_{0 < γ ≤ T} ord(γ) / γ ≤ (1/(4π)) · log²(T/(2π)) + 4`,

where `ord(γ)` is the multiplicity of the zero.  This is the partial-summation brick
that upgrades the Rosser–Schoenfeld zero count (`zero_count_bounds_high`) into a bound
with the sharp `(1/(4π)) log²(T/(2π))` main term, in the style of Platt–Trudgian
(Lemma 2 of their explicit zero-reciprocal estimates).
-/

open MeasureTheory Set Real
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundCountIdentity
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.Rosser1941

namespace ZeroReciprocalSum

/-! ### Numerical facts -/

theorem log100_lt_five : Real.log 100 < 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 100)]
  have h1 : Real.exp 5 = Real.exp 1 ^ 5 := by simp
  rw [h1]
  have h10 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpos : (0 : ℝ) ≤ 2.7182818283 := by norm_num
  calc (100 : ℝ) < 2.7182818283 ^ 5 := by norm_num
    _ < Real.exp 1 ^ 5 := pow_lt_pow_left₀ h10 hpos (by norm_num)

theorem loglog100_lt_two : Real.log (Real.log 100) < 2 := by
  rw [Real.log_lt_iff_lt_exp (Real.log_pos (by norm_num : (1 : ℝ) < 100))]
  have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by simp
  rw [h1]
  have h10 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpos : (0 : ℝ) ≤ 2.7182818283 := by norm_num
  calc Real.log 100 < 5 := log100_lt_five
    _ < 2.7182818283 ^ 2 := by norm_num
    _ < Real.exp 1 ^ 2 := pow_lt_pow_left₀ h10 hpos (by norm_num)

/-- `100/(2π) > 12.5`, from `π < 4`. -/
theorem hundred_div_2pi_gt : (100 / 8 : ℝ) < 100 / (2 * Real.pi) := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have h2pi : (2 : ℝ) * Real.pi < 8 := by linarith
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h100 : (0 : ℝ) < 100 := by norm_num
  have h8 : (0 : ℝ) < 8 := by norm_num
  exact (div_lt_div_iff_of_pos_left h100 h8 hpos).mpr h2pi

/-- `100/(2π) < 100/6.283`, from `π > 3.1415`. -/
theorem hundred_div_2pi_lt : 100 / (2 * Real.pi) < 100 / 6.283 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h2pi : (2 : ℝ) * Real.pi > 6.283 := by linarith
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h100 : (0 : ℝ) < 100 := by norm_num
  have h6 : (0 : ℝ) < 6.283 := by norm_num
  exact (div_lt_div_iff_of_pos_left h100 hpos h6).mpr h2pi

theorem log100div2pi_ge_two : 2 ≤ Real.log (100 / (2 * Real.pi)) := by
  rw [Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < 100 / (2 * Real.pi))]
  have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by simp
  rw [h1]
  have h2 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h3 : Real.exp 1 ^ 2 < 3 ^ 2 := by gcongr
  have h4 : (9 : ℝ) ≤ 100 / (2 * Real.pi) := by
    have := hundred_div_2pi_gt
    linarith
  linarith

theorem log100div2pi_lt : Real.log (100 / (2 * Real.pi)) < 2.8 := by
  have hpi : (25 / 8 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have h2pi : (25 / 4 : ℝ) < (2 : ℝ) * Real.pi := by linarith
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h100 : (0 : ℝ) < 100 := by norm_num
  have hc : (0 : ℝ) < 25 / 4 := by norm_num
  have h1 : 100 / (2 * Real.pi) < 16 := by
    have h2 : 100 / (2 * Real.pi) < 100 / (25 / 4) :=
      (div_lt_div_iff_of_pos_left h100 hpos hc).mpr h2pi
    have h3 : 100 / (25 / 4) = 16 := by norm_num
    linarith [h3]
  calc Real.log (100 / (2 * Real.pi)) < Real.log 16 := Real.log_lt_log (by positivity) h1
    _ = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
        ring
    _ < 4 * 0.6931471808 := by
        apply mul_lt_mul_of_pos_left _ (by norm_num)
        exact Real.log_two_lt_d9
    _ < 2.8 := by norm_num

/-- The Rosser–Schoenfeld main term. -/
noncomputable def rosserMain (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8

/-- The Rosser–Schoenfeld error term. -/
noncomputable def rosserErr (t : ℝ) : ℝ :=
  0.137 * Real.log t + 0.443 * Real.log (Real.log t) + 1.588

/-- A linear majorant of the Rosser–Schoenfeld error term. -/
noncomputable def rosserErr' (t : ℝ) : ℝ :=
  0.58 * Real.log t + 1.588

theorem rosserErr_le' (t : ℝ) (ht : 100 ≤ t) : rosserErr t ≤ rosserErr' t := by
  have h1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < t)]
    have h2 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h3 : (100 : ℝ) ≤ t := ht
    linarith
  have h2 : Real.log (Real.log t) ≤ Real.log t :=
    Real.log_le_self (Real.log_pos (by linarith : (1 : ℝ) < t)).le
  unfold rosserErr rosserErr'
  linarith

/-- Lower bound on the zero count from Rosser–Schoenfeld. -/
theorem rosser_lower (t : ℝ) (ht : 100 ≤ t) :
    (N_le t : ℝ) < rosserMain t + rosserErr t := by
  have h1 := zero_count_bounds_high t ht
  rw [positiveZeroCount_eq (by linarith)] at h1
  obtain ⟨_, h2⟩ := (abs_lt).mp h1
  unfold rosserMain rosserErr
  linarith

/-! ### Integral lemmas -/

/-- For `0 < c ≤ γ ≤ T`, the integral of the indicator-weighted `1/t²` equals `w*(1/γ - 1/T)`. -/
theorem integral_indicator_inv_pow (c γ T : ℝ) (w : ℝ) (hc : 0 < c) (hcγ : c ≤ γ) (hγT : γ ≤ T) :
    ∫ t in c..T, (if γ ≤ t then w / t ^ 2 else 0) = w * (1 / γ - 1 / T) := by
  have hγ0 : 0 < γ := lt_of_lt_of_le hc hcγ
  have hT0 : 0 < T := lt_of_lt_of_le hγ0 hγT
  set f : ℝ → ℝ := fun t => if γ ≤ t then w / t ^ 2 else 0 with hf
  have heqL : Set.EqOn f (fun _ => (0 : ℝ)) (Set.uIoo c γ) := by
    intro t ht
    rw [Set.uIoo_of_le hcγ, Set.mem_Ioo] at ht
    have ht1 : ¬(γ ≤ t) := not_le.mpr ht.2
    simp [hf, ht1]
  have heqR : Set.EqOn f (fun t => w / t ^ 2) (Set.uIoo γ T) := by
    intro t ht
    rw [Set.uIoo_of_le hγT, Set.mem_Ioo] at ht
    have ht1 : γ ≤ t := le_of_lt ht.1
    simp [hf, ht1]
  have hintw : IntervalIntegrable (fun x : ℝ => w / x ^ 2) volume γ T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hγT]
    exact ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hγ0 hx.1)))
  have hint1 : IntervalIntegrable f volume c γ :=
    (intervalIntegrable_congr_uIoo (μ := volume) (a := c) (b := γ) (f := f)
      (g := fun _ => (0 : ℝ)) heqL).mpr intervalIntegrable_const
  have hint2 : IntervalIntegrable f volume γ T :=
    (intervalIntegrable_congr_uIoo (μ := volume) (a := γ) (b := T) (f := f)
      (g := fun t => w / t ^ 2) heqR).mpr hintw
  have hsplit : ∫ t in c..T, f t = (∫ t in c..γ, f t) + (∫ t in γ..T, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hleft : ∫ t in c..γ, f t = 0 := by
    rw [intervalIntegral.integral_congr_uIoo (μ := volume) (a := c) (b := γ) (f := f)
      (g := fun _ => (0 : ℝ)) heqL, intervalIntegral.integral_zero]
  have hright : ∫ t in γ..T, f t = w * (1 / γ - 1 / T) := by
    rw [intervalIntegral.integral_congr_uIoo (μ := volume) (a := γ) (b := T) (f := f)
      (g := fun t => w / t ^ 2) heqR]
    have hd : ∀ t ∈ Set.uIcc γ T, HasDerivAt (fun x : ℝ => -(w / x)) (w / t ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le hγT, Set.mem_Icc] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hγ0 ht.1
      have h1 : HasDerivAt (fun x : ℝ => w / x) (-(w / t ^ 2)) t := by
        have h0 := (hasDerivAt_const t w).div (hasDerivAt_id t) (ne_of_gt ht0)
        simp only [zero_mul, mul_one, zero_sub, neg_div, id_eq] at h0
        exact h0
      have h4 := h1.neg
      rw [neg_neg] at h4
      exact h4
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hintw
    rw [hI]
    show -(w / T) - -(w / γ) = w * (1 / γ - 1 / T)
    ring
  rw [hsplit, hleft, hright]
  ring

/-- Integrability of `t ↦ if γ ≤ t then w / t² else 0` on any interval `[a, T]` with `a > 0`. -/
theorem intervalIntegrable_mul_indicator_inv_sq (w γ a T : ℝ) (ha : 0 < a) (haT : a ≤ T) :
    IntervalIntegrable (fun t : ℝ => if γ ≤ t then w / t ^ 2 else 0) volume a T := by
  have hs : volume (Set.Ioc a T) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hmeasfun : Measurable (fun t : ℝ => (if γ ≤ t then w / t ^ 2 else 0)) := by
    have h3 : (fun t : ℝ => (if γ ≤ t then w / t ^ 2 else 0))
        = (Set.Ici γ).indicator (fun t : ℝ => w / t ^ 2) := by
      funext t
      by_cases h : γ ≤ t <;> simp [h, Set.indicator, Set.mem_Ici]
    rw [h3]
    refine Measurable.indicator (hs := measurableSet_Ici) ?_
    exact Measurable.div measurable_const
      (measurable_id.pow (measurable_const : Measurable fun _ : ℝ => (2 : ℕ)))
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => (if γ ≤ t then w / t ^ 2 else 0))
      (volume.restrict (Set.Ioc a T)) :=
    hmeasfun.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have h1 : IntegrableOn (fun t : ℝ => if γ ≤ t then w / t ^ 2 else 0)
      (Set.Ioc a T) volume := by
    refine IntegrableOn.of_bound hs hmeas (|w| / a ^ 2) ?_
    apply MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    rw [Set.mem_Ioc] at ht
    have ht2 : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) (le_of_lt ht.1) 2
    have h2 : 1 / t ^ 2 ≤ 1 / a ^ 2 :=
      one_div_le_one_div_of_le (by positivity) ht2
    by_cases h : γ ≤ t
    · have h3 : (if γ ≤ t then w / t ^ 2 else 0) = w / t ^ 2 := by simp [h]
      have h5 : w / t ^ 2 = w * (1 / t ^ 2) := by ring
      rw [h3, h5, norm_mul]
      have h4 : ‖(1 : ℝ) / t ^ 2‖ = 1 / t ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_pos
          (div_pos (by norm_num : (0 : ℝ) < 1) (pow_pos (by linarith : (0 : ℝ) < t) 2))]
      rw [h4]
      calc ‖w‖ * (1 / t ^ 2) ≤ ‖w‖ * (1 / a ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg w)
        _ = ‖w‖ / a ^ 2 := by ring
    · have h3 : (if γ ≤ t then w / t ^ 2 else 0) = 0 := by simp [h]
      rw [h3, norm_zero]
      exact div_nonneg (norm_nonneg w) (by positivity)
  have h2 : IntegrableOn (fun t : ℝ => if γ ≤ t then w / t ^ 2 else 0)
      (Set.Ioc T a) volume := by
    rw [Set.Ioc_eq_empty_iff.mpr (by linarith : ¬(T : ℝ) < a)]
    exact integrableOn_empty
  exact ⟨h1, h2⟩

/-- Continuity of the Rosser main term on `[100, T]`. -/
theorem continuousOn_rosserMain (T : ℝ) :
    ContinuousOn rosserMain (Set.Icc 100 T) := by
  unfold rosserMain
  fun_prop (disch := grind)

/-- Continuity of the linear error majorant on `[100, T]`. -/
theorem continuousOn_rosserErr' (T : ℝ) :
    ContinuousOn rosserErr' (Set.Icc 100 T) := by
  unfold rosserErr'
  fun_prop (disch := grind)

/-- Continuity of `(rosserMain + rosserErr')/t²` on `[100, T]`. -/
theorem continuousOn_ME (T : ℝ) : ContinuousOn
    (fun t : ℝ => (rosserMain t + rosserErr' t) / t ^ 2) (Set.Icc 100 T) := by
  have h1 : ContinuousOn (fun t : ℝ => rosserMain t + rosserErr' t) (Set.Icc 100 T) :=
    (continuousOn_rosserMain T).add (continuousOn_rosserErr' T)
  have h2 : ContinuousOn (fun t : ℝ => t ^ 2) (Set.Icc 100 T) := (continuousOn_id).pow 2
  have h3 : ∀ x ∈ Set.Icc 100 T, (x : ℝ) ^ 2 ≠ 0 := fun x hx =>
    pow_ne_zero 2 (ne_of_gt (by have := hx.1; linarith))
  exact h1.div h2 h3

/-- Antiderivative of `(rosserMain + rosserErr')/t²`. -/
noncomputable def antiG (t : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * (Real.log (t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi)))
    - (1 / (2 * Real.pi)) * Real.log t
    - (7 / 8) / t - 0.58 * (Real.log t + 1) / t - 1.588 / t

theorem hasDerivAt_antiG (t : ℝ) (ht : 0 < t) :
    HasDerivAt antiG ((rosserMain t + rosserErr' t) / t ^ 2) t := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hlogt : HasDerivAt (fun x : ℝ => Real.log x) (1 / t) t := by
    simpa using Real.hasDerivAt_log ht0
  have hlogdiv : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi))) (1 / t) t := by
    have h1 : HasDerivAt (fun x : ℝ => Real.log x - Real.log (2 * Real.pi)) (1 / t) t :=
      (hlogt.sub (hasDerivAt_const t (Real.log (2 * Real.pi)))).congr_deriv (by ring)
    refine h1.congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem (eventually_ne_nhds (ne_of_gt ht))
      (fun x hx => Real.log_div hx (by positivity))
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / t ^ 2)) t := by
    refine ((hasDerivAt_const t 1).div (hasDerivAt_id t) ht0).congr_deriv ?_
    simp only [id_eq]
    ring
  have hP1 := (hasDerivAt_const t (1 / (4 * Real.pi))).mul (hlogdiv.mul hlogdiv)
  have hP2 := (hasDerivAt_const t (1 / (2 * Real.pi))).mul hlogt
  have hP3 := (hasDerivAt_const t (7 / 8)).mul hinv
  have hP4 := (hasDerivAt_const t 0.58).mul
    ((hlogt.add (hasDerivAt_const t 1)).div (hasDerivAt_id t) ht0)
  have hP5 := (hasDerivAt_const t 1.588).mul hinv
  have hsum := hP1.sub hP2
  have hsum := hsum.sub hP3
  have hsum := hsum.sub hP4
  have hsum := hsum.sub hP5
  refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Filter.eventuallyEq_of_mem Filter.univ_mem (fun x _ => by
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.div_apply, id_eq, antiG]
      ring)
  · simp only [id_eq, Pi.add_apply]
    unfold rosserMain rosserErr'
    field_simp
    ring

/-- The integral of `(rosserMain + rosserErr')/t²` equals `antiG T - antiG 100`. -/
theorem integral_ME (T : ℝ) (hT : 100 ≤ T) :
    ∫ t in 100..T, (rosserMain t + rosserErr' t) / t ^ 2 = antiG T - antiG 100 := by
  have hd : ∀ t ∈ Set.uIcc 100 T, HasDerivAt antiG ((rosserMain t + rosserErr' t) / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hT, Set.mem_Icc] at ht
    exact hasDerivAt_antiG t (by linarith [ht.1])
  have hint : IntervalIntegrable (fun t : ℝ => (rosserMain t + rosserErr' t) / t ^ 2)
      volume 100 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    exact continuousOn_ME T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]

/-- The key combined bound: partial summation of the Rosser bound loses nothing. -/
theorem bracket_bound (T : ℝ) (hT : 100 ≤ T) :
    (rosserMain T + rosserErr' T) / T + antiG T - antiG 100
      ≤ (1 / (4 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hexpand : (rosserMain T + rosserErr' T) / T
      = (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) - 1 / (2 * Real.pi) + (7 / 8) / T
        + 0.58 * Real.log T / T + 1.588 / T := by
    simp only [rosserMain, rosserErr']
    field_simp
    ring
  have hLrel : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
    Real.log_div (ne_of_gt hT0) (by positivity)
  have hL0rel : Real.log (100 / (2 * Real.pi)) = Real.log 100 - Real.log (2 * Real.pi) :=
    Real.log_div (by norm_num) (by positivity)
  have hL0 : 2 ≤ Real.log (100 / (2 * Real.pi)) := log100div2pi_ge_two
  have hlog100 : Real.log 100 < 5 := log100_lt_five
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi2 : (1 : ℝ) / 8 < 1 / (2 * Real.pi) := by
    rw [one_div_lt_one_div (by norm_num) (by positivity)]
    linarith
  have hL0pos : 0 ≤ Real.log (100 / (2 * Real.pi)) := by linarith
  have hB : (1 / (2 * Real.pi)) * Real.log (100 / (2 * Real.pi))
      - (1 / (4 * Real.pi))
        * (Real.log (100 / (2 * Real.pi)) * Real.log (100 / (2 * Real.pi))) ≤ 0 := by
    have h5 : (1 / (2 * Real.pi)) * Real.log (100 / (2 * Real.pi))
        - (1 / (4 * Real.pi))
          * (Real.log (100 / (2 * Real.pi)) * Real.log (100 / (2 * Real.pi)))
        = Real.log (100 / (2 * Real.pi)) / (4 * Real.pi)
          * (2 - Real.log (100 / (2 * Real.pi))) := by ring
    rw [h5]
    have h6 : (0 : ℝ) ≤ Real.log (100 / (2 * Real.pi)) / (4 * Real.pi) :=
      div_nonneg hL0pos (by positivity)
    have h7 : Real.log (100 / (2 * Real.pi)) / (4 * Real.pi)
        * (2 - Real.log (100 / (2 * Real.pi)))
        ≤ Real.log (100 / (2 * Real.pi)) / (4 * Real.pi) * 0 :=
      mul_le_mul_of_nonneg_left (by linarith) h6
    simpa using h7
  have hLrel' : (1 / (2 * Real.pi)) * Real.log (T / (2 * Real.pi))
      = (1 / (2 * Real.pi)) * Real.log T
        - (1 / (2 * Real.pi)) * Real.log (2 * Real.pi) := by
    rw [hLrel]
    ring
  have hL0rel' : (1 / (2 * Real.pi)) * Real.log (100 / (2 * Real.pi))
      = (1 / (2 * Real.pi)) * Real.log 100
        - (1 / (2 * Real.pi)) * Real.log (2 * Real.pi) := by
    rw [hL0rel]
    ring
  have h61 : Real.log 100 + 1 < 6 := by linarith
  have h63 : 0.58 * (Real.log 100 + 1) / 100 ≤ 0.0348 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 100)]
    have h2 : (0.58 : ℝ) * 6 ≤ (3.48 : ℝ) := by norm_num
    have h64 : (0.0348 : ℝ) * 100 = 3.48 := by norm_num
    rw [h64]
    calc (0.58 : ℝ) * (Real.log 100 + 1) ≤ (0.58 : ℝ) * 6 :=
      mul_le_mul_of_nonneg_left h61.le (by norm_num)
      _ ≤ (3.48 : ℝ) := h2
  have hC : 7 / 8 / 100 + 0.58 * (Real.log 100 + 1) / 100 + 1.588 / 100
      < 1 / (2 * Real.pi) + 0.58 / T := by
    have h65 : (7 : ℝ) / 8 / 100 + 1.588 / 100 < 0.025 := by norm_num
    have hTpos : (0 : ℝ) < 0.58 / T := div_pos (by norm_num) hT0
    linarith [hpi2, h63, h65, hTpos]
  have hsplit4 : 0.58 * (Real.log T + 1) / T = 0.58 * Real.log T / T + 0.58 / T := by
    ring
  simp only [antiG]
  rw [hexpand, pow_two]
  linarith [hLrel', hL0rel', hB, hC, hsplit4]

/-! ### Main theorem -/

/-- **Reciprocal zero-height sum bound.** For `T ≥ 100`, assuming no zeta zeros with
imaginary part in `(0, 14)`,
`∑_{0 < γ ≤ T} ord(γ)/γ ≤ (1/(4π))·log²(T/(2π)) + 4`. -/
theorem zero_recip_sum_bound (T : ℝ) (hT : 100 ≤ T)
    (hlow : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.im → 14 ≤ z.im) :
    ∑ ρ ∈ closedPositiveZeros T, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im
      ≤ (1 / (4 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 + 4 := by
  have hT0 : 0 < T := by linarith
  set S := closedPositiveZeros T with hS
  set ordr : ℂ → ℝ := fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ) with hordrdef
  have hsumeq : ∑ ρ ∈ closedPositiveZeros T, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im
      = ∑ ρ ∈ S, ordr ρ / ρ.im := Finset.sum_congr rfl (fun ρ _ => rfl)
  rw [hsumeq]
  have hmem : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 14 ≤ ρ.im ∧ ρ.im ≤ T := by
    intro ρ hρ
    have h := (mem_closedPositiveZeros_iff hT0).mp hρ
    exact ⟨h.1, hlow ρ h.1 h.2.1, h.2.2⟩
  have him0 : ∀ ρ ∈ S, 0 < ρ.im := fun ρ hρ => ((mem_closedPositiveZeros_iff hT0).mp hρ).2.1
  have hordrpos : ∀ ρ : ℂ, 0 ≤ ordr ρ := fun ρ => by
    simp only [hordrdef]
    exact_mod_cast Nat.zero_le _
  have h2 := Finset.sum_filter_add_sum_filter_not S (fun ρ => ρ.im ≤ 100)
    (fun ρ => ordr ρ / ρ.im)
  simp only [not_le] at h2
  -- LOW PART: zeros of height ≤ 100 contribute < 3
  have hlowpart : ∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100), ordr ρ / ρ.im ≤ 3 := by
    have hsub : S.filter (fun ρ => ρ.im ≤ 100) ⊆ closedPositiveZeros 100 := by
      intro ρ hρ
      have hρS : ρ ∈ S := (Finset.mem_filter.mp hρ).1
      exact (mem_closedPositiveZeros_iff (by norm_num : (0 : ℝ) < 100)).mpr
        ⟨(hmem ρ hρS).1, him0 ρ hρS, (Finset.mem_filter.mp hρ).2⟩
    have hsumle : (∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100), ordr ρ) ≤ (N_le 100 : ℝ) := by
      have hcast : ∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100), ordr ρ
          = ((∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100),
              (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ) := by
        simp only [hordrdef, Nat.cast_sum]
      rw [hcast]
      exact Nat.cast_le.mpr
        (Finset.sum_le_sum_of_subset hsub)
    have hdiv : ∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100), ordr ρ / ρ.im
        ≤ (∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100), ordr ρ) / 14 := by
      calc ∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100), ordr ρ / ρ.im
          ≤ ∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100), ordr ρ * (1 / 14) := by
            refine Finset.sum_le_sum (fun ρ hρ => ?_)
            have h14 : (14 : ℝ) ≤ ρ.im := (hmem ρ (Finset.mem_filter.mp hρ).1).2.1
            have h1 : 1 / ρ.im ≤ 1 / 14 := one_div_le_one_div_of_le (by norm_num) h14
            calc ordr ρ / ρ.im = ordr ρ * (1 / ρ.im) := by ring
              _ ≤ ordr ρ * (1 / 14) := mul_le_mul_of_nonneg_left h1 (hordrpos ρ)
      _ = (∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100), ordr ρ) * (1 / 14) :=
          (Finset.sum_mul _ _ _).symm
      _ = (∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100), ordr ρ) / 14 := by ring
    have hN100 : (N_le 100 : ℝ) < 39 := by
      have h1 := zero_count_bounds_high 100 (by norm_num : (100 : ℝ) ≤ 100)
      rw [positiveZeroCount_eq (by norm_num : (0 : ℝ) < 100)] at h1
      obtain ⟨_, h2⟩ := (abs_lt).mp h1
      have hE : 0.137 * Real.log 100 + 0.443 * Real.log (Real.log 100) + 1.588 < 3.159 := by
        linarith [log100_lt_five, loglog100_lt_two]
      have hlogpos : (0 : ℝ) < Real.log (100 / (2 * Real.pi)) := by
        linarith [log100div2pi_ge_two]
      have hM : 100 / (2 * Real.pi) * Real.log (100 / (2 * Real.pi))
          < (100 / 6.283) * 2.8 := by
        calc 100 / (2 * Real.pi) * Real.log (100 / (2 * Real.pi))
            < (100 / 6.283) * Real.log (100 / (2 * Real.pi)) :=
              mul_lt_mul_of_pos_right hundred_div_2pi_lt hlogpos
          _ ≤ (100 / 6.283) * 2.8 := by
            have h6283 : (0 : ℝ) ≤ 100 / 6.283 := by positivity
            exact mul_le_mul_of_nonneg_left log100div2pi_lt.le h6283
      have hM2 : (100 / 6.283) * 2.8 < (44.57 : ℝ) := by norm_num
      linarith [h2, hE, hM, hM2, hundred_div_2pi_gt]
    have hfinal : (∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100), ordr ρ) / 14 < 3 := by
      calc (∑ ρ ∈ S.filter (fun ρ => ρ.im ≤ 100), ordr ρ) / 14
          ≤ (N_le 100 : ℝ) / 14 := div_le_div_of_nonneg_right hsumle (by norm_num)
        _ < 39 / 14 := (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 14)).mpr hN100
        _ < 3 := by norm_num
    linarith [hdiv, hfinal]
  -- HIGH PART: zeros of height > 100, treated by partial summation
  set Sh := S.filter (fun ρ => 100 < ρ.im) with hSh
  have hpart : ∀ ρ ∈ Sh, ordr ρ / ρ.im
      = ordr ρ / T + ∫ t in 100..T, (if ρ.im ≤ t then ordr ρ / t ^ 2 else 0) := by
    intro ρ hρ
    have hlt : 100 < ρ.im := (Finset.mem_filter.mp hρ).2
    have hγT : ρ.im ≤ T := (hmem ρ (Finset.mem_filter.mp hρ).1).2.2
    have him : (0 : ℝ) < ρ.im := him0 ρ (Finset.mem_filter.mp hρ).1
    have hne1 : ρ.im ≠ 0 := ne_of_gt him
    have hne2 : T ≠ 0 := ne_of_gt hT0
    have h1 := integral_indicator_inv_pow 100 ρ.im T (ordr ρ) (by norm_num) (le_of_lt hlt) hγT
    rw [h1]
    field_simp
    ring
  have hhigh : ∑ ρ ∈ Sh, ordr ρ / ρ.im
      = (∑ ρ ∈ Sh, ordr ρ) / T
        + ∑ ρ ∈ Sh, ∫ t in 100..T, (if ρ.im ≤ t then ordr ρ / t ^ 2 else 0) := by
    calc ∑ ρ ∈ Sh, ordr ρ / ρ.im
        = ∑ ρ ∈ Sh, (ordr ρ / T + ∫ t in 100..T, (if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)) :=
          Finset.sum_congr rfl (fun ρ hρ => hpart ρ hρ)
      _ = (∑ ρ ∈ Sh, ordr ρ / T) + (∑ ρ ∈ Sh, ∫ t in 100..T, (if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)) :=
          Finset.sum_add_distrib
      _ = (∑ ρ ∈ Sh, ordr ρ) / T + (∑ ρ ∈ Sh, ∫ t in 100..T, (if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)) := by
          rw [Finset.sum_div]
  have hswap : ∑ ρ ∈ Sh, ∫ t in 100..T, (if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)
      = ∫ t in 100..T, (∑ ρ ∈ Sh, if ρ.im ≤ t then ordr ρ / t ^ 2 else 0) :=
    (intervalIntegral.integral_finsetSum
      (f := fun (ρ : ℂ) (t : ℝ) => if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)
      (fun ρ hρ => intervalIntegrable_mul_indicator_inv_sq (ordr ρ) ρ.im 100 T (by norm_num) hT)).symm
  -- pointwise domination of the counting integrand by the Rosser bound
  have hcnt : ∀ t ∈ Set.Icc 100 T,
      (∑ ρ ∈ Sh, if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)
        ≤ (rosserMain t + rosserErr' t) / t ^ 2 := by
    intro t ht
    have ht1 : 100 ≤ t := ht.1
    have ht0 : (0 : ℝ) < t := by linarith
    have hsum : ∑ ρ ∈ Sh, (if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)
        = (∑ ρ ∈ Sh.filter (fun ρ => ρ.im ≤ t), ordr ρ) / t ^ 2 := by
      have h1 : ∑ ρ ∈ Sh, (if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)
          = ∑ ρ ∈ Sh.filter (fun ρ => ρ.im ≤ t), ordr ρ / t ^ 2 :=
        (Finset.sum_filter (s := Sh) (p := fun ρ : ℂ => ρ.im ≤ t)
          (f := fun ρ : ℂ => ordr ρ / t ^ 2)).symm
      rw [h1, Finset.sum_div]
    have hsub : Sh.filter (fun ρ => ρ.im ≤ t) ⊆ closedPositiveZeros t := by
      intro ρ hρ
      have hρ1 : ρ ∈ Sh := (Finset.mem_filter.mp hρ).1
      have hρS : ρ ∈ S := (Finset.mem_filter.mp hρ1).1
      exact (mem_closedPositiveZeros_iff (by linarith)).mpr
        ⟨(hmem ρ hρS).1, him0 ρ hρS, (Finset.mem_filter.mp hρ).2⟩
    have hcount : (∑ ρ ∈ Sh.filter (fun ρ => ρ.im ≤ t), ordr ρ) ≤ (N_le t : ℝ) := by
      have hcast : ∑ ρ ∈ Sh.filter (fun ρ => ρ.im ≤ t), ordr ρ
          = ((∑ ρ ∈ Sh.filter (fun ρ => ρ.im ≤ t),
              (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ) := by
        simp only [hordrdef, Nat.cast_sum]
      rw [hcast]
      exact Nat.cast_le.mpr (Finset.sum_le_sum_of_subset hsub)
    have hros := rosser_lower t ht1
    have hEE := rosserErr_le' t ht1
    calc (∑ ρ ∈ Sh, if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)
          = (∑ ρ ∈ Sh.filter (fun ρ => ρ.im ≤ t), ordr ρ) / t ^ 2 := hsum
      _ ≤ (N_le t : ℝ) / t ^ 2 := div_le_div_of_nonneg_right hcount (by positivity)
      _ ≤ (rosserMain t + rosserErr t) / t ^ 2 :=
            div_le_div_of_nonneg_right hros.le (by positivity)
      _ ≤ (rosserMain t + rosserErr' t) / t ^ 2 :=
            div_le_div_of_nonneg_right (by linarith [hEE]) (by positivity)
  have hint : ∫ t in 100..T, (∑ ρ ∈ Sh, if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)
      ≤ ∫ t in 100..T, (rosserMain t + rosserErr' t) / t ^ 2 := by
    have hfeq : (∑ ρ ∈ Sh, fun t : ℝ => if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)
        = (fun t : ℝ => ∑ ρ ∈ Sh, if ρ.im ≤ t then ordr ρ / t ^ 2 else 0) := by
      funext t
      simp [Finset.sum_apply]
    have hfi : IntervalIntegrable (fun t : ℝ => ∑ ρ ∈ Sh, if ρ.im ≤ t then ordr ρ / t ^ 2 else 0)
        volume 100 T := by
      have h0 := IntervalIntegrable.sum Sh (fun ρ hρ =>
        intervalIntegrable_mul_indicator_inv_sq (ordr ρ) ρ.im 100 T (by norm_num) hT)
      rwa [hfeq] at h0
    exact intervalIntegral.integral_mono_on hT hfi
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hT]; exact continuousOn_ME T)) hcnt
  have hhighbound : ∑ ρ ∈ Sh, ordr ρ / ρ.im
      ≤ (1 / (4 * Real.pi)) * (Real.log (T / (2 * Real.pi))) ^ 2 := by
    rw [hhigh, hswap]
    have h1 : (∑ ρ ∈ Sh, ordr ρ) / T ≤ (rosserMain T + rosserErr' T) / T := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsub1 : (∑ ρ ∈ Sh, ordr ρ) ≤ (N_le T : ℝ) := by
        have hcast : ∑ ρ ∈ Sh, ordr ρ
            = ((∑ ρ ∈ Sh, (analyticOrderAt riemannZeta ρ).toNat : ℕ) : ℝ) := by
          simp only [hordrdef, Nat.cast_sum]
        rw [hcast]
        have hss : Sh ⊆ closedPositiveZeros T := by
          intro ρ hρ
          exact Finset.mem_filter.mp hρ |>.1
        exact Nat.cast_le.mpr (Finset.sum_le_sum_of_subset hss)
      have h2 := rosser_lower T hT
      have h3 := rosserErr_le' T hT
      linarith [hsub1, h2, h3]
    have h3 := integral_ME T hT
    have h4 := bracket_bound T hT
    linarith [h1, hint, h3, h4]
  linarith [h2, hlowpart, hhighbound]

end ZeroReciprocalSum
