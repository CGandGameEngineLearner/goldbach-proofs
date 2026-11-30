import Lib.Analytic.PrimeNumberTheorem.TauberianEffective
import New.Reduction.Zeros.PrimeNumberTheorem

/-!
# Tent sums of a sequence dominated by the von Mangoldt function

Let `a : ℕ → ℝ` satisfy `|a n| ≤ D Λ(n)`, and suppose its Dirichlet series is
`p / (s - 1) + G s` in `re s > 1`, with `G` holomorphic and at most `K log (Q + |im s|)` in norm on
`re s ≥ 249 / 256`. The logarithmic mean `logMean a u = ∑_{n ≤ e^u} a n (u - log n)` then satisfies
`|logMean a u - p (e^u - 1 - u)| ≤ (3 D + 1 + 153 K log Q) (u + 1) e^{125 u / 128}` for `u ≥ 1`
(`abs_logMean_sub_le`), by the Tauberian theorem `abs_le_exp_neg_of_transform`. The sum
`tentSum a V` of `a` against the tent of height one on the logarithmic interval `(V, V + 1/4)` is a
second difference of logarithmic means (`tentSum_eq`), which gives `abs_tentSum_sub_le`.
-/

open ArithmeticFunction.vonMangoldt Complex Filter Finset MeasureTheory Real Topology

namespace New

/-- The logarithmic mean `∑_{n ≤ e^u} a n (u - log n)`. -/
noncomputable def logMean (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n * (u - Real.log n)

/-- The sum of `a` against the tent of height one on the logarithmic interval `(V, V + 1/4)`. -/
noncomputable def tentSum (a : ℕ → ℝ) (V : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp (V + 1 / 4)⌋₊, a n * max 0 (1 - 8 * |Real.log n - V - 1 / 8|)

/-- The logarithmic mean as a sum over any range `n ≤ N` with `N ≥ ⌊e^u⌋`, with the terms cut off
at zero. -/
theorem logMean_eq_sum_max (a : ℕ → ℝ) {u : ℝ} {N : ℕ} (hN : ⌊Real.exp u⌋₊ ≤ N) :
    logMean a u = ∑ n ∈ Finset.Icc 1 N, a n * max 0 (u - Real.log n) := by
  refine (sum_congr rfl fun n hn ↦ ?_).trans
    (sum_subset (Icc_subset_Icc_right hN) fun n hn hn' ↦ ?_)
  · have hn1 : (0 : ℝ) < n := mod_cast (mem_Icc.1 hn).1
    have hle : (n : ℝ) ≤ rexp u := (Nat.le_floor_iff (exp_nonneg u)).1 (mem_Icc.1 hn).2
    rw [max_eq_right (sub_nonneg.2 ((Real.log_le_iff_le_exp hn1).2 hle))]
  · have hn1 : (0 : ℝ) < n := mod_cast (mem_Icc.1 hn).1
    have hlt : ⌊rexp u⌋₊ < n := by
      simp only [mem_Icc, not_and, not_le] at hn hn'
      exact hn' hn.1
    have hlt' : rexp u < n := (Nat.floor_lt (exp_nonneg u)).1 hlt
    rw [max_eq_left (sub_nonpos.2 ((Real.lt_log_iff_exp_lt hn1).2 hlt').le), mul_zero]

/-- The tent sum is eight times the second difference, with step `1/8`, of the logarithmic mean. -/
theorem tentSum_eq (a : ℕ → ℝ) (V : ℝ) :
    tentSum a V = 8 * (logMean a (V + 1 / 4) - 2 * logMean a (V + 1 / 8) + logMean a V) := by
  have key (x : ℝ) : max 0 (1 - 8 * |x - V - 1 / 8|) =
      8 * (max 0 (V + 1 / 4 - x) - 2 * max 0 (V + 1 / 8 - x) + max 0 (V - x)) := by
    rcases abs_cases (x - V - 1 / 8) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rcases max_cases 0 (1 - 8 * |x - V - 1 / 8|) with ⟨h0, h0'⟩ | ⟨h0, h0'⟩ <;>
    rcases max_cases 0 (V + 1 / 4 - x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases max_cases 0 (V + 1 / 8 - x) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases max_cases 0 (V - x) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
    linarith
  rw [logMean_eq_sum_max a (le_refl ⌊rexp (V + 1 / 4)⌋₊),
    logMean_eq_sum_max a (N := ⌊rexp (V + 1 / 4)⌋₊) (u := V + 1 / 8)
      (Nat.floor_le_floor (exp_le_exp.2 (by linarith))),
    logMean_eq_sum_max a (N := ⌊rexp (V + 1 / 4)⌋₊) (u := V)
      (Nat.floor_le_floor (exp_le_exp.2 (by linarith))), tentSum]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun n _ ↦ by rw [key]; ring

private lemma nonneg_of_abs_le_mul_vonMangoldt {a : ℕ → ℝ} {D : ℝ} (ha : ∀ n, |a n| ≤ D * Λ n) :
    0 ≤ D := by
  have h := (abs_nonneg _).trans (ha 2)
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two] at h
  exact nonneg_of_mul_nonneg_left h (Real.log_pos (by norm_num))

private lemma sum_Icc_one_vonMangoldt_le {z : ℝ} (hz : 0 ≤ z) :
    ∑ n ∈ Icc 1 ⌊z⌋₊, Λ n ≤ 2 * Real.log 2 * z :=
  (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left zero_le_one)
    fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg).trans
      (sum_Icc_vonMangoldt_le_two_mul_log_two hz)

private lemma log_sub_log_le_sum_inv {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
    Real.log (N + 1) - Real.log n ≤ ∑ j ∈ Icc n N, (1 : ℝ) / j := by
  have step (m : ℕ) (hm : 1 ≤ m) : Real.log (m + 1) - Real.log m ≤ 1 / m := by
    have hm0 : (0 : ℝ) < m := mod_cast hm
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / m by positivity)
    rw [Real.log_div (by positivity) hm0.ne'] at h1
    have h2 : ((m : ℝ) + 1) / m - 1 = 1 / m := by field
    linarith
  induction N, hnN using Nat.le_induction with
  | base => simpa using step n hn
  | succ N hnN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have := step (N + 1) (by omega)
    push_cast at this ⊢
    linarith

/-- The logarithmic mean of a sequence with `|a n| ≤ D Λ(n)` is at most `2 log 2 · D e^u`. -/
theorem abs_logMean_le {a : ℕ → ℝ} {D : ℝ} (ha : ∀ n, |a n| ≤ D * Λ n) (u : ℝ) :
    |logMean a u| ≤ 2 * Real.log 2 * D * Real.exp u := by
  have hD := nonneg_of_abs_le_mul_vonMangoldt ha
  set N := ⌊rexp u⌋₊ with hN
  have hterm (n : ℕ) (hn : n ∈ Icc 1 N) :
      |a n * (u - Real.log n)| ≤ D * ∑ j ∈ Icc n N, Λ n * (1 / j) := by
    have hn1 : (0 : ℝ) < n := mod_cast (mem_Icc.1 hn).1
    have hle : (n : ℝ) ≤ rexp u := (Nat.le_floor_iff (exp_nonneg u)).1 (mem_Icc.1 hn).2
    have h0 : 0 ≤ u - Real.log n := sub_nonneg.2 ((Real.log_le_iff_le_exp hn1).2 hle)
    have h1 : u ≤ Real.log (N + 1) :=
      ((Real.lt_log_iff_exp_lt (by positivity)).2 (Nat.lt_floor_add_one _)).le
    have h2 := log_sub_log_le_sum_inv (mem_Icc.1 hn).1 (mem_Icc.1 hn).2
    rw [abs_mul, abs_of_nonneg h0, ← mul_sum, ← mul_assoc]
    exact mul_le_mul (ha n) (by linarith) h0
      (mul_nonneg hD ArithmeticFunction.vonMangoldt_nonneg)
  calc |logMean a u| ≤ ∑ n ∈ Icc 1 N, |a n * (u - Real.log n)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N, D * ∑ j ∈ Icc n N, Λ n * (1 / j) := sum_le_sum hterm
    _ = D * ∑ j ∈ Icc 1 N, (∑ n ∈ Icc 1 j, Λ n) * (1 / j) := by
        rw [← mul_sum, sum_comm' (s' := fun j ↦ Icc 1 j) (t' := Icc 1 N)
          (by intro x y; simp only [mem_Icc]; omega)]
        simp only [sum_mul]
    _ ≤ D * ∑ j ∈ Icc 1 N, 2 * Real.log 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦ ?_) hD
        have hj1 : (0 : ℝ) < j := mod_cast (mem_Icc.1 hj).1
        have h := sum_Icc_one_vonMangoldt_le (z := j) hj1.le
        rw [Nat.floor_natCast] at h
        rw [mul_one_div, div_le_iff₀ hj1]
        exact h
    _ = 2 * Real.log 2 * D * N := by simp; ring
    _ ≤ 2 * Real.log 2 * D * Real.exp u := by
        have := Nat.floor_le (exp_nonneg u)
        have := Real.log_pos one_lt_two
        gcongr

private lemma abs_logMean_sub_logMean_le {a : ℕ → ℝ} {D : ℝ} (ha : ∀ n, |a n| ≤ D * Λ n)
    {u v : ℝ} (huv : u ≤ v) :
    |logMean a v - logMean a u| ≤ 2 * Real.log 2 * D * rexp v * (v - u) := by
  have hD := nonneg_of_abs_le_mul_vonMangoldt ha
  rw [logMean_eq_sum_max a (le_refl ⌊rexp v⌋₊),
    logMean_eq_sum_max a (Nat.floor_le_floor (exp_le_exp.2 huv)), ← sum_sub_distrib]
  calc |∑ n ∈ Icc 1 ⌊rexp v⌋₊, (a n * max 0 (v - Real.log n) - a n * max 0 (u - Real.log n))|
      ≤ ∑ n ∈ Icc 1 ⌊rexp v⌋₊, |a n * max 0 (v - Real.log n) - a n * max 0 (u - Real.log n)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 ⌊rexp v⌋₊, D * Λ n * (v - u) := by
        refine sum_le_sum fun n _ ↦ ?_
        rw [← mul_sub, abs_mul]
        refine mul_le_mul (ha n) ?_ (abs_nonneg _)
          (mul_nonneg hD ArithmeticFunction.vonMangoldt_nonneg)
        rw [abs_le]
        rcases max_cases 0 (v - Real.log n) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases max_cases 0 (u - Real.log n) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
        constructor <;> linarith
    _ = D * (v - u) * ∑ n ∈ Icc 1 ⌊rexp v⌋₊, Λ n := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ ↦ by ring
    _ ≤ D * (v - u) * (2 * Real.log 2 * rexp v) :=
        mul_le_mul_of_nonneg_left (sum_Icc_one_vonMangoldt_le (exp_nonneg v))
          (mul_nonneg hD (sub_nonneg.2 huv))
    _ = 2 * Real.log 2 * D * rexp v * (v - u) := by ring

/-- The kernel `w ↦ max 0 w · e^{-s w}` of the transform of a logarithmic mean. -/
private noncomputable def ramp (s : ℂ) (w : ℝ) : ℂ := ((max 0 w : ℝ) : ℂ) * cexp (-s * w)

private lemma ramp_eq_indicator (s : ℂ) :
    ramp s = (Set.Ioi (0 : ℝ)).indicator fun w : ℝ ↦ (w : ℂ) ^ 1 * cexp (-s * w) := by
  ext w
  by_cases hw : 0 < w
  · simp [ramp, hw, max_eq_right hw.le]
  · simp [ramp, hw, max_eq_left (not_lt.1 hw)]

private lemma integral_ramp {s : ℂ} (hs : 0 < s.re) : ∫ w, ramp s w = 1 / s ^ 2 := by
  rw [ramp_eq_indicator, integral_indicator measurableSet_Ioi, laplace_pow hs 1]
  simp

private lemma integrable_ramp {s : ℂ} (hs : 0 < s.re) : Integrable (ramp s) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  refine .of_integral_ne_zero ?_
  rw [integral_ramp hs]
  exact one_div_ne_zero (pow_ne_zero 2 hs0)

private lemma ramp_sub_log_eq_zero {s : ℂ} {n : ℕ} {v : ℝ} (h : v ≤ Real.log n) :
    ramp s (v - Real.log n) = 0 := by
  simp [ramp, max_eq_left (sub_nonpos.2 h)]

/-- The Laplace transform of the logarithmic mean of a sequence with `|a n| ≤ D Λ(n)` is its
Dirichlet series divided by `s ^ 2`. -/
theorem integral_logMean_mul_cexp {a : ℕ → ℝ} {D : ℝ} (ha : ∀ n, |a n| ≤ D * Λ n)
    {s : ℂ} (hs : 1 < s.re) :
    ∫ v in Set.Ioi (0 : ℝ), (logMean a v : ℂ) * Complex.exp (-s * v) =
      LSeries (fun n ↦ (a n : ℂ)) s / s ^ 2 := by
  have hD := nonneg_of_abs_le_mul_vonMangoldt ha
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have ha0 : a 0 = 0 := by simpa using ha 0
  let F (n : ℕ) (v : ℝ) : ℂ := (a n : ℂ) * cexp (-s * Real.log n) * ramp s (v - Real.log n)
  have hF_int (n : ℕ) : Integrable (F n) :=
    ((integrable_ramp hs0).comp_sub_right (Real.log n)).const_mul _
  have h_exp (n : ℕ) (hn : n ≠ 0) : cexp (-s * Real.log n) = ((n : ℂ) ^ s)⁻¹ := by
    rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hn), ← natCast_log, ← Complex.exp_neg]
    congr 1
    ring
  have h_sum (v : ℝ) : (logMean a v : ℂ) * cexp (-s * v) = ∑' n, F n v := by
    rw [tsum_eq_sum (s := Icc 1 ⌊rexp v⌋₊), logMean_eq_sum_max a le_rfl]
    · push_cast
      rw [sum_mul]
      refine sum_congr rfl fun n _ ↦ ?_
      have : cexp (-s * v) = cexp (-s * Real.log n) * cexp (-s * ((v - Real.log n : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp only [F, ramp, this]
      push_cast
      ring
    · intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [F, ha0]
      · have hlt : ⌊rexp v⌋₊ < n := by
          simp only [mem_Icc, not_and, not_le] at hn
          exact hn hn0
        have hlt' : rexp v < n := (Nat.floor_lt (exp_nonneg v)).1 hlt
        simp [F, ramp_sub_log_eq_zero ((Real.lt_log_iff_exp_lt (mod_cast hn0)).2 hlt').le]
  have h_term (n : ℕ) : ∫ v in Set.Ioi (0 : ℝ), F n v =
      LSeries.term (fun n ↦ (a n : ℂ)) s n / s ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [F, ha0]
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_const_mul,
        integral_sub_right_eq_self (ramp s), integral_ramp hs0, LSeries.term_of_ne_zero hn0.ne',
        h_exp n hn0.ne']
      · ring
      · intro v hv
        have hv' : v ≤ Real.log n :=
          (not_lt.1 hv).trans (Real.log_nonneg (mod_cast hn0))
        simp [F, ramp_sub_log_eq_zero hv']
  have h_summable : Summable fun n ↦ ∫ v in Set.Ioi (0 : ℝ), ‖F n v‖ := by
    have hΛ := (ArithmeticFunction.LSeriesSummable_vonMangoldt
      (s := (s.re : ℂ)) (by simpa using hs)).norm
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun v ↦ norm_nonneg _) (fun n ↦ ?_)
      (hΛ.mul_left (D * ∫ w, ‖ramp s w‖))
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [F, ha0]
    · have hn_pos : (0 : ℝ) < n := mod_cast hn0
      have h_norm (v : ℝ) : ‖F n v‖ =
          |a n| * (n : ℝ)⁻¹ ^ s.re * ‖ramp s (v - Real.log n)‖ := by
        have hre : (-s * (Real.log n : ℂ)).re = -(Real.log n * s.re) := by
          rw [neg_mul, neg_re, re_mul_ofReal, mul_comm]
        simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
        congr 2
        rw [Real.inv_rpow hn_pos.le, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
      calc ∫ v in Set.Ioi (0 : ℝ), ‖F n v‖ ≤ ∫ v, ‖F n v‖ :=
            setIntegral_le_integral (hF_int n).norm (.of_forall fun v ↦ norm_nonneg _)
        _ = |a n| * (n : ℝ)⁻¹ ^ s.re * ∫ w, ‖ramp s w‖ := by
            simp only [h_norm]
            rw [integral_const_mul, integral_sub_right_eq_self fun w ↦ ‖ramp s w‖]
        _ ≤ D * Λ n * (n : ℝ)⁻¹ ^ s.re * ∫ w, ‖ramp s w‖ := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha n)
              (Real.rpow_nonneg (by positivity) _)) (integral_nonneg fun w ↦ norm_nonneg _)
        _ = D * (∫ w, ‖ramp s w‖) * ‖LSeries.term (fun n ↦ (Λ n : ℂ)) (s.re : ℂ) n‖ := by
            simp only [LSeries.norm_term_eq, hn0.ne', ↓reduceIte, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)),
              Complex.ofReal_re]
            rw [Real.inv_rpow hn_pos.le]
            ring
  calc ∫ v in Set.Ioi (0 : ℝ), (logMean a v : ℂ) * cexp (-s * v)
      = ∫ v in Set.Ioi (0 : ℝ), ∑' n, F n v := by simp only [h_sum]
    _ = ∑' n, ∫ v in Set.Ioi (0 : ℝ), F n v :=
        (integral_tsum_of_summable_integral_norm (fun n ↦ (hF_int n).restrict) h_summable).symm
    _ = LSeries (fun n ↦ (a n : ℂ)) s / s ^ 2 := by
        simp only [h_term, tsum_div_const, LSeries]

private lemma measurable_logMean (a : ℕ → ℝ) : Measurable (logMean a) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N v ↦ ∑ n ∈ Icc 1 N, a n * max 0 (v - Real.log n)) (fun N ↦ ?_) ?_
  · have hc : Continuous fun v : ℝ ↦ ∑ n ∈ Icc 1 N, a n * max 0 (v - Real.log n) :=
      continuous_finsetSum _ fun n _ ↦ by fun_prop
    exact hc.measurable
  · rw [tendsto_pi_nhds]
    intro v
    exact tendsto_atTop_of_eventually_const (i₀ := ⌊rexp v⌋₊)
      fun N hN ↦ (logMean_eq_sum_max a hN).symm

private lemma integral_expMean_mul_cexp {a : ℕ → ℝ} {D : ℝ} (ha : ∀ n, |a n| ≤ D * Λ n) (p : ℝ)
    {s : ℂ} (hs : 1 < s.re) :
    ∫ v in Set.Ioi (0 : ℝ),
        ((rexp (-v) * (logMean a v - p * (rexp v - 1 - v)) : ℝ) : ℂ) * cexp ((1 - s) * v) =
      LSeries (fun n ↦ (a n : ℂ)) s / s ^ 2 - p / (s ^ 2 * (s - 1)) := by
  have hs0 : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hs1_ne : s - 1 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.1 h] at hs
    norm_num at hs
  have h1s_ne : 1 - s ≠ 0 := fun h ↦ hs1_ne (by linear_combination -h)
  have h1 : (1 - s).re < 0 := by
    simp only [sub_re, one_re]
    linarith
  have h2 : (-s).re < 0 := by simpa using hs0
  have hpt (v : ℝ) :
      ((rexp (-v) * (logMean a v - p * (rexp v - 1 - v)) : ℝ) : ℂ) * cexp ((1 - s) * v) =
        (logMean a v : ℂ) * cexp (-s * v) -
          p * (cexp ((1 - s) * v) - cexp (-s * v) - (v : ℂ) ^ 1 * cexp (-s * v)) := by
    have e1 : cexp ((1 - s) * v) = cexp v * cexp (-s * v) := by
      rw [← Complex.exp_add]
      ring_nf
    have e2 : cexp (-(v : ℂ)) * cexp v = 1 := by
      rw [← Complex.exp_add]
      simp
    push_cast
    rw [e1]
    linear_combination ((logMean a v : ℂ) - p * (cexp v - 1 - v)) * cexp (-s * v) * e2
  have hI1 : IntegrableOn (fun v : ℝ ↦ (logMean a v : ℂ) * cexp (-s * v)) (Set.Ioi 0) := by
    have hg : IntegrableOn (fun v : ℝ ↦ 2 * Real.log 2 * D * rexp ((1 - s.re) * v)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
    refine Integrable.mono' hg ?_ (.of_forall fun v ↦ ?_)
    · have := measurable_logMean a
      exact (by fun_prop :
        Measurable fun v : ℝ ↦ (logMean a v : ℂ) * cexp (-s * v)).aestronglyMeasurable
    · have hre : (-s * (v : ℂ)).re = -(s.re * v) := by rw [neg_mul, neg_re, re_mul_ofReal]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre,
        show (1 - s.re) * v = v + -(s.re * v) by ring, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_logMean_le ha v) (exp_pos _).le
  have hI2 : IntegrableOn (fun v : ℝ ↦ cexp ((1 - s) * v)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi h1 0
  have hI3 : IntegrableOn (fun v : ℝ ↦ cexp (-s * v)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi h2 0
  have hI4 : IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ 1 * cexp (-s * v)) (Set.Ioi 0) := by
    refine .of_integral_ne_zero ?_
    rw [laplace_pow hs0 1]
    simp [hs_ne]
  have hI23 : IntegrableOn (fun v : ℝ ↦ cexp ((1 - s) * v) - cexp (-s * v)) (Set.Ioi 0) :=
    hI2.sub hI3
  have hI234 : IntegrableOn
      (fun v : ℝ ↦ cexp ((1 - s) * v) - cexp (-s * v) - (v : ℂ) ^ 1 * cexp (-s * v))
      (Set.Ioi 0) := hI23.sub hI4
  have hI234' : IntegrableOn
      (fun v : ℝ ↦ (p : ℂ) * (cexp ((1 - s) * v) - cexp (-s * v) - (v : ℂ) ^ 1 * cexp (-s * v)))
      (Set.Ioi 0) := hI234.const_mul _
  simp only [hpt]
  rw [integral_sub hI1 hI234', integral_const_mul, integral_sub hI23 hI4, integral_sub hI2 hI3,
    integral_logMean_mul_cexp ha hs, integral_exp_mul_complex_Ioi h1,
    integral_exp_mul_complex_Ioi h2, laplace_pow hs0 1]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, Nat.factorial_one, Nat.cast_one]
  field_simp
  ring

private lemma abs_expMean_sub_le {a : ℕ → ℝ} {D p : ℝ} (ha : ∀ n, |a n| ≤ D * Λ n)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ u + 1) :
    |rexp (-v) * (logMean a v - p * (rexp v - 1 - v)) -
        rexp (-u) * (logMean a u - p * (rexp u - 1 - u))| ≤ (3 * D + 1) * (v - u) := by
  have hD := nonneg_of_abs_le_mul_vonMangoldt ha
  have hT1 := abs_logMean_sub_logMean_le ha huv
  have hT2 := abs_logMean_le ha u
  obtain ⟨d, rfl⟩ : ∃ d, v = u + d := ⟨v - u, by ring⟩
  have hd0 : 0 ≤ d := by linarith
  have hd1 : d ≤ 1 := by linarith
  rw [add_sub_cancel_left] at hT1 ⊢
  have hx : rexp (-u) * rexp u = 1 := by rw [← Real.exp_add]; simp
  have hxv : rexp (-(u + d)) * rexp (u + d) = 1 := by rw [← Real.exp_add]; simp
  have hdd : rexp (-d) * rexp d = 1 := by rw [← Real.exp_add]; simp
  have hxpos := exp_pos (-u)
  have hypos := exp_pos (-d)
  have hy : rexp (-(u + d)) = rexp (-u) * rexp (-d) := by rw [← Real.exp_add]; congr 1; ring
  have hy1 : 1 - d ≤ rexp (-d) := by linarith [Real.add_one_le_exp (-d)]
  have hy3 : rexp (-d) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hy2 : rexp (-d) * (1 + d) ≤ 1 := by
    rw [← hdd]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp d]) hypos.le
  have hxu : rexp (-u) * (1 + u) ≤ 1 := by
    rw [← hx]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) hxpos.le
  have hX : |rexp (-(u + d)) * (logMean a (u + d) - logMean a u)| ≤ 2 * Real.log 2 * D * d := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    calc rexp (-(u + d)) * |logMean a (u + d) - logMean a u|
        ≤ rexp (-(u + d)) * (2 * Real.log 2 * D * rexp (u + d) * d) :=
          mul_le_mul_of_nonneg_left hT1 (exp_pos _).le
      _ = 2 * Real.log 2 * D * d * (rexp (-(u + d)) * rexp (u + d)) := by ring
      _ = 2 * Real.log 2 * D * d := by rw [hxv, mul_one]
  have hY0 : 0 ≤ rexp (-u) - rexp (-(u + d)) := by
    rw [hy]
    nlinarith
  have hY1 : rexp (-u) - rexp (-(u + d)) ≤ rexp (-u) * d := by
    rw [hy]
    nlinarith
  have hY : |(rexp (-u) - rexp (-(u + d))) * logMean a u| ≤ 2 * Real.log 2 * D * d := by
    rw [abs_mul, abs_of_nonneg hY0]
    calc (rexp (-u) - rexp (-(u + d))) * |logMean a u|
        ≤ rexp (-u) * d * (2 * Real.log 2 * D * rexp u) :=
          mul_le_mul hY1 hT2 (abs_nonneg _) (mul_nonneg hxpos.le hd0)
      _ = 2 * Real.log 2 * D * d * (rexp (-u) * rexp u) := by ring
      _ = 2 * Real.log 2 * D * d := by rw [hx, mul_one]
  have hW0 : 0 ≤ (1 + u) * rexp (-u) - (1 + (u + d)) * rexp (-(u + d)) := by
    have h1 : (1 + (u + d)) * rexp (-d) ≤ (1 + u) * (rexp (-d) * (1 + d)) := by
      nlinarith [mul_nonneg (mul_nonneg hu hd0) hypos.le]
    have h2 : (1 + u) * (rexp (-d) * (1 + d)) ≤ (1 + u) * 1 :=
      mul_le_mul_of_nonneg_left hy2 (by linarith)
    have h3 : 0 ≤ rexp (-u) * ((1 + u) - (1 + (u + d)) * rexp (-d)) :=
      mul_nonneg hxpos.le (by linarith)
    rw [hy]
    linarith
  have hW1 : (1 + u) * rexp (-u) - (1 + (u + d)) * rexp (-(u + d)) ≤ d := by
    have h1 : (1 + u) - (1 + (u + d)) * rexp (-d) ≤ d * (1 + u) := by
      have : (1 + (u + d)) * (1 - d) ≤ (1 + (u + d)) * rexp (-d) :=
        mul_le_mul_of_nonneg_left hy1 (by linarith)
      nlinarith [mul_nonneg hd0 (sub_nonneg.2 hd1)]
    have h2 : rexp (-u) * ((1 + u) - (1 + (u + d)) * rexp (-d)) ≤ rexp (-u) * (d * (1 + u)) :=
      mul_le_mul_of_nonneg_left h1 hxpos.le
    have h3 : d * (rexp (-u) * (1 + u)) ≤ d * 1 := mul_le_mul_of_nonneg_left hxu hd0
    rw [hy]
    linarith
  have hpW0 : 0 ≤ p * ((1 + u) * rexp (-u) - (1 + (u + d)) * rexp (-(u + d))) :=
    mul_nonneg hp0 hW0
  have hpW1 : p * ((1 + u) * rexp (-u) - (1 + (u + d)) * rexp (-(u + d))) ≤ d :=
    (mul_le_of_le_one_left hW0 hp1).trans hW1
  have key : rexp (-(u + d)) * (logMean a (u + d) - p * (rexp (u + d) - 1 - (u + d))) -
      rexp (-u) * (logMean a u - p * (rexp u - 1 - u)) =
      rexp (-(u + d)) * (logMean a (u + d) - logMean a u) -
        (rexp (-u) - rexp (-(u + d))) * logMean a u -
        p * ((1 + u) * rexp (-u) - (1 + (u + d)) * rexp (-(u + d))) := by
    linear_combination (-p) * hxv + p * hx
  have h4 : 4 * Real.log 2 * D * d ≤ 3 * D * d := by
    nlinarith [mul_nonneg hD hd0, Real.log_two_lt_d9]
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  rw [key, abs_le]
  constructor <;> linarith

/-- **The logarithmic mean with a power saving.** If `|a n| ≤ D Λ(n)` and the Dirichlet series of
`a` is `p / (s - 1) + G s` in `re s > 1`, with `G` holomorphic and at most `K log (Q + |im s|)` in
norm on `re s ≥ 249 / 256`, then
`|logMean a u - p (e^u - 1 - u)| ≤ (3 D + 1 + 153 K log Q) (u + 1) e^{125 u / 128}` for `u ≥ 1`. -/
theorem abs_logMean_sub_le {a : ℕ → ℝ} {D p K Q : ℝ} {G : ℂ → ℂ}
    (ha : ∀ n, |a n| ≤ D * Λ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hQ : 4 ≤ Q) (hK : 0 ≤ K)
    (hLS : ∀ s : ℂ, 1 < s.re → LSeries (fun n ↦ (a n : ℂ)) s = p / (s - 1) + G s)
    (hG : ∀ s : ℂ, 249 / 256 ≤ s.re →
      DifferentiableAt ℂ G s ∧ ‖G s‖ ≤ K * Real.log (Q + |s.im|))
    {u : ℝ} (hu : 1 ≤ u) :
    |logMean a u - p * (Real.exp u - 1 - u)| ≤
      (3 * D + 1 + 153 * K * Real.log Q) * (u + 1) * Real.exp (125 / 128 * u) := by
  have hQ0 : 0 < Q := by linarith
  have hℓ : 1 ≤ Real.log Q := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_le_log (by norm_num) hQ
    linarith [Real.log_two_gt_d9]
  have hR : Measurable fun v : ℝ ↦ rexp (-v) * (logMean a v - p * (rexp v - 1 - v)) := by
    have := measurable_logMean a
    fun_prop
  have h_transform : ∀ s : ℂ, 2 < s.re →
      ((s - 1) * G s / s ^ 2 - (1 - 1) * G 1 / 1 ^ 2) / (s - 1) =
        ∫ v in Set.Ioi (0 : ℝ),
          ((rexp (-v) * (logMean a v - p * (rexp v - 1 - v)) : ℝ) : ℂ) * cexp ((1 - s) * v) := by
    intro s hs
    have hs1 : 1 < s.re := by linarith
    have hs_ne : s ≠ 0 := fun h ↦ by
      rw [h] at hs1
      norm_num at hs1
    have hs1_ne : s - 1 ≠ 0 := fun h ↦ by
      rw [sub_eq_zero.1 h] at hs
      norm_num at hs
    rw [integral_expMean_mul_cexp ha p hs1, hLS s hs1]
    field_simp
    ring
  have hF : ∀ s : ℂ, 1 - 7 / 256 ≤ s.re →
      DifferentiableAt ℂ (fun s : ℂ ↦ (s - 1) * G s / s ^ 2) s ∧
        ‖(s - 1) * G s / s ^ 2‖ ≤ 9 * K * Real.log Q := by
    intro s hs
    have hs' : 249 / 256 ≤ s.re := by linarith
    obtain ⟨hGd, hGb⟩ := hG s hs'
    have hr : 249 / 256 ≤ ‖s‖ := hs'.trans (Complex.re_le_norm s)
    have hr0 : 0 < ‖s‖ := by linarith
    have hs_ne : s ≠ 0 := norm_pos_iff.1 hr0
    refine ⟨((differentiableAt_id.sub_const 1).mul hGd).div (differentiableAt_id.pow 2)
      (pow_ne_zero 2 hs_ne), ?_⟩
    have ht0 : 0 ≤ |s.im| := abs_nonneg _
    have ht : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    have hlog : Real.log (Q + |s.im|) ≤ Real.log Q + ‖s‖ / 4 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (Q + |s.im|) / Q by positivity)
      rw [Real.log_div (by positivity) hQ0.ne'] at h1
      have h2 : (Q + |s.im|) / Q - 1 = |s.im| / Q := by field
      have h3 : |s.im| / Q ≤ ‖s‖ / 4 := div_le_div₀ hr0.le ht (by norm_num) hQ
      linarith
    have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
    have h2 : ‖s‖ + 1 ≤ 3 * ‖s‖ := by linarith
    have h3 : Real.log Q + ‖s‖ / 4 ≤ 3 * Real.log Q * ‖s‖ := by
      nlinarith [mul_nonneg (sub_nonneg.2 hℓ) hr0.le, mul_nonneg (zero_le_one.trans hℓ)
        (sub_nonneg.2 hr)]
    rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (pow_pos hr0 2)]
    calc ‖s - 1‖ * ‖G s‖ ≤ (3 * ‖s‖) * (K * (3 * Real.log Q * ‖s‖)) :=
          mul_le_mul (h1.trans h2)
            (hGb.trans (mul_le_mul_of_nonneg_left (hlog.trans h3) hK)) (norm_nonneg _)
            (by positivity)
      _ = 9 * K * Real.log Q * ‖s‖ ^ 2 := by ring
  have h_exp : max 1 (max (7 / 256 / 2 : ℝ) (3 / 128 * (7 / 256) / (7 / 256 - 3 / 128))) <
      rexp (2 * (3 / 128) * u) := by
    rw [max_eq_left (max_le (by norm_num) (by norm_num))]
    have h0 : 0 < 2 * (3 / 128) * u := by linarith
    linarith [Real.add_one_lt_exp h0.ne']
  have key := abs_le_exp_neg_of_transform (L := 3 * D + 1) hR
    (fun u v hu huv hv ↦ abs_expMean_sub_le ha hp0 hp1 hu huv hv) h_transform
    (η := 7 / 256) (M := 9 * K * Real.log Q) (by norm_num) hF (γ := 3 / 128) (by norm_num)
    (by norm_num) hu h_exp
  have he5 : (4 / (7 / 256) : ℝ) ≤ rexp 5 := by
    have h5 : rexp 5 = rexp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h1 : (2.718 : ℝ) ^ 5 ≤ rexp 1 ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
    rw [h5]
    norm_num at h1 ⊢
    linarith
  have hA0 : 0 ≤ Real.log (4 / (7 / 256)) := Real.log_nonneg (by norm_num)
  have hA : |Real.log (4 / (7 / 256))| ≤ 5 := by
    rw [abs_of_nonneg hA0]
    exact (Real.log_le_iff_le_exp (by norm_num)).2 he5
  have hE : rexp 1 * (1 + |Real.log (4 / (7 / 256))| + 2 * (3 / 128) * u) ≤ 17 * (u + 1) := by
    calc rexp 1 * (1 + |Real.log (4 / (7 / 256))| + 2 * (3 / 128) * u)
        ≤ 2.72 * (6 + 2 * (3 / 128) * u) :=
          mul_le_mul (by linarith [Real.exp_one_lt_d9]) (by linarith) (by positivity)
            (by norm_num)
      _ ≤ 17 * (u + 1) := by linarith
  have hKℓ : 0 ≤ 9 * K * Real.log Q := by positivity
  have hRu : |rexp (-u) * (logMean a u - p * (rexp u - 1 - u))| ≤
      (3 * D + 1 + 153 * K * Real.log Q) * (u + 1) * rexp (-(3 / 128 * u)) := by
    refine key.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    have := mul_le_mul_of_nonneg_left hE hKℓ
    linarith
  rw [abs_mul, abs_of_pos (exp_pos _)] at hRu
  calc |logMean a u - p * (rexp u - 1 - u)|
      = rexp u * (rexp (-u) * |logMean a u - p * (rexp u - 1 - u)|) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ rexp u * ((3 * D + 1 + 153 * K * Real.log Q) * (u + 1) * rexp (-(3 / 128 * u))) :=
        mul_le_mul_of_nonneg_left hRu (exp_pos _).le
    _ = (3 * D + 1 + 153 * K * Real.log Q) * (u + 1) * (rexp u * rexp (-(3 / 128 * u))) := by
        ring
    _ = (3 * D + 1 + 153 * K * Real.log Q) * (u + 1) * rexp (125 / 128 * u) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- **Tent sums with a power saving.** If `|a n| ≤ D Λ(n)` and the Dirichlet series of `a` is
`p / (s - 1) + G s` in `re s > 1`, with `G` holomorphic and at most `K log (Q + |im s|)` in norm on
`re s ≥ 249 / 256`, then the sum of `a` against the tent of height one on the logarithmic interval
`(V, V + 1/4)` is `p · 8 (e^{1/8} - 1)² e^V` up to
`64 (3 D + 1 + 153 K log Q) (V + 1) e^{125 V / 128}`, for `V ≥ 1`. -/
theorem abs_tentSum_sub_le {a : ℕ → ℝ} {D p K Q : ℝ} {G : ℂ → ℂ}
    (ha : ∀ n, |a n| ≤ D * Λ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hQ : 4 ≤ Q) (hK : 0 ≤ K)
    (hLS : ∀ s : ℂ, 1 < s.re → LSeries (fun n ↦ (a n : ℂ)) s = p / (s - 1) + G s)
    (hG : ∀ s : ℂ, 249 / 256 ≤ s.re →
      DifferentiableAt ℂ G s ∧ ‖G s‖ ≤ K * Real.log (Q + |s.im|))
    {V : ℝ} (hV : 1 ≤ V) :
    |tentSum a V - p * (8 * (Real.exp (1 / 8) - 1) ^ 2) * Real.exp V| ≤
      64 * (3 * D + 1 + 153 * K * Real.log Q) * (V + 1) * Real.exp (125 / 128 * V) := by
  have hD := nonneg_of_abs_le_mul_vonMangoldt ha
  have hℓ : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  have hmain (y : ℝ) (hy : 1 ≤ y) := abs_logMean_sub_le ha hp0 hp1 hQ hK hLS hG hy
  set c : ℝ := 3 * D + 1 + 153 * K * Real.log Q with hc_def
  have hc : 0 ≤ c := by positivity
  have he4 : rexp (1 / 4) ≤ 4 / 3 := by
    have h1 : rexp (-(1 / 4)) * rexp (1 / 4) = 1 := by rw [← Real.exp_add]; simp
    have h2 := Real.add_one_le_exp (-(1 / 4) : ℝ)
    nlinarith [exp_pos (1 / 4 : ℝ)]
  have hfac : (V + 5 / 4) * rexp (1 / 4) ≤ 5 / 3 * (V + 1) := by
    calc (V + 5 / 4) * rexp (1 / 4) ≤ (V + 5 / 4) * (4 / 3) :=
          mul_le_mul_of_nonneg_left he4 (by linarith)
      _ ≤ 5 / 3 * (V + 1) := by linarith
  have hX : 0 ≤ c * (V + 1) * rexp (125 / 128 * V) := by positivity
  have hB (y : ℝ) (hy1 : 1 ≤ y) (hy : y ≤ V + 1 / 4) :
      |logMean a y - p * (rexp y - 1 - y)| ≤ 5 / 3 * (c * (V + 1) * rexp (125 / 128 * V)) := by
    calc |logMean a y - p * (rexp y - 1 - y)| ≤ c * (y + 1) * rexp (125 / 128 * y) := hmain y hy1
      _ ≤ c * (V + 5 / 4) * rexp (125 / 128 * V + 1 / 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hc)
            (exp_le_exp.2 (by linarith)) (exp_pos _).le (mul_nonneg hc (by linarith))
      _ = c * rexp (125 / 128 * V) * ((V + 5 / 4) * rexp (1 / 4)) := by
          rw [Real.exp_add]
          ring
      _ ≤ c * rexp (125 / 128 * V) * (5 / 3 * (V + 1)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = 5 / 3 * (c * (V + 1) * rexp (125 / 128 * V)) := by ring
  have e8 : rexp (V + 1 / 8) = rexp V * rexp (1 / 8) := Real.exp_add _ _
  have e4 : rexp (V + 1 / 4) = rexp V * rexp (1 / 8) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have key : tentSum a V - p * (8 * (rexp (1 / 8) - 1) ^ 2) * rexp V =
      8 * ((logMean a (V + 1 / 4) - p * (rexp (V + 1 / 4) - 1 - (V + 1 / 4))) -
        2 * (logMean a (V + 1 / 8) - p * (rexp (V + 1 / 8) - 1 - (V + 1 / 8))) +
        (logMean a V - p * (rexp V - 1 - V))) := by
    rw [tentSum_eq]
    linear_combination (8 * p) * e4 - (16 * p) * e8
  have h4 := abs_le.1 (hB (V + 1 / 4) (by linarith) le_rfl)
  have h8 := abs_le.1 (hB (V + 1 / 8) (by linarith) (by linarith))
  have h0 := abs_le.1 (hB V hV (by linarith))
  rw [key, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  refine (mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩ :
    _ ≤ 4 * (5 / 3 * (c * (V + 1) * rexp (125 / 128 * V)))) (by norm_num)).trans ?_ <;>
  linarith

end New
