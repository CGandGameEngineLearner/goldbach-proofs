import Mathlib

theorem Conjectures.GeneralizedRamanujan.ContinuousDecay : (by
  classical
  exact ∀ (r R C : ℝ) (N : ℕ), 0 ≤ r → r < R → Filter.Tendsto (fun n : ℕ => C*(1+(n:ℝ))^N*r^n/R^n) Filter.atTop (nhds 0)) := by
  intro r R C N hr hR
  have hR0 : 0 < R := lt_of_le_of_lt hr hR
  have hsmall := tendsto_pow_const_mul_const_pow_of_lt_one N
    (div_nonneg hr hR0.le) ((div_lt_one hR0).mpr hR)
  have hl : Filter.Tendsto (fun n : ℕ => (1 + (n : ℝ))^N * (r / R)^n)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (show Filter.Tendsto
      (fun n : ℕ => (2:ℝ)^N * ((n:ℝ)^N * (r/R)^n)) Filter.atTop (nhds 0) from ?_)
    · exact Filter.Eventually.of_forall (fun n => by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    · simpa only [mul_zero] using hsmall.const_mul ((2 : ℝ)^N)
  simpa only [div_pow, mul_div_assoc, mul_assoc, mul_zero] using hl.const_mul C
