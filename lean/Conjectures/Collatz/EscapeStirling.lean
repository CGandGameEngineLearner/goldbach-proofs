import Mathlib

open Real Stirling

-- The numerator needs the other direction of Stirling's estimate.
-- Compare its normalized factorial to the very first positive term.
private lemma escFacUpper (n : ℕ) (hn : 0 < n) :
    log (n.factorial : ℝ) ≤ n * log n - n + log n / 2 + 1 := by
  have hu : log (stirlingSeq n) ≤ log (stirlingSeq 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact log_stirlingSeq'_antitone (Nat.zero_le m)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [log_stirlingSeq_formula n, stirlingSeq_one, log_div (exp_pos _).ne' (by positivity),
    log_exp, log_sqrt (by norm_num), log_mul (by norm_num) hn', log_div hn' (exp_pos _).ne',
    log_exp] at hu
  linarith

private lemma escLogConst :
    1 + log 5 / 2 ≤ log (2 * π) + log 2 := by
  have a : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  have b : log 5 ≤ log ((3 : ℝ) ^ 2) := log_le_log (by norm_num) (by norm_num)
  have c : log ((3 : ℝ) ^ 2) ≤ log (2 * π * 2) :=
    log_le_log (by norm_num) (by linarith [pi_gt_three])
  rw [log_mul (by positivity) (by norm_num)] at c
  rw [log_pow, Nat.cast_ofNat] at b c
  linarith

private lemma escEntropyIdentity (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x+y) * binEntropy (x / (x+y)) =
      (x+y) * log (x+y) - x * log x - y * log y := by
  have hz : 0 < x+y := by positivity
  have hs : 1 - x / (x+y) = y / (x+y) := by field_simp; ring
  rw [binEntropy, hs, log_inv, log_inv, log_div hx.ne' hz.ne', log_div hy.ne' hz.ne']
  field_simp
  ring

theorem Conjectures.Collatz.EscapeStirling : (by
  classical
  exact (∀ k t : ℕ, 0 < t → t < k → let p : ℝ := (t : ℝ) / k; 11 / 20 ≤ p → p ≤ 5 / 8 → Real.log (k.choose t : ℝ) ≤ Real.log 2 - Real.log k / 2 + (k : ℝ) * Real.binEntropy p)) := by
  intro k t ht htk
  let r := k - t
  have hr : 0 < r := Nat.sub_pos_of_lt htk
  have hk : 0 < k := lt_trans ht htk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have he : (t : ℝ) + r = k := by exact_mod_cast Nat.add_sub_of_le htk.le
  change 11 / 20 ≤ (t : ℝ) / k → (t : ℝ) / k ≤ 5 / 8 → _
  intro h1 h2
  have hl := (le_div_iff₀ hk').mp h1
  have hu := (div_le_iff₀ hk').mp h2
  -- The proportions guarantee a uniform lower bound on t (k-t).
  have hp : (k : ℝ)^2 ≤ 5 * (t : ℝ) * r := by
    have hb : 3 / 8 * (k : ℝ) ≤ r := by linarith
    have hm := mul_le_mul hl hb (by positivity) ht'.le
    nlinarith [sq_nonneg (k : ℝ)]
  have hs := log_le_log (by positivity) hp
  rw [log_pow, Nat.cast_ofNat, log_mul (by positivity) hr'.ne',
    log_mul (by norm_num) ht'.ne'] at hs
  have hc : 0 < (k.choose t : ℝ) := by exact_mod_cast Nat.choose_pos htk.le
  have hfac : (k.choose t : ℝ) * t.factorial * r.factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial htk.le
  have hlog := congrArg Real.log hfac
  rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity)] at hlog
  have hi := escEntropyIdentity t r ht' hr'
  rw [he] at hi
  change log (k.choose t : ℝ) ≤ log 2 - log k / 2 + k * binEntropy ((t : ℝ) / k)
  linarith only [he, hs, hi, hlog, escFacUpper k hk, escLogConst,
    le_log_factorial_stirling ht.ne', le_log_factorial_stirling hr.ne']
