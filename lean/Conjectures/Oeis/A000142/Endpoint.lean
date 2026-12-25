import Mathlib
import Conjectures.Oeis.A000142.Theta

/- Adapted from Tariolle, brocard-ramanujan, BrocardEndpoint.lean
   branch palomar/erdos-398, blob 4d444ac7579e12cf836f565b125181e4ac176cc2.
   https://github.com/Tariolle/brocard-ramanujan/blob/palomar/erdos-398/BrocardEndpoint.lean
   Apache License 2.0. Changes: triangular factorials, Chebyshev and elementary log bounds. -/
namespace TriProof
open Real

/- Numerical endpoint only: the spectral-height input is not used in this file. -/

/-- The elementary lower bound log(n!) ≥ n (log n - 1). -/
private theorem brocard_fact_log (n : ℕ) :
    (n:ℝ) * (log (n:ℝ) - 1) ≤ log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne')]
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hv : 0 < (n:ℝ) + 1 := by positivity
    have hb := Real.log_le_sub_one_of_pos (div_pos hv hn')
    rw [Real.log_div hv.ne' hn'.ne'] at hb
    have hd := mul_le_mul_of_nonneg_right hb hn'.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn'.ne'] at hd
    rw [Nat.cast_succ]
    linarith only [hd, ih]

private theorem brocard_log_primorial {n : ℕ} (hn : 104976 ≤ n) :
    log (primorial n) ≤ 1.082 * n := by
  have h := theta_upper hn
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at h
  exact h

private theorem brocard_log_binomial (n : ℕ) :
    log ((n.choose (n/2) * (n+1):ℕ):ℝ) ≤ 0.695 * n + 14 := by
  have hp : (0:ℝ) < n.choose (n/2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hc : (n.choose (n/2):ℝ) ≤ (2:ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n (n/2)
  have hb := Real.log_le_log hp hc
  rw [Real.log_pow] at hb
  have hu : log 2 ≤ (0.694 : ℝ) := by linarith only [Real.log_two_lt_d9]
  have h2 := hb.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n))
  have hv : 0 < (n:ℝ) + 1 := by positivity
  have hi := Real.log_le_sub_one_of_pos (div_pos hv (by norm_num : (0:ℝ) < 1000000))
  rw [Real.log_div hv.ne' (by norm_num)] at hi
  have ht : log 1000000 ≤ (14 : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 1000000)
      (by norm_num : (1000000:ℝ) ≤ 2^20)
    rw [log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.log_mul hp.ne' hv.ne']
  linarith only [h2, hi, ht, Nat.cast_nonneg (α := ℝ) n]

lemma endpoint {n X : ℕ} (hn : 104976 ≤ n) (hx : 0 < X)
    (hf : 2 * n.factorial = X * (X+1)) :
    2 * (max (log ((X+1:ℕ):ℝ) / 3) 10 + 2.333) + 0.928 * log (primorial n) +
      0.536 * log ((n.choose (n/2) * (n+1):ℕ):ℝ) + 1.392 * log 3 <
    0.464 * (log X + log ((X+1:ℕ):ℝ)) := by
  have hn' : (104976:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : (11.56:ℝ) ≤ log n := by
    have hbig : ((2:ℝ)^4 * 3^8) ≤ n := le_trans (by norm_num) hn'
    have h := Real.log_le_log (by norm_num) hbig
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hf' : 2 * (n.factorial:ℝ) = X * ((X+1:ℕ):ℝ) := by exact_mod_cast hf
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast Nat.succ_le_of_lt hx
  have hxp : (0:ℝ) < X := by exact_mod_cast hx
  have hyp : (0:ℝ) < ((X+1:ℕ):ℝ) := by positivity
  have h1 := brocard_fact_log n
  have h2 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
  have h3 := congrArg Real.log hf'
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hxp.ne' hyp.ne'] at h3
  have hxy : 10.56 * (n:ℝ) ≤ log X + log ((X+1:ℕ):ℝ) := by
    linarith only [h1, h2, h3, Real.log_two_gt_d9]
  have hyx : log ((X+1:ℕ):ℝ) ≤ 1 + log X := by
    have hle : ((X+1:ℕ):ℝ) ≤ 2 * X := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hx']
    have hle' := Real.log_le_log hyp hle
    rw [Real.log_mul (by norm_num) hxp.ne'] at hle'
    linarith only [hle', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hmy : max (log ((X+1:ℕ):ℝ) / 3) 10 ≤ log ((X+1:ℕ):ℝ) / 3 + 10 := by
    have hny := Real.log_nonneg (by exact_mod_cast Nat.succ_pos X : (1:ℝ) ≤ ((X+1:ℕ):ℝ))
    exact max_le (by linarith only) (by linarith only [hny])
  linarith only [hn', hxy, hyx, hmy, brocard_log_primorial hn,
    brocard_log_binomial n, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

end TriProof
