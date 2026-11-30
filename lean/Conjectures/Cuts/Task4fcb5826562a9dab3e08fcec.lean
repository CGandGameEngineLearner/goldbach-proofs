import Mathlib
import Conjectures.Cuts.Task86b49c18b96e99d39da726fc

theorem Conjectures.Cuts.Task4fcb5826562a9dab3e08fcec :
∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (20 : ℕ) → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1 := by
  intro x hx hx20
  have hlogTwo := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  have hlogTen : Real.log 10 ≤ 5 := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
      _ ≤ 5 := by
        rw [Real.log_pow]
        norm_num at hlogTwo ⊢
        linarith
  have hpow : (10 : ℝ) ^ (20 : ℕ) ≤ Real.exp 100 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    norm_num
    linarith
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 10 ^ (19 : ℕ)).trans hx
  have hlog := Real.log_pos hx1
  have hmul : 9e-7 * x ≤ 1e-6 * x :=
    mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
  exact (abs_le.mp (Conjectures.Cuts.Task86b49c18b96e99d39da726fc x hx.le (hx20.trans hpow))).2.trans
    (div_le_div_of_nonneg_right hmul hlog.le)
