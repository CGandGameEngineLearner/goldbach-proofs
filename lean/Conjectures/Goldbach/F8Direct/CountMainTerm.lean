import Mathlib

namespace F8Direct.CountMainTerm
noncomputable section

theorem log_pi_lower : (1144729/1000000 : ℝ) ≤ Real.log Real.pi := by
  have h := Real.sum_range_le_log_div
    (x := (17699/767699 : ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at h
  have he : Real.log (392699/125000 : ℝ) =
      Real.log 3 + Real.log (392699/375000 : ℝ) := by
    rw [← Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have hm := Real.log_le_log (by norm_num : (0:ℝ) < 392699/125000)
    (show (392699/125000:ℝ) ≤ Real.pi by linarith [Real.pi_gt_d6])
  rw [he] at hm
  linarith [Real.log_three_gt_d9]

theorem log_pi_upper : Real.log Real.pi ≤ (1144731/1000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add
    (x := (141593/6141593 : ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at h
  have he : Real.log (3141593/1000000 : ℝ) =
      Real.log 3 + Real.log (3141593/3000000 : ℝ) := by
    rw [← Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
    norm_num
  have hm := Real.log_le_log Real.pi_pos
    (show Real.pi ≤ (3141593/1000000:ℝ) by linarith [Real.pi_lt_d6])
  rw [he] at hm
  linarith [Real.log_three_lt_d9]

theorem logarithm_decomposition :
    Real.log (3*1000/(2*Real.pi*Real.exp 1)) =
      Real.log 3 + 2*Real.log 2 + 3*Real.log 5 - Real.log Real.pi - 1 := by
  rw [show (3:ℝ)*1000/(2*Real.pi*Real.exp 1) =
      (3*2^2*5^3)/(Real.pi*Real.exp 1) by ring,
    Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_exp]
  ring

theorem logarithm_bounds :
    (5168489386/1000000000:ℝ) ≤ Real.log (3*1000/(2*Real.pi*Real.exp 1)) ∧
    Real.log (3*1000/(2*Real.pi*Real.exp 1)) ≤ 51684913882/10000000000 := by
  rw [logarithm_decomposition]
  constructor
  · linarith [Real.log_two_gt_d9,Real.log_three_gt_d9,Real.log_five_gt_d9,log_pi_upper]
  · linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9,log_pi_lower]

theorem main_term_bounds :
    (164518/100 : ℝ) ≤ (1000/Real.pi)*Real.log (3*1000/(2*Real.pi*Real.exp 1)) ∧
    (1000/Real.pi)*Real.log (3*1000/(2*Real.pi*Real.exp 1)) ≤ 164519/100 := by
  have hb := logarithm_bounds
  have hlo : (164518/100:ℝ)*Real.pi ≤
      1000*Real.log (3*1000/(2*Real.pi*Real.exp 1)) := by
    linarith [Real.pi_lt_d6]
  have hhi : 1000*Real.log (3*1000/(2*Real.pi*Real.exp 1)) ≤
      (164519/100:ℝ)*Real.pi := by
    linarith [Real.pi_gt_d6]
  rw [div_mul_eq_mul_div]
  exact ⟨(le_div_iff₀ Real.pi_pos).mpr hlo,(div_le_iff₀ Real.pi_pos).mpr hhi⟩

end
end F8Direct.CountMainTerm
