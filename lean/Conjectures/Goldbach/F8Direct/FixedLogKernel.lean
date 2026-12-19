import Conjectures.Goldbach.F8Direct.FixedPointIntervals

namespace F8Direct.FixedLog
noncomputable section

def series6 (u : ℝ) : ℝ :=
  2*∑ i ∈ Finset.range 6, u^(2*i+1)/(2*i+1)

theorem series6_error {u : ℝ} (hu : |u| ≤ 1/5) :
    |Real.log ((1+u)/(1-u))-series6 u| ≤ 1/500000000 := by
  have hu1 : |u| < 1 := hu.trans_lt (by norm_num)
  have h := Real.sum_range_sub_log_div_le hu1 6
  have hs : u^2 ≤ (1/5:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hd : (24/25:ℝ) ≤ 1-u^2 := by nlinarith
  have hp : |u|^13 ≤ (1/5:ℝ)^13 := pow_le_pow_left₀ (abs_nonneg u) hu 13
  have hr : |u|^13/(1-u^2) ≤ (1/5:ℝ)^13/(24/25) := by
    exact div_le_div₀ (by positivity) hp (by norm_num) hd
  have he : |Real.log ((1+u)/(1-u))-series6 u| =
      2*|1/2*Real.log ((1+u)/(1-u))-
        ∑ i ∈ Finset.range 6, u^(2*i+1)/(2*i+1)| := by
    rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul]
    congr 1
    dsimp [series6]
    ring
  rw [he]
  norm_num only [Nat.reduceAdd,Nat.reduceMul] at h
  have ht := h.trans hr
  calc _ ≤ 2*((1/5:ℝ)^13/(24/25)) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ ≤ _ := by norm_num

theorem log_reduce {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    Real.log p = Real.log a + Real.log ((1+(p-a)/(p+a))/(1-(p-a)/(p+a))) := by
  have hs : p+a ≠ 0 := (add_pos hp ha).ne'
  have hd : 1-(p-a)/(p+a) = 2*a/(p+a) := by field_simp; ring
  have he : (1+(p-a)/(p+a))/(1-(p-a)/(p+a)) = p/a := by
    rw [hd]
    field_simp
    ring
  rw [he,Real.log_div hp.ne' ha.ne']
  ring

theorem normalized_parameter {p a : ℝ} (ha : 0 < a)
    (hlo : (2/3)*a ≤ p) (hhi : p ≤ (4/3)*a) :
    |(p-a)/(p+a)| ≤ 1/5 := by
  have hd : 0 < p+a := by linarith
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ hd).mpr
    linarith
  · apply (div_le_iff₀ hd).mpr
    linarith

theorem reduced_log_error {p a : ℝ} (ha : 0 < a)
    (hlo : (2/3)*a ≤ p) (hhi : p ≤ (4/3)*a) :
    |Real.log p-(Real.log a+series6 ((p-a)/(p+a)))| ≤ 1/500000000 := by
  have hp : 0 < p := by linarith
  rw [log_reduce hp ha]
  have he : Real.log a + Real.log ((1+(p-a)/(p+a))/(1-(p-a)/(p+a))) -
      (Real.log a+series6 ((p-a)/(p+a))) =
      Real.log ((1+(p-a)/(p+a))/(1-(p-a)/(p+a))) - series6 ((p-a)/(p+a)) := by ring
  rw [he]
  exact series6_error (normalized_parameter ha hlo hhi)

end
end F8Direct.FixedLog
