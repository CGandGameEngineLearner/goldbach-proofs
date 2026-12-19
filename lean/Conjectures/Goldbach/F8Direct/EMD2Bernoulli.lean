import Conjectures.Goldbach.F8Direct.EM10Bernoulli

namespace F8Direct.EM10
open Finset
noncomputable section

private theorem odd5 : bernoulli' 5 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem even6 : bernoulli' 6 = 1/42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, odd5]

private theorem odd7 : bernoulli' 7 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem even8 : bernoulli' 8 = -1/30 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, odd5, even6, odd7]

theorem bernoulli_ten_value_real : (bernoulli 10 : ℝ) = 5/66 := by
  have h := bernoulli_ten 0
  rw [bernoulliFun_eval_zero] at h
  norm_num at h
  exact h

def bernoulliWeight (k : ℕ) : ℝ :=
  |(bernoulli (2*k) : ℝ)/(Nat.factorial (2*k) : ℝ)| * (3 : ℝ)^(2*k-1)

theorem bernoulliWeight_nonneg (k : ℕ) : 0 ≤ bernoulliWeight k := by
  unfold bernoulliWeight
  positivity

theorem bernoulliWeight_sum_eq :
    ∑ k ∈ Icc (1 : ℕ) 5, bernoulliWeight k = (293467/985600 : ℝ) := by
  norm_num [bernoulliWeight, Finset.sum_Icc_succ_top, bernoulli_ten_value_real,
    show (bernoulli 4 : ℝ) = -1/30 by norm_num [bernoulli],
    show (bernoulli 6 : ℝ) = 1/42 by norm_num [bernoulli, even6],
    show (bernoulli 8 : ℝ) = -1/30 by norm_num [bernoulli, even8]]

theorem bernoulliWeight_sum_le :
    ∑ k ∈ Icc (1 : ℕ) 5, bernoulliWeight k ≤ (3/10 : ℝ) := by
  rw [bernoulliWeight_sum_eq]
  norm_num

end
end F8Direct.EM10
