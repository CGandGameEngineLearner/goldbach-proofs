import Mathlib

namespace F8Direct.EM10
open Finset
noncomputable section

private theorem b5 : bernoulli' 5 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose]

private theorem b6 : bernoulli' 6 = 1/42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,b5]

private theorem b7 : bernoulli' 7 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,b5,b6]

private theorem b8 : bernoulli' 8 = -1/30 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,b5,b6,b7]

private theorem b9 : bernoulli' 9 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,b5,b6,b7,b8]

private theorem b10 : bernoulli' 10 = 5/66 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ,Nat.choose,b5,b6,b7,b8,b9]

theorem bernoulli_ten (x : ℝ) : bernoulliFun 10 x =
    x^10-5*x^9+(15/2)*x^8-7*x^6+5*x^4-(3/2)*x^2+5/66 := by
  norm_num [bernoulliFun,Polynomial.bernoulli_def,Finset.sum_range_succ,
    bernoulli,Nat.choose,b5,b6,b7,b8,b9,b10]
  ring

theorem bernoulli_ten_abs_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |bernoulliFun 10 x| ≤ 5/66 := by
  let v := x*(1-x)
  have hv0 : 0 ≤ v := mul_nonneg hx0 (by linarith)
  have hv1 : v ≤ 1/4 := by dsimp [v]; nlinarith [sq_nonneg (x-1/2)]
  have he : bernoulliFun 10 x = 5/66-(v^5+(5/2)*v^4+3*v^3+(3/2)*v^2) := by
    rw [bernoulli_ten]
    dsimp [v]
    ring
  have hp0 : 0 ≤ v^5+(5/2)*v^4+3*v^3+(3/2)*v^2 := by positivity
  have hp1 : v^5+(5/2)*v^4+3*v^3+(3/2)*v^2 ≤ 155/1024 := by
    calc v^5+(5/2)*v^4+3*v^3+(3/2)*v^2
        ≤ (1/4:ℝ)^5+(5/2)*(1/4:ℝ)^4+3*(1/4:ℝ)^3+(3/2)*(1/4:ℝ)^2 := by gcongr
      _ = 155/1024 := by norm_num
  rw [he,abs_le]
  constructor <;> linarith

theorem periodic_bernoulli_ten_abs_le (x : ℝ) :
    |bernoulliFun 10 (Int.fract x)| ≤ 5/66 :=
  bernoulli_ten_abs_le (Int.fract_nonneg x) (Int.fract_lt_one x).le

theorem pure_rational_remainder_budget :
    (1000121:ℝ)^5/(11975040*19*20^19) < 21/25000 := by norm_num

theorem remainder_budget_fits : (21/25000:ℝ) < 7/8000 := by norm_num

end
end F8Direct.EM10
