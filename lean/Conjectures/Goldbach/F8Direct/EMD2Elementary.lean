import Mathlib

namespace F8Direct.EM10
open Finset
noncomputable section

theorem exp_one_ge_five_halves : (5 / 2 : ℝ) ≤ Real.exp 1 := by
  convert Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) using 1 <;> norm_num

theorem log_two_lt_one : Real.log 2 < 1 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  linarith [exp_one_ge_five_halves]

theorem log_le_eight {x : ℝ} (hx : 1 ≤ x) (hmax : x ≤ 1202) :
    0 ≤ Real.log x ∧ Real.log x ≤ 8 := by
  refine ⟨Real.log_nonneg hx, le_of_lt ?_⟩
  apply (Real.log_lt_iff_lt_exp (by linarith)).2
  have hp : (5 / 2 : ℝ)^8 ≤ (Real.exp 1)^8 :=
    pow_le_pow_left₀ (by norm_num) exp_one_ge_five_halves 8
  have he : (Real.exp 1)^8 = Real.exp 8 := by
    simpa using (Real.exp_nat_mul 1 8).symm
  rw [he] at hp
  norm_num at hp
  linarith

theorem inv_sqrt_add_three_le {x : ℝ} (hx : 0 ≤ x) :
    1 / Real.sqrt (x+3) ≤ (2/3) * (Real.sqrt (x+3) - Real.sqrt x) := by
  have ha : 0 < Real.sqrt (x+3) := Real.sqrt_pos.2 (by linarith)
  have hsq1 := Real.sq_sqrt (by linarith : 0 ≤ x+3)
  have hsq0 := Real.sq_sqrt hx
  apply (div_le_iff₀ ha).2
  nlinarith [sq_nonneg (Real.sqrt (x+3) - Real.sqrt x)]

theorem sum_inv_sqrt_progression_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ k ∈ range N, 1 / Real.sqrt (3*((k : ℝ)+1)+r)) ≤
      (2/3) * (Real.sqrt (3*(N : ℝ)+r) - Real.sqrt r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have h := inv_sqrt_add_three_le (show 0 ≤ 3*(N : ℝ)+r by positivity)
    rw [show 3*(N : ℝ)+r+3 = 3*((N : ℝ)+1)+r by ring] at h
    push_cast
    linarith

theorem two_progression_inv_sqrt_le :
    (∑ k ∈ range 399,
      (1 / Real.sqrt (3*((k : ℝ)+1)+1) +
       1 / Real.sqrt (3*((k : ℝ)+1)+2))) ≤ (136/3 : ℝ) := by
  rw [sum_add_distrib]
  have h1 := sum_inv_sqrt_progression_le 399 (r := 1) (by norm_num)
  have h2 := sum_inv_sqrt_progression_le 399 (r := 2) (by norm_num)
  norm_num at h1 h2
  have hs1 : Real.sqrt 1198 ≤ 35 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hs2 : Real.sqrt 1199 ≤ 35 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hs0 : (1 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  simp only [one_div]
  linarith

def logSquareWeight (x : ℝ) : ℝ := (Real.log x)^2 / Real.sqrt x

theorem logSquareWeight_le {x : ℝ} (hx : 1 ≤ x) (hmax : x ≤ 1202) :
    logSquareWeight x ≤ 64 * (1 / Real.sqrt x) := by
  obtain ⟨h0,h8⟩ := log_le_eight hx hmax
  have hs : (Real.log x)^2 ≤ 64 := by nlinarith
  simpa only [logSquareWeight, div_eq_mul_inv, one_mul] using
    mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (Real.sqrt_nonneg x))

theorem logSquareWeight_initial_le : logSquareWeight 1 + logSquareWeight 2 ≤ 1 := by
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 := log_two_lt_one
  have hs : (1 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  simp only [logSquareWeight, Real.log_one, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_div, zero_add]
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).2
  nlinarith

theorem finite_logSquareWeight_sum_le :
    (∑ m ∈ range 400,
      (logSquareWeight (3*(m : ℝ)+1) + logSquareWeight (3*(m : ℝ)+2))) ≤
        (8707/3 : ℝ) := by
  have htail : (∑ k ∈ range 399,
      (logSquareWeight (3*((k : ℝ)+1)+1) + logSquareWeight (3*((k : ℝ)+1)+2))) ≤
      64 * (136/3 : ℝ) := by
    calc _ ≤ ∑ k ∈ range 399,
        (64 * (1/Real.sqrt (3*((k : ℝ)+1)+1)) +
         64 * (1/Real.sqrt (3*((k : ℝ)+1)+2))) := by
          apply sum_le_sum
          intro k hk
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hk1 : (k : ℝ) ≤ 398 := by exact_mod_cast (show k ≤ 398 by have := mem_range.mp hk; omega)
          exact add_le_add (logSquareWeight_le (by linarith) (by linarith))
            (logSquareWeight_le (by linarith) (by linarith))
      _ = 64 * ∑ k ∈ range 399,
        (1/Real.sqrt (3*((k : ℝ)+1)+1) + 1/Real.sqrt (3*((k : ℝ)+1)+2)) := by
          simp only [mul_add, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left two_progression_inv_sqrt_le (by norm_num)
  rw [show 400 = 399+1 by rfl, sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_add]
  linarith [logSquareWeight_initial_le]

theorem inv_sqrt_tail_le {r : ℝ} (hr : 1 ≤ r) :
    1 / Real.sqrt (1200+r) ≤ (1/34 : ℝ) := by
  have hs : (34 : ℝ) ≤ Real.sqrt (1200+r) :=
    (Real.le_sqrt (by norm_num) (by linarith)).2 (by norm_num; linarith)
  exact one_div_le_one_div_of_le (by norm_num) hs

end
end F8Direct.EM10
