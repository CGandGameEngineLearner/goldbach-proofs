import Conjectures.Goldbach.PoleLong.Tensor

/-! An unnormalised even-frequency Fejér kernel in real coordinates.
It is nonnegative on ALL pairs, so close pairs can be counted without
requiring cancellation on the complement. -/
noncomputable section
namespace HeckeShadow.EvenKernel
open Finset HeckeSparseMoments

def gap (i j : ℕ) := (i-j)+(j-i)
def wave (k : ℕ) (a : ℝ) := Real.cos (↑(2*k:ℕ) * a)
def square (M : ℕ) (a : ℝ) := ∑ i ∈ range M, ∑ j ∈ range M, wave (gap i j) a
def pair (M : ℕ) (a b : ℝ) :=
  ∑ i ∈ range M, ∑ j ∈ range M, wave (gap i j) a * wave (gap i j) b

theorem gap_lt {M i j : ℕ} (hi : i ∈ range M) (hj : j ∈ range M) : gap i j < M := by
  simp only [mem_range] at hi hj
  unfold gap
  omega

theorem gap_cos (i j : ℕ) (a : ℝ) :
    wave (gap i j) a = Real.cos (2*i*a - 2*j*a) := by
  unfold wave gap
  rcases le_total i j with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, ← Real.cos_neg (2*i*a - 2*j*a)]
    push_cast [Nat.cast_sub h]
    congr 1
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    push_cast [Nat.cast_sub h]
    congr 1
    ring

theorem square_nonneg (M : ℕ) (a : ℝ) : 0 ≤ square M a := by
  have he : square M a = (∑ i ∈ range M, Real.cos (2*i*a))^2 +
      (∑ i ∈ range M, Real.sin (2*i*a))^2 := by
    simp only [square, gap_cos, Real.cos_sub, sum_add_distrib, pow_two, sum_mul_sum]
  rw [he]
  positivity

theorem pair_identity (M : ℕ) (a b : ℝ) :
    2 * pair M a b = square M (a-b) + square M (a+b) := by
  unfold pair square
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold wave
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring

theorem pair_nonneg (M : ℕ) (a b : ℝ) : 0 ≤ pair M a b := by
  linarith [pair_identity M a b, square_nonneg M (a-b), square_nonneg M (a+b)]

theorem diagonal (M : ℕ) (a : ℝ) : (M:ℝ)^2 / 2 ≤ pair M a a := by
  have he := pair_identity M a a
  rw [sub_self, show square M 0 = (M:ℝ)^2 by simp [square, wave, pow_two]] at he
  linarith [square_nonneg M (a+a)]

theorem wave_close {n M k p q : ℕ} (hk : k < M) (hn : 4032 ≤ n)
    (hM : 256*(M:ℝ)^2 ≤ cutoff n) (hp : p ∈ central n) (hq : q ∈ central n)
    (h : |value q - value p| < 8 / cutoff n) :
    |wave k (angle q) - wave k (angle p)| ≤ 1/8 := by
  have he (r : ℕ) (hr : r ∈ central n) : Real.cos (angle r) = value r := by
    obtain ⟨hl,hu⟩ := abs_le.mp (large_value_bound hn hr)
    exact Real.cos_arccos hl hu
  have hc := cos_bound (2*k) (angle q) (angle p)
  rw [he q hq, he p hp] at hc
  have hb : (↑(2*k:ℕ):ℝ) ≤ 2*M := by exact_mod_cast (show 2*k ≤ 2*M by omega)
  refine hc.trans ((mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2)
    h.le (abs_nonneg _) (sq_nonneg _)).trans ?_)
  rw [← mul_div_assoc, div_le_iff₀ (show 0 < cutoff n from Real.exp_pos _)]
  linarith

theorem pair_close {n M p q : ℕ} (hn : 4032 ≤ n) (hM : 256*(M:ℝ)^2 ≤ cutoff n)
    (hp : p ∈ central n) (hq : q ∈ central n) (h : |value q - value p| < 8 / cutoff n) :
    3*(M:ℝ)^2/8 ≤ pair M (angle p) (angle q) := by
  have ht : pair M (angle p) (angle p) - pair M (angle p) (angle q) ≤
      ∑ _i ∈ range M, ∑ _j ∈ range M, (1:ℝ)/8 := by
    unfold pair
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul (Real.abs_cos_le_one _) (wave_close (gap_lt hi hj) hn hM hp hq h)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at ht
  linarith [diagonal M (angle p)]

end HeckeShadow.EvenKernel
