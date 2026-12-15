import Conjectures.Goldbach.PoleLong.PrimeFinish

/-! The energy saving can be asked as an integer problem. A pair contributes
the bit length of the integer quotient of its scale by its cross-difference. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset

def cross (i j : ℕ) := (coeffTau i ^ 2 * (j:ℤ)^11 - coeffTau j ^ 2 * (i:ℤ)^11).natAbs
def scale (i j : ℕ) := 16*i^11*j^11
def bits (i j : ℕ) :=
  if i = j then 0 else Nat.log 2 (scale i j / cross i j) + 1
def bitSum (Y : ℕ) := ∑ i ∈ pool Y, ∑ j ∈ pool Y, bits i j

theorem cross_eq {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (cross i j:ℝ) = 4*(i:ℝ)^11*j^11*|value i^2-value j^2| := by
  unfold cross
  rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,
    ← abs_of_pos (show 0 < 4*(i:ℝ)^11*j^11 by positivity),← abs_mul,mul_sub,
    square_integer hi,mul_right_comm (4:ℝ),square_integer hj]
  push_cast
  rfl

theorem bits_bound {Y i j : ℕ} (hi : i ∈ pool Y) (hj : j ∈ pool Y) :
    loss i j ≤ 2 * (bits i j:ℝ) := by
  by_cases he : i = j
  · simp [loss,bits,he]
  have hx := (pool_mem hi).1.pos
  have hy := (pool_mem hj).1.pos
  have hd := (pool_proper Y).diff hi hj he
  have hz : 0 < cross i j := by
    apply Nat.cast_pos (α:=ℝ) |>.mp
    rw [cross_eq hx hy]
    positivity
  have hb : scale i j < 2^(bits i j)*cross i j := by
    rw [bits,ite_eq_right he]
    exact (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have hb' : (scale i j:ℝ) < 2^(bits i j)*(cross i j:ℝ) := by exact_mod_cast hb
  rw [scale,cross_eq hx hy] at hb'
  push_cast at hb'
  have ha : 4 < (2:ℝ)^bits i j * |value i^2-value j^2| := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4*(i:ℝ)^11*j^11)
    linarith
  have ht : 16/(value i^2-value j^2)^2 ≤ ((2:ℝ)^bits i j)^2 := by
    rw [div_le_iff₀ (sq_pos_of_ne_zero hd),← sq_abs (value i^2-value j^2),← mul_pow]
    exact (show (16:ℝ) = 4^2 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) ha.le _)
  rw [loss,ite_eq_right he]
  refine (Real.log_le_log (by positivity) ht).trans ?_
  rw [Real.log_pow,Real.log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (bits i j)),Nat.cast_nonneg (α:=ℝ) (bits i j)]

theorem energy_bits (Y : ℕ) : energy (pool Y) ≤ 2*(bitSum Y:ℝ) := by
  unfold energy charge bitSum
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  exact sum_le_sum fun _ hj => bits_bound hi hj

end HeckeShadow.Jacobi
