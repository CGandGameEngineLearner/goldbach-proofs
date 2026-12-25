import Mathlib

/-! Data for the odd field cusp encoding (after Taoyu Zhu, Thm 2.1, p = 2).
Variable S = X of Z[X]; T = 219 S; all degrees in T are powers of two. -/

open Polynomial

namespace COF
noncomputable section

/-- the degree d = 4^(m+1), a power of two exceeding 2 * 3^m -/
def dd (m : ℕ) : ℕ := 4 ^ (m + 1)

def TT : ℤ[X] := C 219 * X

def JJ (m : ℕ) : ℤ[X] := C 149 + TT ^ dd m

def gg (m : ℕ) : ℤ[X] := C 151 + TT ^ dd m

def eps (i : ℕ) : ℤ := if i = 0 then 3 ^ 12 else 1

def cc (i : ℕ) : ℤ := if i = 0 then 182 else 328

/-- exponent of the extra factor: 2^(i+2) - 3 -/
def ee (i : ℕ) : ℕ := 2 ^ (i + 2) - 3

def ff (m i : ℕ) : ℤ[X] :=
  C (eps i) * (1 + 2 * TT ^ (3 ^ i) * JJ m) + JJ m ^ 3 * ((1 + TT ^ dd m) ^ ee i + C (2 * cc i))

def FF (m : ℕ) : ℤ[X] := gg m * ∏ i : Fin (m + 1), ff m i.val

theorem gg_eq (m : ℕ) : gg m = C 2 + JJ m := by
  simp only [gg, JJ]
  rw [show (151 : ℤ) = 2 + 149 by norm_num, C_add]; ring

theorem TT_pow (n : ℕ) : TT ^ n = C (219 ^ n) * X ^ n := by
  simp [TT, mul_pow]

theorem dd_pos (m : ℕ) : 0 < dd m := by unfold dd; positivity

theorem ee_add (i : ℕ) : ee i + 3 = 2 ^ (i + 2) := by
  unfold ee
  have : 4 ≤ 2 ^ (i + 2) := by
    rw [pow_add]; have := Nat.one_le_two_pow (n := i); omega
  omega

theorem dd_gt (m : ℕ) : 2 * 3 ^ m < dd m := by
  unfold dd
  induction m with
  | zero => norm_num
  | succ k ih => rw [pow_succ, pow_succ 4]; omega

theorem eps_odd (i : ℕ) : Odd (eps i) := by
  unfold eps; split_ifs <;> decide

theorem coeff0_ff (m i : ℕ) : (ff m i).coeff 0 = eps i + 149 ^ 3 * (1 + 2 * cc i) := by
  rw [coeff_zero_eq_eval_zero]
  simp [ff, JJ, TT, dd]

theorem coeff0_ff_mod4 (m i : ℕ) : (ff m i).coeff 0 % 4 = 2 := by
  rw [coeff0_ff]; unfold eps cc; split_ifs <;> norm_num

theorem coeff0_ff_mod219 (m i : ℕ) : (ff m i).coeff 0 % 219 = 1 := by
  rw [coeff0_ff]; unfold eps cc; split_ifs <;> norm_num

end
end COF
