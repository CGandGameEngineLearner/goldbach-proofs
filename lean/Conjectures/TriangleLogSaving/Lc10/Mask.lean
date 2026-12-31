import Mathlib

namespace LCTen

/-- Concatenate two copies at each step, starting with a block of width p. -/
def spread (p v : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 =>
    let y := spread p v k
    y ||| (y <<< (p * 2^k))

private theorem spread_above {p v k i : ℕ} (hv : v < 2^p) (hi : p * 2^k ≤ i) :
    (spread p v k).testBit i = false := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, mul_one] at hi
    exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) hi))
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at hi
    rw [spread, Nat.testBit_or, Nat.testBit_shiftLeft, ih (i := i) (by omega),
      ih (i := i - p * 2^k) (by omega)]
    simp

theorem spread_bit {p v k i : ℕ} (hp : 0 < p) (hv : v < 2^p) (hi : i < p * 2^k) :
    (spread p v k).testBit i = v.testBit (i % p) := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, mul_one] at hi
    rw [spread, Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at hi
    rw [spread, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlo : i < p * 2^k
    · simp [Nat.not_le.mpr hlo, ih hlo]
    · have hge := le_of_not_gt hlo
      have hm : (i - p * 2^k) % p = i % p := by
        rw [← Nat.add_mul_mod_self_left (i - p * 2^k) p (2^k), Nat.sub_add_cancel hge]
      rw [spread_above hv hge, ih (i := i - p * 2^k) (by omega), hm]
      simp [hge]

def periodic (p v shift k : ℕ) : ℕ := spread p v k >>> shift

theorem periodic_bit {p v shift k i : ℕ} (hp : 0 < p) (hv : v < 2^p)
    (hi : i + shift < p * 2^k) :
    (periodic p v shift k).testBit i = v.testBit ((i + shift) % p) := by
  rw [periodic, Nat.testBit_shiftRight, Nat.add_comm shift i]
  exact spread_bit hp hv hi

end LCTen
