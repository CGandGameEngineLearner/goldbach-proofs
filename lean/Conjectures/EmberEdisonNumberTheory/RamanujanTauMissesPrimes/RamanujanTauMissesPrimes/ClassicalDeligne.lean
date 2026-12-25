import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalArithmetic
import Conjectures.Goldbach.Deligne1974RamanujanPeterssonTauBound

namespace RamanujanTauMissesPrimes

theorem tau_deligne_sq (p : ℕ) (hp : p.Prime) : tau p ^ 2 ≤ 4 * (p : ℤ) ^ 11 :=
  Conjectures.Goldbach.Deligne1974RamanujanPeterssonTauBound p hp

theorem tau_deligne {p : ℕ} (hp : p.Prime) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  have hInt := tau_deligne_sq p hp
  have hReal : (tau p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by exact_mod_cast hInt
  have hs : ((p : ℝ) ^ ((11 : ℝ) / 2)) ^ (2 : ℕ) = (p : ℝ) ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg p),
      show (11 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((11 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  simpa only [mul_pow, hs, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using hReal

end RamanujanTauMissesPrimes
