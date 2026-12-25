import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalPrimePowers
import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.QuadraticRecurrence

/-! The Hecke recurrence agrees with the quadratic recurrence. -/

namespace RamanujanTauMissesPrimes

theorem tau_pow_eq_quadraticImag {p : ℕ} (hp : p.Prime) {b : ℤ} (htau : tau p = 2 * b)
    (m : ℕ) : tau (p ^ m) = quadraticImag b ((p : ℤ) ^ 11 - b ^ 2) (m + 1) := by
  let d : ℤ := (p : ℤ) ^ 11 - b ^ 2
  have hB : b ^ 2 + d = (p : ℤ) ^ 11 := by dsimp [d]; ring
  change tau (p ^ m) = quadraticImag b d (m + 1)
  induction m using Nat.twoStepInduction with
  | zero => simp [tau_one]
  | one =>
    rw [pow_one, htau, quadraticImag_succ b d 1, quadraticReal_one, quadraticImag_one]
    ring
  | more m ih₀ ih₁ =>
    rw [tau_prime_pow (m := m + 2) hp (by omega),
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, htau, ih₀, ih₁]
    rw [show m + 2 + 1 = m + 1 + 2 by omega, quadraticImag_add_two b d (m + 1), hB]

end RamanujanTauMissesPrimes
