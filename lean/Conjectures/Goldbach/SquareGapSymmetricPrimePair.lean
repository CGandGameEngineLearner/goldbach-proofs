import Mathlib

theorem Conjectures.Goldbach.SquareGapSymmetricPrimePair : (∀ X n k : ℕ,
  16 ≤ X → X ≤ n → n < 2 * X → Odd n → 2 ≤ k →
  2 * k ^ 2 < n → Nat.Prime (n - 2 * k ^ 2) → Nat.Prime (n + 2 * k ^ 2) →
  Odd (n - 2 * k ^ 2) ∧ Odd (n + 2 * k ^ 2) ∧
  n - 2 * k ^ 2 < n ∧ n < n + 2 * k ^ 2 ∧
  (n + 2 * k ^ 2) - (n - 2 * k ^ 2) = 4 * k ^ 2 ∧
  (n - 2 * k ^ 2) + (n + 2 * k ^ 2) = 2 * n ∧
  Even ((n + 2 * k ^ 2) - (n - 2 * k ^ 2)) ∧
  Nat.Coprime (n - 2 * k ^ 2) (n + 2 * k ^ 2) ∧
  ¬ (n - 2 * k ^ 2) ∣ (n + 2 * k ^ 2) ∧ ¬ (n + 2 * k ^ 2) ∣ (n - 2 * k ^ 2) ∧
  X < n + 2 * k ^ 2 ∧ n + 2 * k ^ 2 < 4 * X ∧
  ((n + 2 * k ^ 2) - (n - 2 * k ^ 2)) / 4 = k ^ 2 ∧
  IsSquare (((n + 2 * k ^ 2) - (n - 2 * k ^ 2)) / 4) ∧
  3 ≤ n - 2 * k ^ 2 ∧ k ^ 2 < n) := by
  intro X n k a b c d e f u v
  rw [Nat.odd_iff] at d
  have t : 0 < k ^ 2 := by positivity
  have i := u.two_le
  have j := (Nat.coprime_primes u v).mpr (by omega)
  have s : IsSquare (((n + 2 * k ^ 2) - (n - 2 * k ^ 2)) / 4) := ⟨k, by rw [← sq]; omega⟩
  simp only [Nat.odd_iff,even_iff_two_dvd,Nat.prime_dvd_prime_iff_eq u v,Nat.prime_dvd_prime_iff_eq v u]
  repeat' apply And.intro
  all_goals first | assumption | omega
