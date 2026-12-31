import Mathlib

theorem Conjectures.Goldbach.LogSquaredPrimePairModSixGap : (∀ N p q : ℕ,
  4 ≤ N → N < p → p < q → q < 2 * N →
  Nat.Prime p → Nat.Prime q → Odd p → Odd q → 6 ∣ q - p →
  6 ≤ q - p ∧ p + 6 ≤ q ∧ q - p < N ∧ (q - p) % 6 = 0 ∧
  2 ∣ q - p ∧ 3 ∣ q - p ∧
  p % 6 = q % 6 ∧ (p % 6 = 1 ∨ p % 6 = 5) ∧ (q % 6 = 1 ∨ q % 6 = 5) ∧
  p % 3 = q % 3 ∧ p % 3 ≠ 0 ∧ q % 3 ≠ 0 ∧ p % 2 = 1 ∧ q % 2 = 1 ∧
  Nat.Coprime p q ∧ ¬ p ∣ q ∧ ¬ q ∣ p ∧
  Even (p + q) ∧ 2 * N < p + q ∧ p + q < 4 * N ∧
  N < p ∧ p < q ∧ q < 2 * N) := by
  intro N p q a b c d u v i j e
  rw [Nat.odd_iff] at i j
  have h : ¬3 ∣ p := fun w => by have := u.eq_one_or_self_of_dvd 3 w; omega
  have t := (Nat.coprime_primes u v).mpr (by omega)
  simp only [even_iff_two_dvd,Nat.prime_dvd_prime_iff_eq u v,Nat.prime_dvd_prime_iff_eq v u]
  repeat' apply And.intro
  all_goals first | assumption | omega
