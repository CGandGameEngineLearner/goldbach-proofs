import Mathlib

theorem Conjectures.Goldbach.SlidingReflectionWindowPrimePair : (∀ X H N t p q : ℕ,
  16 ≤ X → H ^ 3 ≤ X → X < (H + 1) ^ 3 →
  4 * X ≤ N → N ≤ 5 * X → Even N →
  X ≤ t → t < 2 * X →
  t ≤ p → p < t + H → Nat.Prime p → Nat.Prime (N - p) →
  t ≤ q → q < t + H → Nat.Prime q → Nat.Prime (N - q) → p < q →
  2 ≤ H ∧ H < X ∧ Odd p ∧ Odd q ∧ Odd (N - p) ∧ Odd (N - q) ∧
  X ≤ p ∧ p < q ∧ q < 2 * X + H ∧
  Even (q - p) ∧ 0 < q - p ∧ q - p < H ∧
  N - q < N - p ∧ (N - p) - (N - q) = q - p ∧
  p + (N - p) = N ∧ q + (N - q) = N ∧
  X < N - p ∧ X < N - q ∧ N - p ≤ 4 * X ∧ N - q ≤ 4 * X ∧
  Nat.Coprime p q ∧ Nat.Coprime (N - p) (N - q) ∧
  ¬ q ∣ p ∧ ¬ (N - p) ∣ (N - q) ∧ Even (p + q) ∧ Even ((N - p) + (N - q))) := by
  intro X H N t p q a b c d e f g h i j u v k l w z m
  have r : 2 ≤ H := by by_contra! r; interval_cases H <;> norm_num at c <;> omega
  have s : H < X := by have := Nat.pow_lt_pow_right (by omega : 1 < H) (by decide : 1 < 3); rw [pow_one] at this; omega
  rw [even_iff_two_dvd] at f
  have A := Nat.odd_iff.mp (u.odd_of_ne_two (by omega))
  have B := Nat.odd_iff.mp (w.odd_of_ne_two (by omega))
  have C := (Nat.coprime_primes u w).mpr (by omega)
  have D := (Nat.coprime_primes v z).mpr (by omega)
  simp only [Nat.odd_iff,even_iff_two_dvd,Nat.prime_dvd_prime_iff_eq w u,Nat.prime_dvd_prime_iff_eq v z]
  repeat' apply And.intro
  all_goals first | assumption | omega
