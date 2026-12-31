import Mathlib

theorem Conjectures.Goldbach.AngularSemiprimePowerParityCoprime : (∀ N p r q : ℕ,
  100 ≤ N → Even N → Nat.Prime p → Nat.Prime r → Nat.Prime q →
  r ≤ q → N = p + r * q → q ^ 47 ≤ r ^ 53 →
  p < N ∧ r * q < N ∧ r ^ 47 ≤ q ^ 47 ∧ (r * q) ^ 47 ≤ r ^ 100 ∧
  q ^ 100 ≤ (r * q) ^ 53 ∧
  ((r = 2 ∧ q = 2) ∨ (Odd r ∧ Odd q ∧ Odd p ∧ Odd (r * q))) ∧
  (r = q ∨ Nat.Coprime r q) ∧
  (p = r ∨ p = q ∨ Nat.Coprime p (r * q)) ∧ 2 ≤ r ∧ r ≤ q) := by
  intro N p r q hN hEven hp hr hq hrq hNeq hpow
  have hp2 : 2 ≤ p := hp.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hrqpos : 4 ≤ r * q := by
    calc 4 = 2 * 2 := by norm_num
    _ ≤ r * q := Nat.mul_le_mul hr2 hq2
  have hpN : p < N := by omega
  have hrqN : r * q < N := by omega
  have h47 : r ^ 47 ≤ q ^ 47 := Nat.pow_le_pow_left hrq 47
  have hbound1 : (r * q) ^ 47 ≤ r ^ 100 := by
    calc (r * q) ^ 47 = r ^ 47 * q ^ 47 := mul_pow r q 47
    _ ≤ r ^ 47 * r ^ 53 := Nat.mul_le_mul_left _ hpow
    _ = r ^ 100 := by rw [← pow_add]
  have hbound2 : q ^ 100 ≤ (r * q) ^ 53 := by
    calc q ^ 100 = q ^ 47 * q ^ 53 := by rw [← pow_add]
    _ ≤ r ^ 53 * q ^ 53 := Nat.mul_le_mul_right _ hpow
    _ = (r * q) ^ 53 := by rw [mul_pow]
  have hparity : (r = 2 ∧ q = 2) ∨ (Odd r ∧ Odd q ∧ Odd p ∧ Odd (r * q)) := by
    by_cases hr2eq : r = 2
    · left
      refine ⟨hr2eq, ?_⟩
      by_contra hqne
      have hq3 : 3 ≤ q := by omega
      have hle : 3 ^ 47 ≤ q ^ 47 := Nat.pow_le_pow_left hq3 47
      rw [hr2eq] at hpow
      norm_num at hle hpow
      omega
    · right
      have hrodd : Odd r := hr.odd_of_ne_two hr2eq
      have hqodd : Odd q := hq.odd_of_ne_two (by omega)
      have hrqodd : Odd (r * q) := hrodd.mul hqodd
      obtain ⟨a, ha⟩ := hEven
      obtain ⟨b, hb⟩ := hrqodd
      have hpod : Odd p := ⟨a - b - 1, by omega⟩
      exact ⟨hrodd, hqodd, hpod, hrodd.mul hqodd⟩
  have hcoprq : r = q ∨ Nat.Coprime r q := by
    by_cases h : r = q
    · exact Or.inl h
    · exact Or.inr ((Nat.coprime_primes hr hq).mpr h)
  have hcopp : p = r ∨ p = q ∨ Nat.Coprime p (r * q) := by
    by_cases h1 : p = r
    · exact Or.inl h1
    · by_cases h2 : p = q
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr
          (Nat.Coprime.mul_right ((Nat.coprime_primes hp hr).mpr h1)
            ((Nat.coprime_primes hp hq).mpr h2)))
  exact ⟨hpN, hrqN, h47, hbound1, hbound2, hparity, hcoprq, hcopp, hr2, hrq⟩
