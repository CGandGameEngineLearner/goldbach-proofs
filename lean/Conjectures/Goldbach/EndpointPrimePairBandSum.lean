import Mathlib

theorem Conjectures.Goldbach.EndpointPrimePairBandSum : (∀ X p q : ℕ,
  16 ≤ X → Nat.Prime p → X < p → p ≤ 2 * X →
  Nat.Prime q → X < q → q ≤ 2 * X →
  5 * X ≤ 2 * (p + q) → 2 * (p + q) ≤ 7 * X →
  Odd p ∧ Odd q ∧ p ≠ 2 ∧ q ≠ 2 ∧ p < 2 * X ∧ q < 2 * X ∧
  Even (p + q) ∧ 2 ∣ p + q ∧ ¬ Nat.Prime (p + q) ∧
  2 * X < p + q ∧ p + q < 4 * X ∧ p < p + q ∧ q < p + q ∧
  (p + q) - p = q ∧ (p + q) - q = p ∧
  (p = q ∨ Nat.Coprime p q) ∧ X < (p + q) - X ∧
  2 * ((p + q) - X) ≤ 5 * X ∧ (p + q ≤ 3 * X ∨ 3 * X ≤ p + q)) := by
  intro X p q hX hp hXp hpX hq hXq hqX hband1 hband2
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hpodd
  obtain ⟨b, hb⟩ := hqodd
  have heven : Even (p + q) := ⟨a + b + 1, by omega⟩
  have h2dvd : 2 ∣ p + q := even_iff_two_dvd.mp heven
  have hnotprime : ¬ Nat.Prime (p + q) := by
    intro hprime
    have hodd : Odd (p + q) := hprime.odd_of_ne_two (by omega)
    obtain ⟨c, hc⟩ := hodd
    omega
  have hcop : p = q ∨ Nat.Coprime p q := by
    by_cases h : p = q
    · exact Or.inl h
    · exact Or.inr ((Nat.coprime_primes hp hq).mpr h)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, by omega, by omega, by omega, by omega,
    heven, h2dvd, hnotprime, by omega, by omega, by omega, by omega,
    by omega, by omega, hcop, by omega, by omega, by omega⟩
