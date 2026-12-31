import Mathlib

theorem Conjectures.Goldbach.PrimeBankMissPairComplements : (∀ X n p q : ℕ,
  16 ≤ X → 2 * X < n → n ≤ 3 * X → Even n →
  3 ≤ p → p ≤ X → Nat.Prime p →
  3 ≤ q → q ≤ X → Nat.Prime q → p < q →
  ¬ Nat.Prime (n - p) → ¬ Nat.Prime (n - q) →
  Odd p ∧ Odd q ∧ Odd (n - p) ∧ Odd (n - q) ∧
  X < n - p ∧ X < n - q ∧ n - q < n - p ∧ n - p < 3 * X ∧
  (n - p) - (n - q) = q - p ∧ Even (q - p) ∧ 0 < q - p ∧
  Nat.Coprime p q ∧ p + (n - p) = n ∧ q + (n - q) = n ∧
  (n - p) + (n - q) = 2 * n - (p + q) ∧ n - p ≠ n - q ∧
  3 ≤ (n - p).minFac ∧ (n - p).minFac ∣ n - p ∧ (n - p).minFac < n - p ∧
  3 ≤ (n - q).minFac ∧ (n - q).minFac ∣ n - q ∧ (n - q).minFac < n - q) := by
  intro X n p q hX hn1 hn2 hn hp3 hpX hp hq3 hqX hq hpq hnp hnq
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨r, hr⟩ := hn
  obtain ⟨s, hs⟩ := hpodd
  obtain ⟨t, ht⟩ := hqodd
  have hpodd : Odd p := ⟨s, hs⟩
  have hqodd : Odd q := ⟨t, ht⟩
  have hnpodd : Odd (n - p) := ⟨r - s - 1, by omega⟩
  have hnqodd : Odd (n - q) := ⟨r - t - 1, by omega⟩
  have hqpeven : Even (q - p) := ⟨t - s, by omega⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
  have key : ∀ a : ℕ, Odd a → 16 < a → ¬ Nat.Prime a →
      3 ≤ a.minFac ∧ a.minFac ∣ a ∧ a.minFac < a := by
    intro a haodd ha hanp
    have hprime : Nat.Prime a.minFac := Nat.minFac_prime (by omega)
    have hdvd : a.minFac ∣ a := Nat.minFac_dvd a
    have hne2 : a.minFac ≠ 2 := by
      intro h2
      obtain ⟨u, hu⟩ := haodd
      obtain ⟨v, hv⟩ := hdvd
      rw [h2] at hv
      omega
    have hge : 3 ≤ a.minFac := by
      have := hprime.two_le
      omega
    have hle : a.minFac ≤ a := Nat.le_of_dvd (by omega) hdvd
    have hne : a.minFac ≠ a := by
      intro h
      rw [h] at hprime
      exact hanp hprime
    exact ⟨hge, hdvd, by omega⟩
  have hkp := key (n - p) hnpodd (by omega) hnp
  have hkq := key (n - q) hnqodd (by omega) hnq
  refine ⟨hpodd, hqodd, hnpodd, hnqodd, by omega, by omega, by omega, by omega,
    by omega, hqpeven, by omega, hcop, by omega, by omega, by omega, by omega,
    hkp.1, hkp.2.1, hkp.2.2, hkq.1, hkq.2.1, hkq.2.2⟩
