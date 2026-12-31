import Mathlib

theorem Conjectures.Goldbach.TernaryMidpointPrimePairParity : (∀ N p h : ℕ,
  100 ≤ N → Even N → 18 * N ≤ 40 * p → 40 * p ≤ 19 * N →
  5 * N ≤ 40 * h → 40 * h ≤ 6 * N →
  Nat.Prime p → Nat.Prime (N - p - h) → Nat.Prime (N - p + h) →
  Odd p ∧ Odd (N - p - h) ∧ Odd (N - p + h) ∧ Even h ∧
  Odd (N - p) ∧ 2 < N - p ∧
  0 < h ∧ p + h < N ∧ N - p - h < N - p ∧ N - p < N - p + h ∧
  (N - p - h) + (N - p + h) = 2 * (N - p) ∧
  15 * N ≤ 40 * (N - p - h) ∧ 40 * (N - p - h) ≤ 17 * N ∧
  26 * N ≤ 40 * (N - p + h) ∧ 40 * (N - p + h) ≤ 28 * N ∧
  21 * N ≤ 40 * (N - p) ∧ 40 * (N - p) ≤ 22 * N ∧
  Nat.Coprime (N - p - h) (N - p + h) ∧
  Nat.Coprime p (N - p - h) ∧ Nat.Coprime p (N - p + h)) := by
  intro N p h hN hEven hp_lo hp_hi hh_lo hh_hi hp hlow hup
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hlow_odd : Odd (N - p - h) := hlow.odd_of_ne_two (by omega)
  have hup_odd : Odd (N - p + h) := hup.odd_of_ne_two (by omega)
  have hEven_copy := hEven
  obtain ⟨r, hr⟩ := hEven_copy
  have hp_odd_copy := hp_odd
  obtain ⟨s, hs⟩ := hp_odd_copy
  have hmid_odd : Odd (N - p) := ⟨r - s - 1, by omega⟩
  have hmid_odd_copy := hmid_odd
  obtain ⟨u, hu⟩ := hmid_odd_copy
  have hlow_odd_copy := hlow_odd
  obtain ⟨t, ht⟩ := hlow_odd_copy
  have hh_even : Even h := ⟨u - t, by omega⟩
  have hcop1 : Nat.Coprime (N - p - h) (N - p + h) :=
    (Nat.coprime_primes hlow hup).mpr (by omega)
  have hcop2 : Nat.Coprime p (N - p - h) :=
    (Nat.coprime_primes hp hlow).mpr (by omega)
  have hcop3 : Nat.Coprime p (N - p + h) :=
    (Nat.coprime_primes hp hup).mpr (by omega)
  exact ⟨hp_odd, hlow_odd, hup_odd, hh_even, hmid_odd, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, hcop1, hcop2, hcop3⟩
