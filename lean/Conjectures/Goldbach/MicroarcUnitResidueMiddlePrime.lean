import Mathlib

theorem Conjectures.Goldbach.MicroarcUnitResidueMiddlePrime : (∀ N q a p : ℕ,
  100 ≤ N → Even N → Nat.Prime q → N < q ^ 2 → q ^ 2 ≤ 4 * N →
  1 ≤ a → a < q → Nat.Prime p → N < 3 * p → 3 * p < 2 * N →
  Odd q ∧ 10 < q ∧ q < N ∧ a < N ∧ Nat.Coprime a q ∧ Nat.gcd a q = 1 ∧
  a % q = a ∧ Nat.totient q = q - 1 ∧ Odd p ∧ p < N ∧
  N < 3 * (N - p) ∧ 3 * (N - p) < 2 * N ∧ Odd (N - p) ∧ 1 < N - p ∧
  (N = 2 * p ∨ Nat.Coprime p (N - p)) ∧ (p = q ∨ Nat.Coprime p q)) := by
  intro N q a p hN hEven hq hNq hqN ha1 haq hp hNp hpN
  have hq10 : 10 < q := by
    by_contra h
    push_neg at h
    have h2 : q ^ 2 ≤ 10 ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have hqN' : q < N := by
    by_contra h
    push_neg at h
    have h2 : N ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h 2
    have h3 : 100 * N ≤ N * N := Nat.mul_le_mul_right N hN
    have h4 : N ^ 2 = N * N := by ring
    omega
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hnotdvd : ¬ q ∣ a := by
    intro hd
    have hle : q ≤ a := Nat.le_of_dvd (by omega) hd
    omega
  have hcop : Nat.Coprime a q :=
    ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnotdvd).symm
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hoddcomp : Odd (N - p) := by
    obtain ⟨k, hk⟩ := hEven
    obtain ⟨j, hj⟩ := hpodd
    exact ⟨k - j - 1, by omega⟩
  have hlast1 : N = 2 * p ∨ Nat.Coprime p (N - p) := by
    by_cases h : N = 2 * p
    · exact Or.inl h
    · refine Or.inr ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_)
      intro hd
      obtain ⟨t, ht⟩ := hd
      have ht1 : 1 ≤ t := by
        by_contra hc
        push_neg at hc
        interval_cases t
        simp at ht
        omega
      have ht2 : t < 2 := by
        by_contra hc
        push_neg at hc
        have hle : p * 2 ≤ p * t := Nat.mul_le_mul_left p hc
        omega
      interval_cases t
      omega
  have hlast2 : p = q ∨ Nat.Coprime p q := by
    by_cases h : p = q
    · exact Or.inl h
    · exact Or.inr ((Nat.coprime_primes hp hq).mpr h)
  exact ⟨hqodd, hq10, hqN', by omega, hcop, hcop, Nat.mod_eq_of_lt haq,
    Nat.totient_prime hq, hpodd, by omega, by omega, by omega, hoddcomp,
    by omega, hlast1, hlast2⟩
