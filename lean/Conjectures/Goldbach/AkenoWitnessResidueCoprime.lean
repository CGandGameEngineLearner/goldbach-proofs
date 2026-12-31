import Mathlib

theorem Conjectures.Goldbach.AkenoWitnessResidueCoprime : (∀ N p q : ℕ,
  6 ∣ N → 6 < N → Nat.Prime p → Nat.Prime q → p + q = N →
  Nat.Prime (2 * p * q + 1) →
  Odd p ∧ Odd q ∧ p ≠ q ∧ ¬ 3 ∣ p ∧ ¬ 3 ∣ q ∧
  ((p % 3 = 1 ∧ q % 3 = 2) ∨ (p % 3 = 2 ∧ q % 3 = 1)) ∧
  (2 * p * q + 1) % 3 = 2 ∧ (2 * p * q + 1) % 4 = 3 ∧
  Odd (2 * p * q + 1) ∧ ¬ 3 ∣ 2 * p * q + 1 ∧
  N < 2 * p * q + 1 ∧
  Nat.Coprime p (2 * p * q + 1) ∧ Nat.Coprime q (2 * p * q + 1) ∧
  Nat.Coprime N (2 * p * q + 1)) := by
  intro N p q h6 hN hp hq hpq hr
  obtain ⟨k, hk⟩ := h6
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp_ne_two : p ≠ 2 := by
    intro h
    have h2q : 2 ∣ q := by omega
    have hq_eq : q = 2 := by
      have heq : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q
      omega
    omega
  have hq_ne_two : q ≠ 2 := by
    intro h
    have h2p : 2 ∣ p := by omega
    have hp_eq : p = 2 := by
      have heq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
      omega
    omega
  have hp_ne_three : p ≠ 3 := by
    intro h
    have h3q : 3 ∣ q := by omega
    have hq_eq : q = 3 := by
      have heq : 3 = q := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h3q
      omega
    omega
  have hq_ne_three : q ≠ 3 := by
    intro h
    have h3p : 3 ∣ p := by omega
    have hp_eq : p = 3 := by
      have heq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3p
      omega
    omega
  have hp_odd : Odd p := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp_ne_two
    · exact ⟨p / 2, by omega⟩
  have hq_odd : Odd q := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq_ne_two
    · exact ⟨q / 2, by omega⟩
  have hp_not_three : ¬ 3 ∣ p := by
    intro h
    have heq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
    exact hp_ne_three heq.symm
  have hq_not_three : ¬ 3 ∣ q := by
    intro h
    have heq : 3 = q := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp h
    exact hq_ne_three heq.symm
  have hpq_ne : p ≠ q := by
    intro h
    have h3p : 3 ∣ p := by omega
    exact hp_not_three h3p
  have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hq_mod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have hres : (p % 3 = 1 ∧ q % 3 = 2) ∨ (p % 3 = 2 ∧ q % 3 = 1) := by omega
  have hpq_mod3 : (p * q) % 3 = 2 := by
    rw [Nat.mul_mod]
    rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  have hmod3 : (2 * p * q + 1) % 3 = 2 := by
    have h : (2 * (p * q) + 1) % 3 = 2 := by omega
    have heq : 2 * p * q = 2 * (p * q) := by ring
    omega
  have hp_odd_keep := hp_odd
  have hq_odd_keep := hq_odd
  obtain ⟨a, ha⟩ := hp_odd
  obtain ⟨b, hb⟩ := hq_odd
  have hmod4 : (2 * p * q + 1) % 4 = 3 := by
    have heq : 2 * p * q + 1 = 4 * (2 * a * b + a + b) + 3 := by
      rw [ha, hb]; ring
    omega
  have hodd : Odd (2 * p * q + 1) := ⟨p * q, by ring⟩
  have hnot3 : ¬ 3 ∣ 2 * p * q + 1 := by omega
  have hp5 : 5 ≤ p := by omega
  have hq5 : 5 ≤ q := by omega
  have hlt : N < 2 * p * q + 1 := by
    nlinarith [hp5, hq5, hpq]
  have hcop_p : Nat.Coprime p (2 * p * q + 1) :=
    (Nat.coprime_primes hp hr).mpr (by omega)
  have hcop_q : Nat.Coprime q (2 * p * q + 1) :=
    (Nat.coprime_primes hq hr).mpr (by omega)
  have hcop_N : Nat.Coprime N (2 * p * q + 1) := by
    have hnot : ¬ (2 * p * q + 1) ∣ N := by
      intro hdvd
      have hle : 2 * p * q + 1 ≤ N := Nat.le_of_dvd (by omega) hdvd
      omega
    exact ((Nat.Prime.coprime_iff_not_dvd hr).mpr hnot).symm
  exact ⟨hp_odd_keep, hq_odd_keep, hpq_ne, hp_not_three, hq_not_three, hres, hmod3,
    hmod4, hodd, hnot3, hlt, hcop_p, hcop_q, hcop_N⟩
