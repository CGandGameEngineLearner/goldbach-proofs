import Mathlib

theorem Conjectures.Goldbach.BalancedSemiprimeBoxProductParity : (∀ N q r : ℕ,
  100 ≤ N → Even N → Nat.Prime q → Nat.Prime r → q ≠ r →
  N ≤ 9 * q ^ 2 → 4 * q ^ 2 ≤ N →
  N ≤ 9 * r ^ 2 → 4 * r ^ 2 ≤ N →
  Nat.Prime (N - q * r) →
  5 ≤ q ∧ 5 ≤ r ∧ Odd q ∧ Odd r ∧ Odd (q * r) ∧ Odd (N - q * r) ∧
  Nat.Coprime q r ∧ 2 * q ≤ 3 * r ∧ 2 * r ≤ 3 * q ∧
  N ≤ 9 * (q * r) ∧ 4 * (q * r) ≤ N ∧ q * r < N ∧
  q * r + (N - q * r) = N ∧
  3 * N ≤ 4 * (N - q * r) ∧ 9 * (N - q * r) ≤ 8 * N ∧
  ¬ q ∣ N - q * r ∧ ¬ r ∣ N - q * r ∧
  Nat.Coprime q (N - q * r) ∧ Nat.Coprime r (N - q * r) ∧
  Nat.Coprime (q * r) (N - q * r)) := by
  intro N q r hN hEven hq hr hne hNq1 hNq2 hNr1 hNr2 hp
  have hq2 : 2 ≤ q := hq.two_le
  have hr2 : 2 ≤ r := hr.two_le
  have hq5 : 5 ≤ q := by
    by_contra h
    push_neg at h
    interval_cases q
    · norm_num at hNq1
      omega
    · norm_num at hNq1
      omega
    · norm_num at hq
  have hr5 : 5 ≤ r := by
    by_contra h
    push_neg at h
    interval_cases r
    · norm_num at hNr1
      omega
    · norm_num at hNr1
      omega
    · norm_num at hr
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  have hqrodd : Odd (q * r) := hqodd.mul hrodd
  have hcop : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hne
  have hratio1 : 2 * q ≤ 3 * r := by
    by_contra h
    push_neg at h
    have h1 : 3 * r * (3 * r) < 2 * q * (2 * q) :=
      mul_lt_mul'' h h (by positivity) (by positivity)
    nlinarith
  have hratio2 : 2 * r ≤ 3 * q := by
    by_contra h
    push_neg at h
    have h1 : 3 * q * (3 * q) < 2 * r * (2 * r) :=
      mul_lt_mul'' h h (by positivity) (by positivity)
    nlinarith
  have hupper : N ≤ 9 * (q * r) := by
    by_contra h
    push_neg at h
    have h1 : N * N ≤ 9 * q ^ 2 * (9 * r ^ 2) :=
      mul_le_mul hNq1 hNr1 (by positivity) (by positivity)
    have h2 : 9 * (q * r) * (9 * (q * r)) < N * N :=
      mul_lt_mul'' h h (by positivity) (by positivity)
    nlinarith
  have hlower : 4 * (q * r) ≤ N := by
    by_contra h
    push_neg at h
    have h1 : 4 * q ^ 2 * (4 * r ^ 2) ≤ N * N :=
      mul_le_mul hNq2 hNr2 (by positivity) (by positivity)
    have h2 : N * N < 4 * (q * r) * (4 * (q * r)) :=
      mul_lt_mul'' h h (by positivity) (by positivity)
    nlinarith
  have hqrlt : q * r < N := by omega
  have hcompodd : Odd (N - q * r) := by
    obtain ⟨a, ha⟩ := hEven
    obtain ⟨b, hb⟩ := hqrodd
    refine ⟨a - b - 1, ?_⟩
    omega
  have hsum : q * r + (N - q * r) = N := by omega
  have hcomp1 : 3 * N ≤ 4 * (N - q * r) := by omega
  have hcomp2 : 9 * (N - q * r) ≤ 8 * N := by omega
  have hqcompgt : q < N - q * r := by
    have h1 : 5 * q ≤ q ^ 2 := by
      calc 5 * q ≤ q * q := by
            apply Nat.mul_le_mul_right
            omega
        _ = q ^ 2 := by ring
    omega
  have hrcompgt : r < N - q * r := by
    have h1 : 5 * r ≤ r ^ 2 := by
      calc 5 * r ≤ r * r := by
            apply Nat.mul_le_mul_right
            omega
        _ = r ^ 2 := by ring
    omega
  have hqndvd : ¬ q ∣ N - q * r := by
    intro hd
    have heq : q = N - q * r := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    omega
  have hrndvd : ¬ r ∣ N - q * r := by
    intro hd
    have heq : r = N - q * r := (Nat.prime_dvd_prime_iff_eq hr hp).mp hd
    omega
  have hqcop : Nat.Coprime q (N - q * r) :=
    (Nat.coprime_primes hq hp).mpr (by omega)
  have hrcop : Nat.Coprime r (N - q * r) :=
    (Nat.coprime_primes hr hp).mpr (by omega)
  have hqrcop : Nat.Coprime (q * r) (N - q * r) :=
    Nat.coprime_mul_iff_left.mpr ⟨hqcop, hrcop⟩
  exact ⟨hq5, hr5, hqodd, hrodd, hqrodd, hcompodd, hcop, hratio1, hratio2,
    hupper, hlower, hqrlt, hsum, hcomp1, hcomp2, hqndvd, hrndvd, hqcop,
    hrcop, hqrcop⟩
