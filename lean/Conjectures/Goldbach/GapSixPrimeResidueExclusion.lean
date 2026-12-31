import Mathlib

theorem Conjectures.Goldbach.GapSixPrimeResidueExclusion : (∀ X p : ℕ,
  30 ≤ X → X < p → p ≤ 2 * X →
  Nat.Prime p → Nat.Prime (p + 6) →
  30 < p ∧ Odd p ∧ Odd (p + 6) ∧ ¬ 3 ∣ p ∧ ¬ 3 ∣ p + 6 ∧
  (p % 3 = 1 ∨ p % 3 = 2) ∧ (p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3) ∧
  (p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6) ∧
  Nat.Coprime p (p + 6) ∧ Even (p + 3) ∧ ¬ Nat.Prime (p + 3) ∧
  p < p + 3 ∧ p + 3 < p + 6 ∧ (p + 6) - p = 6 ∧
  p * (p + 6) + 9 = (p + 3) ^ 2 ∧ p + 6 ≤ 2 * X + 6) := by
  intro X p hX hpX hp2X hp hp6
  have hp30 : 30 < p := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp6_odd : Odd (p + 6) := hp6.odd_of_ne_two (by omega)
  have h3p : ¬ 3 ∣ p := by
    intro h
    have heq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
    omega
  have h3p6 : ¬ 3 ∣ p + 6 := by
    intro h
    have heq : 3 = p + 6 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp6).mp h
    omega
  have h5p : ¬ 5 ∣ p := by
    intro h
    have heq : 5 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
    omega
  have h5p6 : ¬ 5 ∣ p + 6 := by
    intro h
    have heq : 5 = p + 6 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp6).mp h
    omega
  have h7p : ¬ 7 ∣ p := by
    intro h
    have heq : 7 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
    omega
  have h7p6 : ¬ 7 ∣ p + 6 := by
    intro h
    have heq : 7 = p + 6 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp6).mp h
    omega
  have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
    have hne : p % 3 ≠ 0 := by
      intro h
      exact h3p (Nat.dvd_of_mod_eq_zero h)
    omega
  have hmod5 : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 := by
    have hlt : p % 5 < 5 := Nat.mod_lt p (by norm_num)
    have hne0 : p % 5 ≠ 0 := by
      intro h
      exact h5p (Nat.dvd_of_mod_eq_zero h)
    have hne4 : p % 5 ≠ 4 := by
      intro h
      apply h5p6
      apply Nat.dvd_of_mod_eq_zero
      omega
    omega
  have hmod7 : p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6 := by
    have hlt : p % 7 < 7 := Nat.mod_lt p (by norm_num)
    have hne0 : p % 7 ≠ 0 := by
      intro h
      exact h7p (Nat.dvd_of_mod_eq_zero h)
    have hne1 : p % 7 ≠ 1 := by
      intro h
      apply h7p6
      apply Nat.dvd_of_mod_eq_zero
      omega
    omega
  have hcop : Nat.Coprime p (p + 6) :=
    (Nat.coprime_primes hp hp6).mpr (by omega)
  have hp_odd_copy := hp_odd
  obtain ⟨k, hk⟩ := hp_odd_copy
  have heven : Even (p + 3) := ⟨k + 2, by omega⟩
  have hnotprime : ¬ Nat.Prime (p + 3) := by
    intro h
    have h2 : 2 ∣ p + 3 := even_iff_two_dvd.mp heven
    have heq : 2 = p + 3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp h2
    omega
  refine ⟨hp30, hp_odd, hp6_odd, h3p, h3p6, hmod3, hmod5, hmod7, hcop, heven,
    hnotprime, by omega, by omega, by omega, by ring, by omega⟩
