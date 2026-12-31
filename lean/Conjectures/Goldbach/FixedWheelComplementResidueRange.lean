import Mathlib

theorem Conjectures.Goldbach.FixedWheelComplementResidueRange : (∀ N p : ℕ,
  60 ≤ N → Even N → Nat.Prime p → p < N → N ≤ 3 * p → 3 * p ≤ 2 * N →
  Nat.Coprime (N - p) 30 →
  5 ≤ p ∧ Odd p ∧ ¬ 3 ∣ p ∧ ¬ 5 ∣ p ∧ Odd (N - p) ∧
  ¬ 2 ∣ N - p ∧ ¬ 3 ∣ N - p ∧ ¬ 5 ∣ N - p ∧
  ((N - p) % 30 = 1 ∨ (N - p) % 30 = 7 ∨ (N - p) % 30 = 11 ∨
   (N - p) % 30 = 13 ∨ (N - p) % 30 = 17 ∨ (N - p) % 30 = 19 ∨
   (N - p) % 30 = 23 ∨ (N - p) % 30 = 29) ∧
  20 ≤ N - p ∧ N ≤ 3 * (N - p) ∧ 3 * (N - p) ≤ 2 * N ∧
  p + (N - p) = N ∧ (N = 2 * p ∨ Nat.Coprime p (N - p))) := by
  intro N p hN hEven hp hpN h1 h2 hcop
  have hp20 : 20 ≤ p := by omega
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have h3p : ¬ 3 ∣ p := by
    intro h
    have heq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
    omega
  have h5p : ¬ 5 ∣ p := by
    intro h
    have heq : 5 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h
    omega
  have h2c : ¬ 2 ∣ N - p := by
    intro h
    have hg := Nat.dvd_gcd h (by norm_num : 2 ∣ 30)
    rw [hcop] at hg
    norm_num at hg
  have h3c : ¬ 3 ∣ N - p := by
    intro h
    have hg := Nat.dvd_gcd h (by norm_num : 3 ∣ 30)
    rw [hcop] at hg
    norm_num at hg
  have h5c : ¬ 5 ∣ N - p := by
    intro h
    have hg := Nat.dvd_gcd h (by norm_num : 5 ∣ 30)
    rw [hcop] at hg
    norm_num at hg
  have hcOdd : Odd (N - p) := by
    have hmod2 : (N - p) % 2 = 1 := by omega
    exact Nat.odd_iff.mpr hmod2
  have hres : (N - p) % 30 = 1 ∨ (N - p) % 30 = 7 ∨ (N - p) % 30 = 11 ∨
      (N - p) % 30 = 13 ∨ (N - p) % 30 = 17 ∨ (N - p) % 30 = 19 ∨
      (N - p) % 30 = 23 ∨ (N - p) % 30 = 29 := by
    have hlt : (N - p) % 30 < 30 := Nat.mod_lt _ (by norm_num)
    have hq : N - p = 30 * ((N - p) / 30) + (N - p) % 30 := by omega
    set r := (N - p) % 30 with hr
    interval_cases r <;> omega
  have hdich : N = 2 * p ∨ Nat.Coprime p (N - p) := by
    by_cases hpc : p ∣ N - p
    · left
      obtain ⟨k, hk⟩ := hpc
      have hk_le : k ≤ 2 := by
        by_contra hgt
        have hgt3 : 3 ≤ k := by omega
        have hmul : p * 3 ≤ p * k := Nat.mul_le_mul_left p hgt3
        omega
      have hk_ne0 : k ≠ 0 := by
        intro hk0
        rw [hk0, mul_zero] at hk
        omega
      have hk_ne2 : k ≠ 2 := by
        intro hk2
        rw [hk2] at hk
        apply h2c
        rw [hk]
        exact ⟨p, by ring⟩
      have hk1 : k = 1 := by omega
      rw [hk1, mul_one] at hk
      omega
    · right
      exact (hp.coprime_iff_not_dvd).mpr hpc
  exact ⟨by omega, hpOdd, h3p, h5p, hcOdd, h2c, h3c, h5c, hres,
    by omega, by omega, by omega, by omega, hdich⟩
