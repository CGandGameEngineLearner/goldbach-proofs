import Mathlib

theorem Conjectures.Goldbach.DoubleChenModThreeForcedFactor : (∀ N p : ℕ,
  12 ≤ N → (N % 6 = 0 ∨ N % 6 = 4) → N / 3 ≤ p → p ≤ 2 * N / 3 →
  Nat.Prime p →
  (Nat.Prime (p + 2) ∨ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q < r ∧
    N < q ^ 12 ∧ p + 2 = q * r) →
  (Nat.Prime (N - p) ∨ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q < r ∧
    N < q ^ 12 ∧ N - p = q * r) →
  5 ≤ p ∧ Odd p ∧ Odd (p + 2) ∧ Odd (N - p) ∧
  p + (N - p) = N ∧ (p + 2) + (N - p) = N + 2 ∧ ¬ 3 ∣ p ∧
  (p % 3 = 1 → 3 ∣ p + 2 ∧ ¬ Nat.Prime (p + 2) ∧
    ∃ r : ℕ, Nat.Prime r ∧ 3 < r ∧ p + 2 = 3 * r ∧ N < 531441) ∧
  (N % 6 = 4 → p % 3 = 1 → 3 ∣ N - p ∧ ¬ Nat.Prime (N - p) ∧
    ∃ r : ℕ, Nat.Prime r ∧ 3 < r ∧ N - p = 3 * r ∧ N < 531441) ∧
  (531441 ≤ N → p % 3 = 2) ∧
  (N % 6 = 0 → (N - p) % 3 ≠ 0) ∧ (p % 3 = 2 → ¬ 3 ∣ p + 2)) := by
  intro N p hN hN6 hlo hhi hp hrough1 hrough2
  have hpN : p ≤ N := by omega
  have hp4 : 4 ≤ p := by omega
  have hp5 : 5 ≤ p := by
    rcases Nat.lt_or_ge p 5 with h | h
    · interval_cases p
      norm_num at hp
    · exact h
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hodd2 : Odd (p + 2) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  have hNeven : N % 2 = 0 := by omega
  have hpmod2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hoddNp : Odd (N - p) := Nat.odd_iff.mpr (by omega)
  have h3p : ¬ 3 ∣ p := by
    intro h
    have h3 : Nat.Prime 3 := by norm_num
    have heq : 3 = p := (Nat.prime_dvd_prime_iff_eq h3 hp).mp h
    omega
  have hpmod3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have key : ∀ m : ℕ,
      (Nat.Prime m ∨ ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ q < r ∧
        N < q ^ 12 ∧ m = q * r) →
      3 ∣ m → Odd m → 3 < m →
      ¬ Nat.Prime m ∧ ∃ r : ℕ, Nat.Prime r ∧ 3 < r ∧ m = 3 * r ∧ N < 531441 := by
    intro m hrough h3m hoddm hm3
    have hnotprime : ¬ Nat.Prime m := by
      intro hpm
      have h3 : Nat.Prime 3 := by norm_num
      have heq : 3 = m := (Nat.prime_dvd_prime_iff_eq h3 hpm).mp h3m
      omega
    refine ⟨hnotprime, ?_⟩
    rcases hrough with hpm | ⟨q, r, hq, hr, hqr, hNq, hmqr⟩
    · exact absurd hpm hnotprime
    · have h3 : Nat.Prime 3 := by norm_num
      have h3qr : 3 ∣ q * r := by rw [← hmqr]; exact h3m
      rcases (h3.dvd_mul.mp h3qr) with h3q | h3r
      · have heq : 3 = q := (Nat.prime_dvd_prime_iff_eq h3 hq).mp h3q
        refine ⟨r, hr, by omega, by rw [hmqr, ← heq], ?_⟩
        have hpow : q ^ 12 = 531441 := by rw [← heq]; norm_num
        omega
      · have heq : 3 = r := (Nat.prime_dvd_prime_iff_eq h3 hr).mp h3r
        have hq2 : q = 2 := by
          have h := hq.two_le
          omega
        have : m = 6 := by rw [hmqr, hq2, ← heq]
        obtain ⟨k, hk⟩ := hoddm
        omega
  have himp1 : p % 3 = 1 → 3 ∣ p + 2 ∧ ¬ Nat.Prime (p + 2) ∧
      ∃ r : ℕ, Nat.Prime r ∧ 3 < r ∧ p + 2 = 3 * r ∧ N < 531441 := by
    intro h1
    have hdvd : 3 ∣ p + 2 := by omega
    obtain ⟨hnot, hex⟩ := key (p + 2) hrough1 hdvd hodd2 (by omega)
    exact ⟨hdvd, hnot, hex⟩
  have himp2 : N % 6 = 4 → p % 3 = 1 → 3 ∣ N - p ∧ ¬ Nat.Prime (N - p) ∧
      ∃ r : ℕ, Nat.Prime r ∧ 3 < r ∧ N - p = 3 * r ∧ N < 531441 := by
    intro hN4 h1
    have hdvd : 3 ∣ N - p := by omega
    have hgt : 3 < N - p := by omega
    obtain ⟨hnot, hex⟩ := key (N - p) hrough2 hdvd hoddNp hgt
    exact ⟨hdvd, hnot, hex⟩
  refine ⟨hp5, hodd, hodd2, hoddNp, by omega, by omega, h3p, himp1, himp2, ?_, ?_, ?_⟩
  · intro hbig
    rcases hpmod3 with h1 | h2
    · obtain ⟨-, -, r, -, -, -, hlt⟩ := himp1 h1
      omega
    · exact h2
  · intro hN0
    rcases hpmod3 with h1 | h2 <;> omega
  · intro h2
    omega
