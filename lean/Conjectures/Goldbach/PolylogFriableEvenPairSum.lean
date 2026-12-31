import Mathlib

theorem Conjectures.Goldbach.PolylogFriableEvenPairSum : (∀ X a b : ℕ,
  16 ≤ X → X / 2 < a → a ≤ X → Even a →
  (∀ q ∈ a.primeFactors, (q : ℝ) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3) →
  X / 2 < b → b ≤ X → Even b →
  (∀ q ∈ b.primeFactors, (q : ℝ) ^ 2 ≤ (Real.log (X : ℝ)) ^ 3) →
  8 < a ∧ 8 < b ∧ ¬ Nat.Prime a ∧ ¬ Nat.Prime b ∧
  a.minFac = 2 ∧ b.minFac = 2 ∧ 2 ∈ a.primeFactors ∧ 2 ∈ b.primeFactors ∧
  a = 2 * (a / 2) ∧ b = 2 * (b / 2) ∧ a / 2 ≤ X / 2 ∧ b / 2 ≤ X / 2 ∧
  Even (a + b) ∧ X < a + b ∧ a + b ≤ 2 * X ∧ 2 ∣ Nat.gcd a b ∧
  2 ≤ Nat.gcd a b ∧ Nat.gcd a (a + b) = Nat.gcd a b ∧
  (∀ q ∈ a.primeFactors, Nat.Prime q ∧ q < X) ∧
  (∀ q ∈ b.primeFactors, Nat.Prime q ∧ q < X)) := by
  intro X a b hX ha1 ha2 haEven _haf hb1 hb2 hbEven _hbf
  have ha8 : 8 < a := by omega
  have hb8 : 8 < b := by omega
  have key : ∀ n : ℕ, 8 < n → n ≤ X → Even n →
      ¬ Nat.Prime n ∧ n.minFac = 2 ∧ 2 ∈ n.primeFactors ∧
      n = 2 * (n / 2) ∧ n / 2 ≤ X / 2 ∧
      (∀ q ∈ n.primeFactors, Nat.Prime q ∧ q < X) := by
    intro n hn8 hnX hnEven
    have hn0 : n ≠ 0 := by omega
    have h2dvd : 2 ∣ n := even_iff_two_dvd.mp hnEven
    have hnotprime : ¬ Nat.Prime n := by
      intro hp
      rcases hp.eq_two_or_odd' with h | h
      · omega
      · obtain ⟨k, hk⟩ := hnEven
        obtain ⟨m, hm⟩ := h
        omega
    have hminfac : n.minFac = 2 := by
      apply le_antisymm
      · exact Nat.minFac_le_of_dvd (le_refl 2) h2dvd
      · exact (Nat.minFac_prime (by omega)).two_le
    have hmem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
    have hhalf : n = 2 * (n / 2) := by
      obtain ⟨k, hk⟩ := hnEven
      omega
    have hdivle : n / 2 ≤ X / 2 := Nat.div_le_div_right hnX
    have hq : ∀ q ∈ n.primeFactors, Nat.Prime q ∧ q < X := by
      intro q hqmem
      have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hqmem
      have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
      have hqle : q ≤ n := Nat.le_of_dvd (by omega) hqdvd
      refine ⟨hqprime, ?_⟩
      by_contra h
      push_neg at h
      have hqX : q = X := by omega
      obtain ⟨k, hk⟩ := hqdvd
      have hk1 : k = 1 := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · rw [hk0, mul_zero] at hk
          omega
        · by_contra hkne
          have hk2 : 2 ≤ k := by omega
          rw [hqX] at hk
          nlinarith [hk, hk2, hnX, hX]
      have hnq : n = q := by rw [hk, hk1, mul_one]
      exact hnotprime (hnq ▸ hqprime)
    exact ⟨hnotprime, hminfac, hmem, hhalf, hdivle, hq⟩
  obtain ⟨haNP, haMF, haMem, haHalf, haDiv, haQ⟩ := key a ha8 ha2 haEven
  obtain ⟨hbNP, hbMF, hbMem, hbHalf, hbDiv, hbQ⟩ := key b hb8 hb2 hbEven
  have h2gcd : 2 ∣ Nat.gcd a b :=
    Nat.dvd_gcd (even_iff_two_dvd.mp haEven) (even_iff_two_dvd.mp hbEven)
  have hgcdge : 2 ≤ Nat.gcd a b :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b (by omega)) h2gcd
  have hgcdadd : Nat.gcd a (a + b) = Nat.gcd a b := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left a (a + b))
      have h1 := Nat.gcd_dvd_right a (a + b)
      have h2 := Nat.gcd_dvd_left a (a + b)
      simpa using Nat.dvd_sub h1 h2
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left a b)
      exact dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  exact ⟨ha8, hb8, haNP, hbNP, haMF, hbMF, haMem, hbMem, haHalf, hbHalf,
    haDiv, hbDiv, haEven.add hbEven, by omega, by omega, h2gcd, hgcdge,
    hgcdadd, haQ, hbQ⟩
