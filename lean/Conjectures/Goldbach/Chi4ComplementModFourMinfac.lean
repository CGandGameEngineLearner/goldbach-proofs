import Mathlib

theorem Conjectures.Goldbach.Chi4ComplementModFourMinfac : (∀ N p k : ℕ,
  60 ≤ N → Even N → Nat.Prime p → N ≤ 3 * p → 3 * p ≤ 2 * N →
  (N - p) % 4 = 3 → 1 ≤ k →
  (∀ q ∈ (N - p).primeFactors,
    (q % 4 = 3 → N < q ^ 3) ∧ (q % 4 = 1 → N ^ (20 * k - 1) < q ^ (30 * k))) →
  20 ≤ p ∧ Odd p ∧ p < N ∧ Odd (N - p) ∧ ¬ 2 ∣ N - p ∧
  20 ≤ N - p ∧ N ≤ 3 * (N - p) ∧ 3 * (N - p) ≤ 2 * N ∧
  p + (N - p) = N ∧ (N = 2 * p ∨ Nat.Coprime p (N - p)) ∧
  Nat.Prime (N - p).minFac ∧ (N - p).minFac ∣ N - p ∧
  Odd (N - p).minFac ∧
  ((N - p).minFac % 4 = 1 ∨ (N - p).minFac % 4 = 3) ∧
  ((N - p).minFac % 4 = 3 → N < (N - p).minFac ^ 3) ∧
  ((N - p).minFac % 4 = 1 → N ^ (20 * k - 1) < (N - p).minFac ^ (30 * k)) ∧
  ((N % 4 = 0 ∧ p % 4 = 1) ∨ (N % 4 = 2 ∧ p % 4 = 3))) := by
  intro N p k hN hEven hp h1 h2 hc4 hk hfac
  have hp20 : 20 ≤ p := by omega
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpN : p < N := by omega
  have hcod : Odd (N - p) := ⟨(N - p) / 2, by omega⟩
  have hnot2 : ¬ 2 ∣ N - p := by omega
  have hc20 : 20 ≤ N - p := by omega
  have hcop : N = 2 * p ∨ Nat.Coprime p (N - p) := by
    by_cases hpc : p ∣ N - p
    · left
      obtain ⟨t, ht⟩ := hpc
      obtain ⟨a, ha⟩ := hpodd
      obtain ⟨b, hb⟩ := hcod
      have ht1 : 1 ≤ t := by
        by_contra hcon
        push_neg at hcon
        have ht0 : t = 0 := by omega
        subst ht0
        simp at ht
        omega
      have ht2 : t ≤ 2 := by
        by_contra hcon
        push_neg at hcon
        have hmul : p * 3 ≤ p * t := Nat.mul_le_mul_left p hcon
        omega
      have htne : t ≠ 2 := by
        rintro rfl
        omega
      have hteq : t = 1 := by omega
      rw [hteq] at ht
      omega
    · right
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hpc
  have hminp : Nat.Prime (N - p).minFac := Nat.minFac_prime (by omega)
  have hmind : (N - p).minFac ∣ N - p := Nat.minFac_dvd (N - p)
  have hminodd : Odd (N - p).minFac := by
    rcases Nat.even_or_odd (N - p).minFac with he | ho
    · exfalso
      obtain ⟨t, ht⟩ := he
      apply hnot2
      obtain ⟨s, hs⟩ := hmind
      exact ⟨t * s, by rw [hs, ht]; ring⟩
    · exact ho
  have hminmod : (N - p).minFac % 4 = 1 ∨ (N - p).minFac % 4 = 3 := by
    obtain ⟨t, ht⟩ := hminodd
    omega
  have hminmem : (N - p).minFac ∈ (N - p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hminp, hmind, by omega⟩
  have hbounds := hfac (N - p).minFac hminmem
  have hres : (N % 4 = 0 ∧ p % 4 = 1) ∨ (N % 4 = 2 ∧ p % 4 = 3) := by
    obtain ⟨t, ht⟩ := hEven
    omega
  exact ⟨hp20, hpodd, hpN, hcod, hnot2, hc20, by omega, by omega, by omega,
    hcop, hminp, hmind, hminodd, hminmod, hbounds.1, hbounds.2, hres⟩
