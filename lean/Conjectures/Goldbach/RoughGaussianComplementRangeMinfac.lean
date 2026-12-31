import Mathlib

theorem Conjectures.Goldbach.RoughGaussianComplementRangeMinfac : (∀ N p : ℕ,
  100 ≤ N → Even N → Nat.Prime p → N < 4 * p → 4 * p < 3 * N →
  1 < N - p → Odd (N - p) → Squarefree (N - p) →
  N ^ 2 < (N - p).minFac ^ 9 →
  25 < p ∧ Odd p ∧ p < N ∧ N < 4 * (N - p) ∧ 4 * (N - p) < 3 * N ∧
  p + (N - p) = N ∧ (N = 2 * p ∨ Nat.Coprime p (N - p)) ∧
  Nat.Prime (N - p).minFac ∧ Odd (N - p).minFac ∧
  (N - p).minFac ∣ N - p ∧ 3 ≤ (N - p).minFac ∧ ¬ 2 ∣ N - p ∧
  ¬ (N - p).minFac ^ 2 ∣ N - p) := by
  intro N p hN hEven hp h1 h2 hc1 hcodd hcsq hmin9
  have hp25 : 25 < p := by omega
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hplt : p < N := by omega
  have hcomp1 : N < 4 * (N - p) := by omega
  have hcomp2 : 4 * (N - p) < 3 * N := by omega
  have hsum : p + (N - p) = N := by omega
  have hnot2 : ¬ 2 ∣ N - p := by
    obtain ⟨a, ha⟩ := hcodd
    rintro ⟨b, hb⟩
    omega
  have hdich : N = 2 * p ∨ Nat.Coprime p (N - p) := by
    by_cases hdvd : p ∣ N - p
    · left
      obtain ⟨k, hk⟩ := hdvd
      have hkpos : 0 < k := by
        by_contra h
        push_neg at h
        interval_cases k
        simp at hk
        omega
      have hclt : N - p < 3 * p := by omega
      have hklt : k < 3 := by
        by_contra h
        push_neg at h
        have hle : p * 3 ≤ p * k := Nat.mul_le_mul_left p h
        omega
      have hkne2 : k ≠ 2 := by
        intro hk2
        apply hnot2
        subst hk2
        use p
        omega
      have hk1 : k = 1 := by omega
      subst hk1
      simp at hk
      omega
    · right
      exact (hp.coprime_iff_not_dvd).mpr hdvd
  have hminprime : Nat.Prime (N - p).minFac :=
    Nat.minFac_prime (by omega)
  have hmindvd : (N - p).minFac ∣ N - p := Nat.minFac_dvd _
  have hminne2 : (N - p).minFac ≠ 2 := by
    intro h
    apply hnot2
    rw [← h]
    exact hmindvd
  have hminodd : Odd (N - p).minFac := hminprime.odd_of_ne_two hminne2
  have hmin3 : 3 ≤ (N - p).minFac := by
    have h := hminprime.two_le
    omega
  have hminsq : ¬ (N - p).minFac ^ 2 ∣ N - p := by
    intro hd
    have hunit : IsUnit (N - p).minFac := by
      apply hcsq
      rwa [pow_two] at hd
    have h1unit : (N - p).minFac = 1 := Nat.isUnit_iff.mp hunit
    omega
  exact ⟨hp25, hpodd, hplt, hcomp1, hcomp2, hsum, hdich, hminprime,
    hminodd, hmindvd, hmin3, hnot2, hminsq⟩
