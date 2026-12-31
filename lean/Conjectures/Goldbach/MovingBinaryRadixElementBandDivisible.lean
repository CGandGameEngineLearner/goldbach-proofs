import Mathlib

theorem Conjectures.Goldbach.MovingBinaryRadixElementBandDivisible : (∀ k : ℕ, ∀ J : Finset ℕ,
  4 ≤ k → J ⊆ Finset.Icc 1 (k - 1) →
  Even ((2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j) ∧
  (2 ^ k) ∣ ((2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j) ∧
  ((2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j) % (2 ^ k) = 0 ∧
  (2 ^ k) ^ k ≤ (2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j ∧
  (2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j < 2 * (2 ^ k) ^ k ∧
  ¬ Odd ((2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j) ∧
  ((2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j).minFac = 2 ∧
  (J.Nonempty → (2 ^ k) ^ k < (2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j) ∧
  (J = ∅ → (2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j = (2 ^ k) ^ k) ∧
  2 ∣ ((2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j) ∧
  (∑ j ∈ J, (2 ^ k) ^ j) ≤ (k - 1) * (2 ^ k) ^ (k - 1)) := by
  intro k J hk hJ
  have hBpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hBge : 16 ≤ 2 ^ k := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hBkpos : 0 < (2 ^ k) ^ k := pow_pos hBpos k
  have hsum_dvd : (2 ^ k) ∣ ∑ j ∈ J, (2 ^ k) ^ j := by
    apply Finset.dvd_sum
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (hJ hj)).1
    exact dvd_pow_self (2 ^ k) (by omega)
  have hdvd : (2 ^ k) ∣ (2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j :=
    dvd_add (dvd_pow_self (2 ^ k) (by omega)) hsum_dvd
  have h2dvd : 2 ∣ (2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j := by
    have h2B : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    exact dvd_trans h2B hdvd
  have heven : Even ((2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j) :=
    even_iff_two_dvd.mpr h2dvd
  have hmod : ((2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j) % (2 ^ k) = 0 := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc]
    exact Nat.mul_mod_right _ _
  have hcard : J.card ≤ k - 1 := by
    have h1 : J.card ≤ (Finset.Icc 1 (k - 1)).card := Finset.card_le_card hJ
    rw [Nat.card_Icc] at h1
    omega
  have hsum_le : (∑ j ∈ J, (2 ^ k) ^ j) ≤ (k - 1) * (2 ^ k) ^ (k - 1) := by
    have h2 : (∑ j ∈ J, (2 ^ k) ^ j) ≤ J.card • (2 ^ k) ^ (k - 1) := by
      apply Finset.sum_le_card_nsmul
      intro j hj
      have hjk : j ≤ k - 1 := (Finset.mem_Icc.mp (hJ hj)).2
      exact Nat.pow_le_pow_right (by omega) hjk
    rw [smul_eq_mul] at h2
    exact le_trans h2 (Nat.mul_le_mul_right _ hcard)
  have hsum_lt : (∑ j ∈ J, (2 ^ k) ^ j) < (2 ^ k) ^ k := by
    have hpos : 0 < (2 ^ k) ^ (k - 1) := pow_pos hBpos (k - 1)
    have hlt : (k - 1) * (2 ^ k) ^ (k - 1) < (2 ^ k) * (2 ^ k) ^ (k - 1) := by
      have h3 : k < 2 ^ k := Nat.lt_two_pow_self
      exact mul_lt_mul_of_pos_right (by omega) hpos
    have heq : (2 ^ k) * (2 ^ k) ^ (k - 1) = (2 ^ k) ^ k := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  have hminFac : ((2 ^ k) ^ k + ∑ j ∈ J, (2 ^ k) ^ j).minFac = 2 := by
    rw [Nat.minFac_eq_two_iff]
    exact even_iff_two_dvd.mp heven
  refine ⟨heven, hdvd, hmod, by omega, by omega,
    Nat.not_odd_iff_even.mpr heven, hminFac, ?_, ?_, h2dvd, hsum_le⟩
  · intro hne
    have hpos : 0 < ∑ j ∈ J, (2 ^ k) ^ j := by
      apply Finset.sum_pos
      · intro j _
        exact pow_pos hBpos j
      · exact hne
    omega
  · intro hempty
    simp [hempty]
