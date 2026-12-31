import Mathlib

theorem Conjectures.Goldbach.TernaryChannelPrimeResidueSeparation : (∀ j k : ℕ,
  j ≤ k →
  Odd (2 * j + 3) ∧ 3 ≤ 2 * j + 3 ∧ (2 * j + 3) % 2 = 1 ∧
  ¬ 2 ∣ 2 * j + 3 ∧ Nat.Coprime (2 * j + 3) 2 ∧
  (Even j → (2 * j + 3) % 4 = 3) ∧
  (Odd j → (2 * j + 3) % 4 = 1) ∧
  ((Even (k - j) ∧ (2 * (k - j) + 3) % 4 = 3) ∨
   (Odd (k - j) ∧ (2 * (k - j) + 3) % 4 = 1)) ∧
  j + (k - j) = k ∧ k - j ≤ k ∧
  Nat.Prime (2 * j + 3).minFac ∧ 3 ≤ (2 * j + 3).minFac ∧
  (2 * j + 3).minFac ∣ 2 * j + 3 ∧
  (Nat.Prime (2 * j + 3) →
    (2 * j + 3).minFac = 2 * j + 3 ∧
    (2 * j + 3).primeFactorsList = [2 * j + 3] ∧
    (2 * j + 3).primeFactorsList.length = 1 ∧
    (2 * j + 3).primeFactorsList.prod = 2 * j + 3 ∧
    (∀ l : ℕ, l ∈ (2 * j + 3).primeFactorsList →
      l = 2 * j + 3 ∧ Nat.Prime l ∧ Odd l) ∧
    (Even j → (2 * j + 3) % 4 = 3) ∧
    (Odd j → (2 * j + 3) % 4 = 1)) ∧
  (∀ q : ℕ, Nat.Prime q → q ∣ 2 * j + 3 →
    Odd q ∧ q ≠ 2 ∧ 3 ≤ q ∧ q ≤ 2 * j + 3 ∧
    (q % 4 = 1 ∨ q % 4 = 3) ∧ Nat.Coprime q 2)) := by
  intro j k hjk
  have hodd : Odd (2 * j + 3) := ⟨j + 1, by ring⟩
  have hnot2 : ¬ 2 ∣ 2 * j + 3 := by
    intro h
    obtain ⟨t, ht⟩ := h
    omega
  have hcop : Nat.Coprime (2 * j + 3) 2 :=
    (((by norm_num : Nat.Prime 2).coprime_iff_not_dvd).mpr hnot2).symm
  have hevenMod : ∀ t : ℕ, Even t → (2 * t + 3) % 4 = 3 := by
    intro t ht
    obtain ⟨s, hs⟩ := ht
    omega
  have hoddMod : ∀ t : ℕ, Odd t → (2 * t + 3) % 4 = 1 := by
    intro t ht
    obtain ⟨s, hs⟩ := ht
    omega
  have hkj : (Even (k - j) ∧ (2 * (k - j) + 3) % 4 = 3) ∨
      (Odd (k - j) ∧ (2 * (k - j) + 3) % 4 = 1) := by
    rcases Nat.even_or_odd (k - j) with h | h
    · exact Or.inl ⟨h, hevenMod _ h⟩
    · exact Or.inr ⟨h, hoddMod _ h⟩
  have hminPrime : Nat.Prime (2 * j + 3).minFac := Nat.minFac_prime (by omega)
  have hminDvd : (2 * j + 3).minFac ∣ 2 * j + 3 := Nat.minFac_dvd _
  have hminNe2 : (2 * j + 3).minFac ≠ 2 := by
    intro h
    have hd := hminDvd
    rw [h] at hd
    exact hnot2 hd
  have hminGe3 : 3 ≤ (2 * j + 3).minFac := by
    have h2 := hminPrime.two_le
    omega
  refine ⟨hodd, by omega, by omega, hnot2, hcop, hevenMod j, hoddMod j, hkj,
    by omega, by omega, hminPrime, hminGe3, hminDvd, ?_, ?_⟩
  · intro hp
    have hlist : (2 * j + 3).primeFactorsList = [2 * j + 3] :=
      Nat.primeFactorsList_prime hp
    refine ⟨hp.minFac_eq, hlist, by simp [hlist], by rw [hlist]; simp, ?_,
      hevenMod j, hoddMod j⟩
    intro l hl
    rw [hlist] at hl
    simp only [List.mem_singleton] at hl
    refine ⟨hl, ?_, ?_⟩ <;> rw [hl]
    · exact hp
    · exact hodd
  · intro q hq hqdvd
    have hqne2 : q ≠ 2 := by
      intro h
      rw [h] at hqdvd
      exact hnot2 hqdvd
    have hqodd : Odd q := by
      rcases Nat.even_or_odd q with h | h
      · exfalso
        exact hnot2 (dvd_trans h.two_dvd hqdvd)
      · exact h
    have hqle : q ≤ 2 * j + 3 := Nat.le_of_dvd (by omega) hqdvd
    have hqcop : Nat.Coprime q 2 := by
      apply hq.coprime_iff_not_dvd.mpr
      intro hd
      have hle := Nat.le_of_dvd (by norm_num) hd
      have h2 := hq.two_le
      omega
    refine ⟨hqodd, hqne2, by have h2 := hq.two_le; omega, hqle, ?_, hqcop⟩
    obtain ⟨t, ht⟩ := hqodd
    omega
