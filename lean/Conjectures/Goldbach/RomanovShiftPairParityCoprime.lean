import Mathlib

theorem Conjectures.Goldbach.RomanovShiftPairParityCoprime : (∀ n j k : ℕ, Odd n → 1 ≤ j → j < k →
  Nat.Prime (n - 2 ^ j) → Nat.Prime (n - 2 ^ k) →
  n - 2 ^ k < n - 2 ^ j ∧
  Odd (n - 2 ^ j) ∧ Odd (n - 2 ^ k) ∧
  Nat.Coprime (n - 2 ^ j) (n - 2 ^ k) ∧
  Nat.dist (n - 2 ^ j) (n - 2 ^ k) = 2 ^ k - 2 ^ j ∧
  2 ^ j ∣ Nat.dist (n - 2 ^ j) (n - 2 ^ k) ∧
  ¬ (n - 2 ^ j) ∣ Nat.dist (n - 2 ^ j) (n - 2 ^ k) ∧
  ¬ (n - 2 ^ k) ∣ Nat.dist (n - 2 ^ j) (n - 2 ^ k) ∧
  Nat.Coprime (n - 2 ^ j) (2 ^ j) ∧
  Nat.Coprime (n - 2 ^ k) (2 ^ k) ∧
  (n - 2 ^ j = 3 ∨ n - 2 ^ k = 3 ∨ n % 3 = 0 ∨
    (n % 3 = 1 ∧ Odd j ∧ Odd k) ∨
    (n % 3 = 2 ∧ Even j ∧ Even k)) ∧
  4 * (n - 2 ^ j) * (n - 2 ^ k) +
    (Nat.dist (n - 2 ^ j) (n - 2 ^ k)) ^ 2 =
    (2 * n - 2 ^ j - 2 ^ k) ^ 2) := by
  intro n j k hn hj1 hjk hp hq
  have hpow : 2 ^ j < 2 ^ k := by
    exact pow_lt_pow_right₀ (by norm_num) hjk
  have hp2 : 2 ≤ n - 2 ^ j := hp.two_le
  have hq2 : 2 ≤ n - 2 ^ k := hq.two_le
  have hjeven : Even (2 ^ j) := by
    obtain ⟨t, ht⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    rw [ht, pow_succ]
    exact ⟨2 ^ t, by ring⟩
  have hkeven : Even (2 ^ k) := by
    obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [ht, pow_succ]
    exact ⟨2 ^ t, by ring⟩
  have hpodd : Odd (n - 2 ^ j) := by
    obtain ⟨a, ha⟩ := hn
    obtain ⟨b, hb⟩ := hjeven
    exact ⟨a - b, by omega⟩
  have hqodd : Odd (n - 2 ^ k) := by
    obtain ⟨a, ha⟩ := hn
    obtain ⟨b, hb⟩ := hkeven
    exact ⟨a - b, by omega⟩
  have hqp : n - 2 ^ k < n - 2 ^ j := by omega
  have hdist : Nat.dist (n - 2 ^ j) (n - 2 ^ k) = 2 ^ k - 2 ^ j := by
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hqp.le]
    omega
  have hcop : Nat.Coprime (n - 2 ^ j) (n - 2 ^ k) := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    rcases hq.eq_one_or_self_of_dvd _ hd with h | h
    · omega
    · omega
  have hndvd1 : ¬ (n - 2 ^ j) ∣ Nat.dist (n - 2 ^ j) (n - 2 ^ k) := by
    intro hd
    have hsum : n - 2 ^ j = (n - 2 ^ k) + Nat.dist (n - 2 ^ j) (n - 2 ^ k) := by
      rw [hdist]; omega
    have hd2 : (n - 2 ^ j) ∣ (n - 2 ^ k) := by
      have h3 : (n - 2 ^ j) ∣ (n - 2 ^ j) - Nat.dist (n - 2 ^ j) (n - 2 ^ k) :=
        Nat.dvd_sub (dvd_refl _) hd
      have heq : (n - 2 ^ j) - Nat.dist (n - 2 ^ j) (n - 2 ^ k) = n - 2 ^ k := by
        rw [hdist]; omega
      rwa [heq] at h3
    rcases hq.eq_one_or_self_of_dvd _ hd2 with h | h <;> omega
  have hndvd2 : ¬ (n - 2 ^ k) ∣ Nat.dist (n - 2 ^ j) (n - 2 ^ k) := by
    intro hd
    have hsum : n - 2 ^ j = (n - 2 ^ k) + Nat.dist (n - 2 ^ j) (n - 2 ^ k) := by
      rw [hdist]; omega
    have hd2 : (n - 2 ^ k) ∣ (n - 2 ^ j) := by
      rw [hsum]
      exact dvd_add (dvd_refl _) hd
    rcases hp.eq_one_or_self_of_dvd _ hd2 with h | h <;> omega
  have hcop2 : ∀ x e : ℕ, Nat.Prime x → Odd x → Nat.Coprime x (2 ^ e) := by
    intro x e hx hxodd
    apply Nat.Coprime.pow_right
    rw [hx.coprime_iff_not_dvd]
    intro hd
    have hle : x ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    have hx2 : 2 ≤ x := hx.two_le
    obtain ⟨a, ha⟩ := hxodd
    omega
  have hmod : ∀ e : ℕ, (Even e ∧ 2 ^ e % 3 = 1) ∨ (Odd e ∧ 2 ^ e % 3 = 2) := by
    intro e
    rcases Nat.even_or_odd e with he | he
    · left
      obtain ⟨t, ht⟩ := he
      refine ⟨⟨t, ht⟩, ?_⟩
      have h4 : (4 : ℕ) ^ t % 3 = 1 := by
        have hmodeq : (4 : ℕ) ≡ 1 [MOD 3] := by decide
        have := hmodeq.pow t
        simpa [Nat.ModEq] using this
      have heq : 2 ^ e = 4 ^ t := by
        rw [ht, pow_add, ← mul_pow]
        norm_num
      rw [heq, h4]
    · right
      obtain ⟨t, ht⟩ := he
      refine ⟨⟨t, ht⟩, ?_⟩
      have h4 : (4 : ℕ) ^ t % 3 = 1 := by
        have hmodeq : (4 : ℕ) ≡ 1 [MOD 3] := by decide
        have := hmodeq.pow t
        simpa [Nat.ModEq] using this
      have heq : 2 ^ e = 2 * 4 ^ t := by
        rw [ht, pow_succ, pow_mul]
        norm_num
        ring
      rw [heq, Nat.mul_mod, h4]
  have hbranch : n - 2 ^ j = 3 ∨ n - 2 ^ k = 3 ∨ n % 3 = 0 ∨
      (n % 3 = 1 ∧ Odd j ∧ Odd k) ∨ (n % 3 = 2 ∧ Even j ∧ Even k) := by
    by_cases hp3 : n - 2 ^ j = 3
    · exact Or.inl hp3
    by_cases hq3 : n - 2 ^ k = 3
    · exact Or.inr (Or.inl hq3)
    by_cases hn3 : n % 3 = 0
    · exact Or.inr (Or.inr (Or.inl hn3))
    have hpmod : (n - 2 ^ j) % 3 ≠ 0 := by
      intro h
      have hd : 3 ∣ n - 2 ^ j := Nat.dvd_of_mod_eq_zero h
      rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h1
      · norm_num at h1
      · exact hp3 h1.symm
    have hqmod : (n - 2 ^ k) % 3 ≠ 0 := by
      intro h
      have hd : 3 ∣ n - 2 ^ k := Nat.dvd_of_mod_eq_zero h
      rcases hq.eq_one_or_self_of_dvd 3 hd with h1 | h1
      · norm_num at h1
      · exact hq3 h1.symm
    have hnj : n = (n - 2 ^ j) + 2 ^ j := by omega
    have hnk : n = (n - 2 ^ k) + 2 ^ k := by omega
    rcases hmod j with ⟨hje, hjm⟩ | ⟨hjo, hjm⟩ <;>
      rcases hmod k with ⟨hke, hkm⟩ | ⟨hko, hkm⟩
    · right; right; right; right
      exact ⟨by omega, hje, hke⟩
    · exfalso; omega
    · exfalso; omega
    · right; right; right; left
      exact ⟨by omega, hjo, hko⟩
  have hid : ∀ P Q : ℕ, Q ≤ P → 4 * P * Q + (P - Q) ^ 2 = (P + Q) ^ 2 := by
    intro P Q hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left]
    ring
  refine ⟨hqp, hpodd, hqodd, hcop, hdist, ?_, hndvd1, hndvd2,
    hcop2 _ _ hp hpodd, hcop2 _ _ hq hqodd, hbranch, ?_⟩
  · rw [hdist]
    exact Nat.dvd_sub (pow_dvd_pow 2 hjk.le) (dvd_refl _)
  · rw [hdist]
    have hsum : 2 * n - 2 ^ j - 2 ^ k = (n - 2 ^ j) + (n - 2 ^ k) := by omega
    rw [hsum]
    have h2 : (2 ^ k - 2 ^ j) = (n - 2 ^ j) - (n - 2 ^ k) := by omega
    rw [h2]
    exact hid _ _ hqp.le
