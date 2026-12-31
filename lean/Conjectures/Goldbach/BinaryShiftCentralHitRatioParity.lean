import Mathlib

theorem Conjectures.Goldbach.BinaryShiftCentralHitRatioParity : (∀ n e p q : ℕ, 16 ≤ n → Even n → 1 ≤ e → (2 ^ e) ^ 2 ≤ n →
  Nat.Prime p → Nat.Prime q → n = p + q + 2 ^ e →
  p + q ≤ 3 * p → 3 * p ≤ 2 * (p + q) →
  Odd p ∧ Odd q ∧ q ≤ 2 * p ∧ p ≤ 2 * q ∧
  p + q ≤ 3 * q ∧ 3 * q ≤ 2 * (p + q) ∧
  n - 2 ^ e = p + q ∧ 2 ^ e ≤ n / 4) := by
  intro n e p q hn16 hneven he hsq hp hq hn h1 h2
  obtain ⟨r, hr⟩ := hneven
  have h2dvd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  obtain ⟨t, ht⟩ := h2dvd
  have hcases : e = 1 ∨ 2 ≤ e := by omega
  have hmul : 2 ≤ e → 2 ^ e * 4 ≤ (2 ^ e) ^ 2 := by
    intro he2
    have ha4 : 4 ≤ 2 ^ e := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he2
    have h := Nat.mul_le_mul_left (2 ^ e) ha4
    rw [pow_two]
    exact h
  have habound : 2 ^ e ≤ n / 4 := by
    rcases hcases with rfl | he2
    · norm_num
      omega
    · have h := hmul he2
      omega
  have hpmod : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with hp2 | hodd
    · exfalso
      have hqeven : Even q := by omega
      rcases hq.eq_two_or_odd with hq2 | hqodd
      · rcases hcases with rfl | he2
        · norm_num at hn
          omega
        · have h := hmul he2
          have ha4 : 4 ≤ 2 ^ e := by
            calc (4 : ℕ) = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he2
          omega
      · omega
    · exact hodd
  have hpodd : Odd p := Nat.odd_iff.mpr hpmod
  have hqmod : q % 2 = 1 := by omega
  have hqodd : Odd q := Nat.odd_iff.mpr hqmod
  exact ⟨hpodd, hqodd, by omega, by omega, by omega, by omega, by omega, habound⟩
