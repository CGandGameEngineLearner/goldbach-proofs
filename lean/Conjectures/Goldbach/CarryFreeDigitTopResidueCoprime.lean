import Mathlib

theorem Conjectures.Goldbach.CarryFreeDigitTopResidueCoprime : (∀ b N k : ℕ,
  Nat.Prime b → 101 ≤ b → b ^ k ≤ N → N < b ^ (k + 1) →
  (∀ j : ℕ, j < k + 1 → (N / b ^ j) % b = b - 3 ∨ (N / b ^ j) % b = b - 1) →
  (N % b = b - 3 ∨ N % b = b - 1) ∧ 98 ≤ N % b ∧ N % b < b ∧ Even (N % b) ∧
  ¬ b ∣ N ∧ Nat.Coprime N b ∧ (b ∣ N + 3 ∨ b ∣ N + 1) ∧
  (N / b ^ k = b - 3 ∨ N / b ^ k = b - 1) ∧ 98 * b ^ k ≤ N ∧ N < b * b ^ k ∧
  Even (N / b ^ k) ∧ 1 ≤ N / b ^ k ∧ N / b ^ k < b ∧
  ((b - 3) * b ^ k ≤ N ∧ N < (b - 2) * b ^ k ∨
   (b - 1) * b ^ k ≤ N ∧ N < b * b ^ k)) := by
  intro b N k hb hb101 hlow hhigh hdig
  have hbodd : Odd b := hb.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := hbodd
  have hbkpos : 0 < b ^ k := pow_pos (by omega) k
  have h0 : N % b = b - 3 ∨ N % b = b - 1 := by
    have h := hdig 0 (by omega)
    simpa using h
  have hqge : 1 ≤ N / b ^ k := Nat.div_pos hlow hbkpos
  have hNb : N < b * b ^ k := by
    have h := hhigh
    rw [pow_succ'] at h
    exact h
  have hqlt : N / b ^ k < b := by
    rw [Nat.div_lt_iff_lt_mul hbkpos]
    calc N < b * b ^ k := hNb
      _ = b * b ^ k := rfl
  have hq : N / b ^ k = b - 3 ∨ N / b ^ k = b - 1 := by
    have h := hdig k (by omega)
    rwa [Nat.mod_eq_of_lt hqlt] at h
  have heven3 : Even (b - 3) := ⟨t - 1, by omega⟩
  have heven1 : Even (b - 1) := ⟨t, by omega⟩
  have hmodlt : N % b < b := Nat.mod_lt N (by omega)
  have hnoteven : Even (N % b) := by
    rcases h0 with h | h <;> rw [h]
    · exact heven3
    · exact heven1
  have hndvd : ¬ b ∣ N := by
    intro hdvd
    have hmod0 : N % b = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    rcases h0 with h | h <;> omega
  have hcop : Nat.Coprime N b :=
    (hb.coprime_iff_not_dvd.mpr hndvd).symm
  have hdvdor : b ∣ N + 3 ∨ b ∣ N + 1 := by
    have hdecomp := Nat.div_add_mod N b
    rcases h0 with h | h
    · left
      exact ⟨N / b + 1, by rw [mul_add, mul_one]; omega⟩
    · right
      exact ⟨N / b + 1, by rw [mul_add, mul_one]; omega⟩
  have hqmul : (N / b ^ k) * b ^ k ≤ N := Nat.div_mul_le_self N (b ^ k)
  have hNltq : N < (N / b ^ k + 1) * b ^ k := by
    have hdm : (N / b ^ k) * b ^ k + N % b ^ k = N := Nat.div_add_mod' N (b ^ k)
    have hmod := Nat.mod_lt N hbkpos
    have hmul : (N / b ^ k + 1) * b ^ k = (N / b ^ k) * b ^ k + b ^ k := by
      rw [add_mul, one_mul]
    rw [hmul]
    omega
  have h98 : 98 * b ^ k ≤ N := by
    have h98q : 98 ≤ N / b ^ k := by rcases hq with h | h <;> omega
    calc 98 * b ^ k ≤ (N / b ^ k) * b ^ k :=
          Nat.mul_le_mul_right (b ^ k) h98q
      _ ≤ N := hqmul
  have hqeven : Even (N / b ^ k) := by
    rcases hq with h | h <;> rw [h]
    · exact heven3
    · exact heven1
  have hband : (b - 3) * b ^ k ≤ N ∧ N < (b - 2) * b ^ k ∨
      (b - 1) * b ^ k ≤ N ∧ N < b * b ^ k := by
    rcases hq with h | h
    · left
      constructor
      · rwa [h] at hqmul
      · have hsucc : N / b ^ k + 1 = b - 2 := by omega
        rwa [hsucc] at hNltq
    · right
      constructor
      · rwa [h] at hqmul
      · exact hNb
  refine ⟨h0, by rcases h0 with h | h <;> omega, hmodlt, hnoteven, hndvd,
    hcop, hdvdor, hq, h98, hNb, hqeven, hqge, hqlt, hband⟩
