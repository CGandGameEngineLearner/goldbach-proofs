import Mathlib

theorem Conjectures.Collatz.SyracuseSeventyNineClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 79 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 8) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 8) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 4 < n) ∧ (n % 256 = 207 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 8) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 2) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 2))) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 79 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 79) + 1) / 2 = 384 * q + 119 := by
      rw [show 3 * (256 * q + 79) + 1 = 2 * (384 * q + 119) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 119) + 1) / 2 = 576 * q + 179 := by
      rw [show 3 * (384 * q + 119) + 1 = 2 * (576 * q + 179) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 179) + 1) / 2 = 864 * q + 269 := by
      rw [show 3 * (576 * q + 179) + 1 = 2 * (864 * q + 269) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (864 * q + 269) + 1) / 8 = 324 * q + 101 := by
      rw [show 3 * (864 * q + 269) + 1 = 8 * (324 * q + 101) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨192 * q + 59, by ring⟩, ⟨288 * q + 89, by ring⟩, ⟨432 * q + 134, by ring⟩, ⟨162 * q + 50, by ring⟩, ⟨243 * q + 76, by ring⟩, ?_⟩
    rw [show 3 * (324 * q + 101) + 1 = 4 * (243 * q + 76) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 207 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 207) + 1) / 2 = 384 * q + 311 := by
      rw [show 3 * (256 * q + 207) + 1 = 2 * (384 * q + 311) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 311) + 1) / 2 = 576 * q + 467 := by
      rw [show 3 * (384 * q + 311) + 1 = 2 * (576 * q + 467) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 467) + 1) / 2 = 864 * q + 701 := by
      rw [show 3 * (576 * q + 467) + 1 = 2 * (864 * q + 701) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (864 * q + 701) + 1) / 8 = 324 * q + 263 := by
      rw [show 3 * (864 * q + 701) + 1 = 8 * (324 * q + 263) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (324 * q + 263) + 1) / 2 = 486 * q + 395 := by
      rw [show 3 * (324 * q + 263) + 1 = 2 * (486 * q + 395) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨192 * q + 155, by ring⟩, ⟨288 * q + 233, by ring⟩, ⟨432 * q + 350, by ring⟩, ⟨162 * q + 131, by ring⟩, ⟨243 * q + 197, by ring⟩, by omega⟩
