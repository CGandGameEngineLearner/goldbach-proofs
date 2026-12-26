import Mathlib

theorem Conjectures.Collatz.SyracuseOneHundredThreeClass : (∀ n : ℕ, Odd n → (n % 128 = 103 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2))) := by
  intro n _hn
  intro h
  obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 103 := ⟨n / 128, by omega⟩
  subst hq
  have hA : (3 * (128 * q + 103) + 1) / 2 = 192 * q + 155 := by
    rw [show 3 * (128 * q + 103) + 1 = 2 * (192 * q + 155) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have hB : (3 * (192 * q + 155) + 1) / 2 = 288 * q + 233 := by
    rw [show 3 * (192 * q + 155) + 1 = 2 * (288 * q + 233) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have hC : (3 * (288 * q + 233) + 1) / 4 = 216 * q + 175 := by
    rw [show 3 * (288 * q + 233) + 1 = 4 * (216 * q + 175) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have hD : (3 * (216 * q + 175) + 1) / 2 = 324 * q + 263 := by
    rw [show 3 * (216 * q + 175) + 1 = 2 * (324 * q + 263) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have hE : (3 * (324 * q + 263) + 1) / 2 = 486 * q + 395 := by
    rw [show 3 * (324 * q + 263) + 1 = 2 * (486 * q + 395) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hA, hB, hC, hD, hE]
  exact ⟨⟨96 * q + 77, by ring⟩, ⟨144 * q + 116, by ring⟩, ⟨108 * q + 87, by ring⟩, ⟨162 * q + 131, by ring⟩, ⟨243 * q + 197, by ring⟩, by omega⟩
