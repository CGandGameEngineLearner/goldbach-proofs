import Mathlib

theorem Conjectures.Collatz.SyracuseOneHundredFiveClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 105 → Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) ∧ 8 ∣ 3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1 ∧ ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 8) < n) ∧ (n % 256 = 233 → Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4))) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 105 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 105) + 1) / 4 = 192 * q + 79 := by
      rw [show 3 * (256 * q + 105) + 1 = 4 * (192 * q + 79) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 79) + 1) / 2 = 288 * q + 119 := by
      rw [show 3 * (192 * q + 79) + 1 = 2 * (288 * q + 119) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 119) + 1) / 2 = 432 * q + 179 := by
      rw [show 3 * (288 * q + 119) + 1 = 2 * (432 * q + 179) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 179) + 1) / 2 = 648 * q + 269 := by
      rw [show 3 * (432 * q + 179) + 1 = 2 * (648 * q + 269) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨96 * q + 39, by ring⟩, ⟨144 * q + 59, by ring⟩, ⟨216 * q + 89, by ring⟩, ⟨324 * q + 134, by ring⟩, ⟨243 * q + 101, by ring⟩, ?_⟩
    rw [show 3 * (648 * q + 269) + 1 = 8 * (243 * q + 101) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 233 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 233) + 1) / 4 = 192 * q + 175 := by
      rw [show 3 * (256 * q + 233) + 1 = 4 * (192 * q + 175) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 175) + 1) / 2 = 288 * q + 263 := by
      rw [show 3 * (192 * q + 175) + 1 = 2 * (288 * q + 263) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 263) + 1) / 2 = 432 * q + 395 := by
      rw [show 3 * (288 * q + 263) + 1 = 2 * (432 * q + 395) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 395) + 1) / 2 = 648 * q + 593 := by
      rw [show 3 * (432 * q + 395) + 1 = 2 * (648 * q + 593) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (648 * q + 593) + 1) / 4 = 486 * q + 445 := by
      rw [show 3 * (648 * q + 593) + 1 = 4 * (486 * q + 445) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨96 * q + 87, by ring⟩, ⟨144 * q + 131, by ring⟩, ⟨216 * q + 197, by ring⟩, ⟨324 * q + 296, by ring⟩, ⟨243 * q + 222, by ring⟩, by omega⟩
