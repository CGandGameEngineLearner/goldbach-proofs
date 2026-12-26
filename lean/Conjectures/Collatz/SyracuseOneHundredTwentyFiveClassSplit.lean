import Mathlib

theorem Conjectures.Collatz.SyracuseOneHundredTwentyFiveClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 125 → Odd ((3 * (n) + 1) / 8) ∧ Odd ((3 * ((3 * (n) + 1) / 8) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 2) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4 < n) ∧ (n % 256 = 253 → Odd ((3 * (n) + 1) / 8) ∧ Odd ((3 * ((3 * (n) + 1) / 8) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2))) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 125 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 125) + 1) / 8 = 96 * q + 47 := by
      rw [show 3 * (256 * q + 125) + 1 = 8 * (96 * q + 47) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (96 * q + 47) + 1) / 2 = 144 * q + 71 := by
      rw [show 3 * (96 * q + 47) + 1 = 2 * (144 * q + 71) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 71) + 1) / 2 = 216 * q + 107 := by
      rw [show 3 * (144 * q + 71) + 1 = 2 * (216 * q + 107) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 107) + 1) / 2 = 324 * q + 161 := by
      rw [show 3 * (216 * q + 107) + 1 = 2 * (324 * q + 161) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨48 * q + 23, by ring⟩, ⟨72 * q + 35, by ring⟩, ⟨108 * q + 53, by ring⟩, ⟨162 * q + 80, by ring⟩, ⟨243 * q + 121, by ring⟩, ?_⟩
    rw [show 3 * (324 * q + 161) + 1 = 4 * (243 * q + 121) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 253 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 253) + 1) / 8 = 96 * q + 95 := by
      rw [show 3 * (256 * q + 253) + 1 = 8 * (96 * q + 95) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (96 * q + 95) + 1) / 2 = 144 * q + 143 := by
      rw [show 3 * (96 * q + 95) + 1 = 2 * (144 * q + 143) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 143) + 1) / 2 = 216 * q + 215 := by
      rw [show 3 * (144 * q + 143) + 1 = 2 * (216 * q + 215) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 215) + 1) / 2 = 324 * q + 323 := by
      rw [show 3 * (216 * q + 215) + 1 = 2 * (324 * q + 323) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (324 * q + 323) + 1) / 2 = 486 * q + 485 := by
      rw [show 3 * (324 * q + 323) + 1 = 2 * (486 * q + 485) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨48 * q + 47, by ring⟩, ⟨72 * q + 71, by ring⟩, ⟨108 * q + 107, by ring⟩, ⟨162 * q + 161, by ring⟩, ⟨243 * q + 242, by ring⟩, by omega⟩
