import Mathlib

theorem Conjectures.Collatz.SyracuseOneHundredTwentyOneClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 121 → Odd ((3 * (n) + 1) / 4) ∧ Odd ((3 * ((3 * (n) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 2) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2)) ∧ (n % 256 = 249 → Odd ((3 * (n) + 1) / 4) ∧ Odd ((3 * ((3 * (n) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 2) + 1) / 4) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 2) + 1) / 4) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 4 < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 121 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 121) + 1) / 4 = 192 * q + 91 := by
      rw [show 3 * (256 * q + 121) + 1 = 4 * (192 * q + 91) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 91) + 1) / 2 = 288 * q + 137 := by
      rw [show 3 * (192 * q + 91) + 1 = 2 * (288 * q + 137) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 137) + 1) / 4 = 216 * q + 103 := by
      rw [show 3 * (288 * q + 137) + 1 = 4 * (216 * q + 103) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 103) + 1) / 2 = 324 * q + 155 := by
      rw [show 3 * (216 * q + 103) + 1 = 2 * (324 * q + 155) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (324 * q + 155) + 1) / 2 = 486 * q + 233 := by
      rw [show 3 * (324 * q + 155) + 1 = 2 * (486 * q + 233) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨96 * q + 45, by ring⟩, ⟨144 * q + 68, by ring⟩, ⟨108 * q + 51, by ring⟩, ⟨162 * q + 77, by ring⟩, ⟨243 * q + 116, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 249 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 249) + 1) / 4 = 192 * q + 187 := by
      rw [show 3 * (256 * q + 249) + 1 = 4 * (192 * q + 187) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 187) + 1) / 2 = 288 * q + 281 := by
      rw [show 3 * (192 * q + 187) + 1 = 2 * (288 * q + 281) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 281) + 1) / 4 = 216 * q + 211 := by
      rw [show 3 * (288 * q + 281) + 1 = 4 * (216 * q + 211) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 211) + 1) / 2 = 324 * q + 317 := by
      rw [show 3 * (216 * q + 211) + 1 = 2 * (324 * q + 317) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨96 * q + 93, by ring⟩, ⟨144 * q + 140, by ring⟩, ⟨108 * q + 105, by ring⟩, ⟨162 * q + 158, by ring⟩, ⟨243 * q + 238, by ring⟩, ?_⟩
    rw [show 3 * (324 * q + 317) + 1 = 4 * (243 * q + 238) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
