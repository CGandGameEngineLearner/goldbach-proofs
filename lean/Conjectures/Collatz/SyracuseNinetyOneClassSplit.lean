import Mathlib

theorem Conjectures.Collatz.SyracuseNinetyOneClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 91 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 4) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 4)) ∧ (n % 256 = 219 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) ∧ 8 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 8 < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 91 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 91) + 1) / 2 = 384 * q + 137 := by
      rw [show 3 * (256 * q + 91) + 1 = 2 * (384 * q + 137) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 137) + 1) / 4 = 288 * q + 103 := by
      rw [show 3 * (384 * q + 137) + 1 = 4 * (288 * q + 103) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 103) + 1) / 2 = 432 * q + 155 := by
      rw [show 3 * (288 * q + 103) + 1 = 2 * (432 * q + 155) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 155) + 1) / 2 = 648 * q + 233 := by
      rw [show 3 * (432 * q + 155) + 1 = 2 * (648 * q + 233) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (648 * q + 233) + 1) / 4 = 486 * q + 175 := by
      rw [show 3 * (648 * q + 233) + 1 = 4 * (486 * q + 175) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨192 * q + 68, by ring⟩, ⟨144 * q + 51, by ring⟩, ⟨216 * q + 77, by ring⟩, ⟨324 * q + 116, by ring⟩, ⟨243 * q + 87, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 219 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 219) + 1) / 2 = 384 * q + 329 := by
      rw [show 3 * (256 * q + 219) + 1 = 2 * (384 * q + 329) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 329) + 1) / 4 = 288 * q + 247 := by
      rw [show 3 * (384 * q + 329) + 1 = 4 * (288 * q + 247) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 247) + 1) / 2 = 432 * q + 371 := by
      rw [show 3 * (288 * q + 247) + 1 = 2 * (432 * q + 371) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 371) + 1) / 2 = 648 * q + 557 := by
      rw [show 3 * (432 * q + 371) + 1 = 2 * (648 * q + 557) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨192 * q + 164, by ring⟩, ⟨144 * q + 123, by ring⟩, ⟨216 * q + 185, by ring⟩, ⟨324 * q + 278, by ring⟩, ⟨243 * q + 209, by ring⟩, ?_⟩
    rw [show 3 * (648 * q + 557) + 1 = 8 * (243 * q + 209) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
