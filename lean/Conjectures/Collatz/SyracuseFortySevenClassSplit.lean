import Mathlib

theorem Conjectures.Collatz.SyracuseFortySevenClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 47 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 4) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 4)) ∧ (n % 256 = 175 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) ∧ 8 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 8 < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 47 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 47) + 1) / 2 = 384 * q + 71 := by
      rw [show 3 * (256 * q + 47) + 1 = 2 * (384 * q + 71) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 71) + 1) / 2 = 576 * q + 107 := by
      rw [show 3 * (384 * q + 71) + 1 = 2 * (576 * q + 107) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 107) + 1) / 2 = 864 * q + 161 := by
      rw [show 3 * (576 * q + 107) + 1 = 2 * (864 * q + 161) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (864 * q + 161) + 1) / 4 = 648 * q + 121 := by
      rw [show 3 * (864 * q + 161) + 1 = 4 * (648 * q + 121) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (648 * q + 121) + 1) / 4 = 486 * q + 91 := by
      rw [show 3 * (648 * q + 121) + 1 = 4 * (486 * q + 91) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨192 * q + 35, by ring⟩, ⟨288 * q + 53, by ring⟩, ⟨432 * q + 80, by ring⟩, ⟨324 * q + 60, by ring⟩, ⟨243 * q + 45, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 175 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 175) + 1) / 2 = 384 * q + 263 := by
      rw [show 3 * (256 * q + 175) + 1 = 2 * (384 * q + 263) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 263) + 1) / 2 = 576 * q + 395 := by
      rw [show 3 * (384 * q + 263) + 1 = 2 * (576 * q + 395) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 395) + 1) / 2 = 864 * q + 593 := by
      rw [show 3 * (576 * q + 395) + 1 = 2 * (864 * q + 593) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (864 * q + 593) + 1) / 4 = 648 * q + 445 := by
      rw [show 3 * (864 * q + 593) + 1 = 4 * (648 * q + 445) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨192 * q + 131, by ring⟩, ⟨288 * q + 197, by ring⟩, ⟨432 * q + 296, by ring⟩, ⟨324 * q + 222, by ring⟩, ⟨243 * q + 167, by ring⟩, ?_⟩
    rw [show 3 * (648 * q + 445) + 1 = 8 * (243 * q + 167) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
