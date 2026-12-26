import Mathlib

theorem Conjectures.Collatz.SyracuseNinetySevenClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 97 → Odd ((3 * (n) + 1) / 4) ∧ Odd ((3 * ((3 * (n) + 1) / 4) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 4 < n) ∧ (n % 256 = 225 → Odd ((3 * (n) + 1) / 4) ∧ Odd ((3 * ((3 * (n) + 1) / 4) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2))) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 97 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 97) + 1) / 4 = 192 * q + 73 := by
      rw [show 3 * (256 * q + 97) + 1 = 4 * (192 * q + 73) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 73) + 1) / 4 = 144 * q + 55 := by
      rw [show 3 * (192 * q + 73) + 1 = 4 * (144 * q + 55) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 55) + 1) / 2 = 216 * q + 83 := by
      rw [show 3 * (144 * q + 55) + 1 = 2 * (216 * q + 83) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 83) + 1) / 2 = 324 * q + 125 := by
      rw [show 3 * (216 * q + 83) + 1 = 2 * (324 * q + 125) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨96 * q + 36, by ring⟩, ⟨72 * q + 27, by ring⟩, ⟨108 * q + 41, by ring⟩, ⟨162 * q + 62, by ring⟩, ⟨243 * q + 94, by ring⟩, ?_⟩
    rw [show 3 * (324 * q + 125) + 1 = 4 * (243 * q + 94) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 225 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 225) + 1) / 4 = 192 * q + 169 := by
      rw [show 3 * (256 * q + 225) + 1 = 4 * (192 * q + 169) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 169) + 1) / 4 = 144 * q + 127 := by
      rw [show 3 * (192 * q + 169) + 1 = 4 * (144 * q + 127) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 127) + 1) / 2 = 216 * q + 191 := by
      rw [show 3 * (144 * q + 127) + 1 = 2 * (216 * q + 191) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 191) + 1) / 2 = 324 * q + 287 := by
      rw [show 3 * (216 * q + 191) + 1 = 2 * (324 * q + 287) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (324 * q + 287) + 1) / 2 = 486 * q + 431 := by
      rw [show 3 * (324 * q + 287) + 1 = 2 * (486 * q + 431) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨96 * q + 84, by ring⟩, ⟨72 * q + 63, by ring⟩, ⟨108 * q + 95, by ring⟩, ⟨162 * q + 143, by ring⟩, ⟨243 * q + 215, by ring⟩, by omega⟩
