import Mathlib

theorem Conjectures.Collatz.SyracuseSeventyOneClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 71 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 4) + 1) / 2) ∧ n < (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 4) + 1) / 2) ∧ (n % 256 = 199 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 4) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 4) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 4) + 1) / 4 < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 71 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 71) + 1) / 2 = 384 * q + 107 := by
      rw [show 3 * (256 * q + 71) + 1 = 2 * (384 * q + 107) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 107) + 1) / 2 = 576 * q + 161 := by
      rw [show 3 * (384 * q + 107) + 1 = 2 * (576 * q + 161) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 161) + 1) / 4 = 432 * q + 121 := by
      rw [show 3 * (576 * q + 161) + 1 = 4 * (432 * q + 121) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 121) + 1) / 4 = 324 * q + 91 := by
      rw [show 3 * (432 * q + 121) + 1 = 4 * (324 * q + 91) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (324 * q + 91) + 1) / 2 = 486 * q + 137 := by
      rw [show 3 * (324 * q + 91) + 1 = 2 * (486 * q + 137) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨192 * q + 53, by ring⟩, ⟨288 * q + 80, by ring⟩, ⟨216 * q + 60, by ring⟩, ⟨162 * q + 45, by ring⟩, ⟨243 * q + 68, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 199 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 199) + 1) / 2 = 384 * q + 299 := by
      rw [show 3 * (256 * q + 199) + 1 = 2 * (384 * q + 299) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 299) + 1) / 2 = 576 * q + 449 := by
      rw [show 3 * (384 * q + 299) + 1 = 2 * (576 * q + 449) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 449) + 1) / 4 = 432 * q + 337 := by
      rw [show 3 * (576 * q + 449) + 1 = 4 * (432 * q + 337) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 337) + 1) / 4 = 324 * q + 253 := by
      rw [show 3 * (432 * q + 337) + 1 = 4 * (324 * q + 253) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨192 * q + 149, by ring⟩, ⟨288 * q + 224, by ring⟩, ⟨216 * q + 168, by ring⟩, ⟨162 * q + 126, by ring⟩, ⟨243 * q + 190, by ring⟩, ?_⟩
    rw [show 3 * (324 * q + 253) + 1 = 4 * (243 * q + 190) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
