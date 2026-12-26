import Mathlib

theorem Conjectures.Collatz.SyracuseOneHundredSevenClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 107 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 4) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 4) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 4 < n) ∧ (n % 256 = 235 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 2) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 2))) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 107 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 107) + 1) / 2 = 384 * q + 161 := by
      rw [show 3 * (256 * q + 107) + 1 = 2 * (384 * q + 161) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 161) + 1) / 4 = 288 * q + 121 := by
      rw [show 3 * (384 * q + 161) + 1 = 4 * (288 * q + 121) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 121) + 1) / 4 = 216 * q + 91 := by
      rw [show 3 * (288 * q + 121) + 1 = 4 * (216 * q + 91) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 91) + 1) / 2 = 324 * q + 137 := by
      rw [show 3 * (216 * q + 91) + 1 = 2 * (324 * q + 137) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨192 * q + 80, by ring⟩, ⟨144 * q + 60, by ring⟩, ⟨108 * q + 45, by ring⟩, ⟨162 * q + 68, by ring⟩, ⟨243 * q + 103, by ring⟩, ?_⟩
    rw [show 3 * (324 * q + 137) + 1 = 4 * (243 * q + 103) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 235 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 235) + 1) / 2 = 384 * q + 353 := by
      rw [show 3 * (256 * q + 235) + 1 = 2 * (384 * q + 353) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 353) + 1) / 4 = 288 * q + 265 := by
      rw [show 3 * (384 * q + 353) + 1 = 4 * (288 * q + 265) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 265) + 1) / 4 = 216 * q + 199 := by
      rw [show 3 * (288 * q + 265) + 1 = 4 * (216 * q + 199) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 199) + 1) / 2 = 324 * q + 299 := by
      rw [show 3 * (216 * q + 199) + 1 = 2 * (324 * q + 299) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (324 * q + 299) + 1) / 2 = 486 * q + 449 := by
      rw [show 3 * (324 * q + 299) + 1 = 2 * (486 * q + 449) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨192 * q + 176, by ring⟩, ⟨144 * q + 132, by ring⟩, ⟨108 * q + 99, by ring⟩, ⟨162 * q + 149, by ring⟩, ⟨243 * q + 224, by ring⟩, by omega⟩
