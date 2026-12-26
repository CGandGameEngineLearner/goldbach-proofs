import Mathlib

theorem Conjectures.Collatz.SyracuseOneHundredTwentyThreeClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 123 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 4) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 4) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 4) + 1) / 4 < n) ∧ (n % 256 = 251 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 4) + 1) / 2) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 4) + 1) / 2))) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 123 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 123) + 1) / 2 = 384 * q + 185 := by
      rw [show 3 * (256 * q + 123) + 1 = 2 * (384 * q + 185) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 185) + 1) / 4 = 288 * q + 139 := by
      rw [show 3 * (384 * q + 185) + 1 = 4 * (288 * q + 139) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 139) + 1) / 2 = 432 * q + 209 := by
      rw [show 3 * (288 * q + 139) + 1 = 2 * (432 * q + 209) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 209) + 1) / 4 = 324 * q + 157 := by
      rw [show 3 * (432 * q + 209) + 1 = 4 * (324 * q + 157) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨192 * q + 92, by ring⟩, ⟨144 * q + 69, by ring⟩, ⟨216 * q + 104, by ring⟩, ⟨162 * q + 78, by ring⟩, ⟨243 * q + 118, by ring⟩, ?_⟩
    rw [show 3 * (324 * q + 157) + 1 = 4 * (243 * q + 118) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 251 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 251) + 1) / 2 = 384 * q + 377 := by
      rw [show 3 * (256 * q + 251) + 1 = 2 * (384 * q + 377) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 377) + 1) / 4 = 288 * q + 283 := by
      rw [show 3 * (384 * q + 377) + 1 = 4 * (288 * q + 283) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 283) + 1) / 2 = 432 * q + 425 := by
      rw [show 3 * (288 * q + 283) + 1 = 2 * (432 * q + 425) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 425) + 1) / 4 = 324 * q + 319 := by
      rw [show 3 * (432 * q + 425) + 1 = 4 * (324 * q + 319) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (324 * q + 319) + 1) / 2 = 486 * q + 479 := by
      rw [show 3 * (324 * q + 319) + 1 = 2 * (486 * q + 479) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨192 * q + 188, by ring⟩, ⟨144 * q + 141, by ring⟩, ⟨216 * q + 212, by ring⟩, ⟨162 * q + 159, by ring⟩, ⟨243 * q + 239, by ring⟩, by omega⟩
