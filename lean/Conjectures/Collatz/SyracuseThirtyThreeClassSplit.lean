import Mathlib

theorem Conjectures.Collatz.SyracuseThirtyThreeClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 33 → Odd ((3 * (n) + 1) / 4) ∧ Odd ((3 * ((3 * (n) + 1) / 4) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) ∧ 8 ∣ 3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 8 < n) ∧ (n % 256 = 161 → Odd ((3 * (n) + 1) / 4) ∧ Odd ((3 * ((3 * (n) + 1) / 4) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 4) ∧ ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 4) + 1) / 2) + 1) / 4) < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 33 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 33) + 1) / 4 = 192 * q + 25 := by
      rw [show 3 * (256 * q + 33) + 1 = 4 * (192 * q + 25) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 25) + 1) / 4 = 144 * q + 19 := by
      rw [show 3 * (192 * q + 25) + 1 = 4 * (144 * q + 19) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 19) + 1) / 2 = 216 * q + 29 := by
      rw [show 3 * (144 * q + 19) + 1 = 2 * (216 * q + 29) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC]
    refine ⟨⟨96 * q + 12, by ring⟩, ⟨72 * q + 9, by ring⟩, ⟨108 * q + 14, by ring⟩, ⟨81 * q + 11, by ring⟩, ?_⟩
    rw [show 3 * (216 * q + 29) + 1 = 8 * (81 * q + 11) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 161 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 161) + 1) / 4 = 192 * q + 121 := by
      rw [show 3 * (256 * q + 161) + 1 = 4 * (192 * q + 121) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 121) + 1) / 4 = 144 * q + 91 := by
      rw [show 3 * (192 * q + 121) + 1 = 4 * (144 * q + 91) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 91) + 1) / 2 = 216 * q + 137 := by
      rw [show 3 * (144 * q + 91) + 1 = 2 * (216 * q + 137) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 137) + 1) / 4 = 162 * q + 103 := by
      rw [show 3 * (216 * q + 137) + 1 = 4 * (162 * q + 103) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    exact ⟨⟨96 * q + 60, by ring⟩, ⟨72 * q + 45, by ring⟩, ⟨108 * q + 68, by ring⟩, ⟨81 * q + 51, by ring⟩, by omega⟩
