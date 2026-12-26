import Mathlib

theorem Conjectures.Collatz.SyracuseOneHundredFifteenClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 115 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 8) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 4) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 4) + 1 ∧ (3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 4) + 1) / 4 < n) ∧ (n % 256 = 243 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 8) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 4) + 1) / 2) ∧ ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 4) + 1) / 2) < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 115 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 115) + 1) / 2 = 384 * q + 173 := by
      rw [show 3 * (256 * q + 115) + 1 = 2 * (384 * q + 173) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 173) + 1) / 8 = 144 * q + 65 := by
      rw [show 3 * (384 * q + 173) + 1 = 8 * (144 * q + 65) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 65) + 1) / 4 = 108 * q + 49 := by
      rw [show 3 * (144 * q + 65) + 1 = 4 * (108 * q + 49) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC]
    refine ⟨⟨192 * q + 86, by ring⟩, ⟨72 * q + 32, by ring⟩, ⟨54 * q + 24, by ring⟩, ⟨81 * q + 37, by ring⟩, ?_⟩
    rw [show 3 * (108 * q + 49) + 1 = 4 * (81 * q + 37) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 243 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 243) + 1) / 2 = 384 * q + 365 := by
      rw [show 3 * (256 * q + 243) + 1 = 2 * (384 * q + 365) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 365) + 1) / 8 = 144 * q + 137 := by
      rw [show 3 * (384 * q + 365) + 1 = 8 * (144 * q + 137) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 137) + 1) / 4 = 108 * q + 103 := by
      rw [show 3 * (144 * q + 137) + 1 = 4 * (108 * q + 103) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (108 * q + 103) + 1) / 2 = 162 * q + 155 := by
      rw [show 3 * (108 * q + 103) + 1 = 2 * (162 * q + 155) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    exact ⟨⟨192 * q + 182, by ring⟩, ⟨72 * q + 68, by ring⟩, ⟨54 * q + 51, by ring⟩, ⟨81 * q + 77, by ring⟩, by omega⟩
