import Mathlib

theorem Conjectures.Collatz.SyracuseNineClassSplit : (∀ n : ℕ, Odd n → (n % 128 = 9 → Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 4) ∧ n < ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 4)) ∧ (n % 128 = 73 → Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) ∧ 8 ∣ 3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 8 < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 9 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 9) + 1) / 4 = 96 * q + 7 := by
      rw [show 3 * (128 * q + 9) + 1 = 4 * (96 * q + 7) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (96 * q + 7) + 1) / 2 = 144 * q + 11 := by
      rw [show 3 * (96 * q + 7) + 1 = 2 * (144 * q + 11) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 11) + 1) / 2 = 216 * q + 17 := by
      rw [show 3 * (144 * q + 11) + 1 = 2 * (216 * q + 17) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 17) + 1) / 4 = 162 * q + 13 := by
      rw [show 3 * (216 * q + 17) + 1 = 4 * (162 * q + 13) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    exact ⟨⟨48 * q + 3, by ring⟩, ⟨72 * q + 5, by ring⟩,
      ⟨108 * q + 8, by ring⟩, ⟨81 * q + 6, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 73 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 73) + 1) / 4 = 96 * q + 55 := by
      rw [show 3 * (128 * q + 73) + 1 = 4 * (96 * q + 55) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (96 * q + 55) + 1) / 2 = 144 * q + 83 := by
      rw [show 3 * (96 * q + 55) + 1 = 2 * (144 * q + 83) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 83) + 1) / 2 = 216 * q + 125 := by
      rw [show 3 * (144 * q + 83) + 1 = 2 * (216 * q + 125) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC]
    refine ⟨⟨48 * q + 27, by ring⟩, ⟨72 * q + 41, by ring⟩,
      ⟨108 * q + 62, by ring⟩, ⟨81 * q + 47, by ring⟩, ?_⟩
    rw [show 3 * (216 * q + 125) + 1 = 8 * (81 * q + 47) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
