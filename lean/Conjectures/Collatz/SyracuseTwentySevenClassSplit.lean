import Mathlib

theorem Conjectures.Collatz.SyracuseTwentySevenClassSplit : (∀ n : ℕ, Odd n → (n % 64 = 27 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) ∧ n < (3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) ∧ (n % 64 = 59 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) + 1 ∧ n < (3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 4)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 64 * q + 27 := ⟨n / 64, by omega⟩
    subst hq
    have hA : (3 * (64 * q + 27) + 1) / 2 = 96 * q + 41 := by
      rw [show 3 * (64 * q + 27) + 1 = 2 * (96 * q + 41) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (96 * q + 41) + 1) / 4 = 72 * q + 31 := by
      rw [show 3 * (96 * q + 41) + 1 = 4 * (72 * q + 31) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (72 * q + 31) + 1) / 2 = 108 * q + 47 := by
      rw [show 3 * (72 * q + 31) + 1 = 2 * (108 * q + 47) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (108 * q + 47) + 1) / 2 = 162 * q + 71 := by
      rw [show 3 * (108 * q + 47) + 1 = 2 * (162 * q + 71) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    exact ⟨⟨48 * q + 20, by ring⟩, ⟨36 * q + 15, by ring⟩,
      ⟨54 * q + 23, by ring⟩, ⟨81 * q + 35, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 64 * q + 59 := ⟨n / 64, by omega⟩
    subst hq
    have hA : (3 * (64 * q + 59) + 1) / 2 = 96 * q + 89 := by
      rw [show 3 * (64 * q + 59) + 1 = 2 * (96 * q + 89) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (96 * q + 89) + 1) / 4 = 72 * q + 67 := by
      rw [show 3 * (96 * q + 89) + 1 = 4 * (72 * q + 67) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (72 * q + 67) + 1) / 2 = 108 * q + 101 := by
      rw [show 3 * (72 * q + 67) + 1 = 2 * (108 * q + 101) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC]
    refine ⟨⟨48 * q + 44, by ring⟩, ⟨36 * q + 33, by ring⟩,
      ⟨54 * q + 50, by ring⟩, ⟨81 * q + 76, by ring⟩, ?_⟩
    rw [show 3 * (108 * q + 101) + 1 = 4 * (81 * q + 76) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
