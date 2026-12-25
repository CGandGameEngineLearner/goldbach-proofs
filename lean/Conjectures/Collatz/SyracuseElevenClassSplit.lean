import Mathlib

theorem Conjectures.Collatz.SyracuseElevenClassSplit : (∀ n : ℕ, Odd n → (n % 128 = 11 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 8) ∧ ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 8) < n) ∧ (n % 128 = 75 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 4) ∧ 16 ∣ 3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1 ∧ (3 * ((3 * ((3 * n + 1) / 2) + 1) / 4) + 1) / 16 < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 11 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 11) + 1) / 2 = 192 * q + 17 := by
      rw [show 3 * (128 * q + 11) + 1 = 2 * (192 * q + 17) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 17) + 1) / 4 = 144 * q + 13 := by
      rw [show 3 * (192 * q + 17) + 1 = 4 * (144 * q + 13) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 13) + 1) / 8 = 54 * q + 5 := by
      rw [show 3 * (144 * q + 13) + 1 = 8 * (54 * q + 5) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC]
    exact ⟨⟨96 * q + 8, by ring⟩, ⟨72 * q + 6, by ring⟩,
      ⟨27 * q + 2, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 75 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 75) + 1) / 2 = 192 * q + 113 := by
      rw [show 3 * (128 * q + 75) + 1 = 2 * (192 * q + 113) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 113) + 1) / 4 = 144 * q + 85 := by
      rw [show 3 * (192 * q + 113) + 1 = 4 * (144 * q + 85) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB]
    refine ⟨⟨96 * q + 56, by ring⟩, ⟨72 * q + 42, by ring⟩,
      ⟨27 * q + 16, by ring⟩, ?_⟩
    rw [show 3 * (144 * q + 85) + 1 = 16 * (27 * q + 16) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
