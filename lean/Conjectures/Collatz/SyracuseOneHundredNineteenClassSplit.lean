import Mathlib

theorem Conjectures.Collatz.SyracuseOneHundredNineteenClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 119 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) ∧ 8 ∣ 3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) + 1 ∧ (3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 8 < n) ∧ (n % 256 = 247 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 4) ∧ ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 8) + 1) / 4) < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 119 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 119) + 1) / 2 = 384 * q + 179 := by
      rw [show 3 * (256 * q + 119) + 1 = 2 * (384 * q + 179) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 179) + 1) / 2 = 576 * q + 269 := by
      rw [show 3 * (384 * q + 179) + 1 = 2 * (576 * q + 269) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 269) + 1) / 8 = 216 * q + 101 := by
      rw [show 3 * (576 * q + 269) + 1 = 8 * (216 * q + 101) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC]
    refine ⟨⟨192 * q + 89, by ring⟩, ⟨288 * q + 134, by ring⟩, ⟨108 * q + 50, by ring⟩, ⟨81 * q + 38, by ring⟩, ?_⟩
    rw [show 3 * (216 * q + 101) + 1 = 8 * (81 * q + 38) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 247 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 247) + 1) / 2 = 384 * q + 371 := by
      rw [show 3 * (256 * q + 247) + 1 = 2 * (384 * q + 371) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 371) + 1) / 2 = 576 * q + 557 := by
      rw [show 3 * (384 * q + 371) + 1 = 2 * (576 * q + 557) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 557) + 1) / 8 = 216 * q + 209 := by
      rw [show 3 * (576 * q + 557) + 1 = 8 * (216 * q + 209) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 209) + 1) / 4 = 162 * q + 157 := by
      rw [show 3 * (216 * q + 209) + 1 = 4 * (162 * q + 157) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    exact ⟨⟨192 * q + 185, by ring⟩, ⟨288 * q + 278, by ring⟩, ⟨108 * q + 104, by ring⟩, ⟨81 * q + 78, by ring⟩, by omega⟩
