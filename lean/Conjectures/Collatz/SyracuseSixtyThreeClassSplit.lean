import Mathlib

theorem Conjectures.Collatz.SyracuseSixtyThreeClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 63 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ 8 ∣ 3 * ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1 ∧ n < (3 * ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 8) ∧ (n % 256 = 191 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) ∧ n < (3 * ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 63 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 63) + 1) / 2 = 384 * q + 95 := by
      rw [show 3 * (256 * q + 63) + 1 = 2 * (384 * q + 95) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 95) + 1) / 2 = 576 * q + 143 := by
      rw [show 3 * (384 * q + 95) + 1 = 2 * (576 * q + 143) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 143) + 1) / 2 = 864 * q + 215 := by
      rw [show 3 * (576 * q + 143) + 1 = 2 * (864 * q + 215) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (864 * q + 215) + 1) / 2 = 1296 * q + 323 := by
      rw [show 3 * (864 * q + 215) + 1 = 2 * (1296 * q + 323) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (1296 * q + 323) + 1) / 2 = 1944 * q + 485 := by
      rw [show 3 * (1296 * q + 323) + 1 = 2 * (1944 * q + 485) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    refine ⟨⟨192 * q + 47, by ring⟩, ⟨288 * q + 71, by ring⟩, ⟨432 * q + 107, by ring⟩, ⟨648 * q + 161, by ring⟩, ⟨972 * q + 242, by ring⟩, ⟨729 * q + 182, by ring⟩, ?_⟩
    rw [show 3 * (1944 * q + 485) + 1 = 8 * (729 * q + 182) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 191 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 191) + 1) / 2 = 384 * q + 287 := by
      rw [show 3 * (256 * q + 191) + 1 = 2 * (384 * q + 287) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 287) + 1) / 2 = 576 * q + 431 := by
      rw [show 3 * (384 * q + 287) + 1 = 2 * (576 * q + 431) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 431) + 1) / 2 = 864 * q + 647 := by
      rw [show 3 * (576 * q + 431) + 1 = 2 * (864 * q + 647) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (864 * q + 647) + 1) / 2 = 1296 * q + 971 := by
      rw [show 3 * (864 * q + 647) + 1 = 2 * (1296 * q + 971) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (1296 * q + 971) + 1) / 2 = 1944 * q + 1457 := by
      rw [show 3 * (1296 * q + 971) + 1 = 2 * (1944 * q + 1457) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hF : (3 * (1944 * q + 1457) + 1) / 4 = 1458 * q + 1093 := by
      rw [show 3 * (1944 * q + 1457) + 1 = 4 * (1458 * q + 1093) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE, hF]
    exact ⟨⟨192 * q + 143, by ring⟩, ⟨288 * q + 215, by ring⟩, ⟨432 * q + 323, by ring⟩, ⟨648 * q + 485, by ring⟩, ⟨972 * q + 728, by ring⟩, ⟨729 * q + 546, by ring⟩, by omega⟩
