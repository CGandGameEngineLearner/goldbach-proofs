import Mathlib

theorem Conjectures.Collatz.SyracuseNinetyFiveClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 95 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ 16 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 16 < n) ∧ (n % 256 = 223 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 8) ∧ n < (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 8)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 95 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 95) + 1) / 2 = 384 * q + 143 := by
      rw [show 3 * (256 * q + 95) + 1 = 2 * (384 * q + 143) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 143) + 1) / 2 = 576 * q + 215 := by
      rw [show 3 * (384 * q + 143) + 1 = 2 * (576 * q + 215) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 215) + 1) / 2 = 864 * q + 323 := by
      rw [show 3 * (576 * q + 215) + 1 = 2 * (864 * q + 323) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (864 * q + 323) + 1) / 2 = 1296 * q + 485 := by
      rw [show 3 * (864 * q + 323) + 1 = 2 * (1296 * q + 485) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨192 * q + 71, by ring⟩, ⟨288 * q + 107, by ring⟩, ⟨432 * q + 161, by ring⟩, ⟨648 * q + 242, by ring⟩, ⟨243 * q + 91, by ring⟩, ?_⟩
    rw [show 3 * (1296 * q + 485) + 1 = 16 * (243 * q + 91) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 223 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 223) + 1) / 2 = 384 * q + 335 := by
      rw [show 3 * (256 * q + 223) + 1 = 2 * (384 * q + 335) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 335) + 1) / 2 = 576 * q + 503 := by
      rw [show 3 * (384 * q + 335) + 1 = 2 * (576 * q + 503) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 503) + 1) / 2 = 864 * q + 755 := by
      rw [show 3 * (576 * q + 503) + 1 = 2 * (864 * q + 755) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (864 * q + 755) + 1) / 2 = 1296 * q + 1133 := by
      rw [show 3 * (864 * q + 755) + 1 = 2 * (1296 * q + 1133) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (1296 * q + 1133) + 1) / 8 = 486 * q + 425 := by
      rw [show 3 * (1296 * q + 1133) + 1 = 8 * (486 * q + 425) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨192 * q + 167, by ring⟩, ⟨288 * q + 251, by ring⟩, ⟨432 * q + 377, by ring⟩, ⟨648 * q + 566, by ring⟩, ⟨243 * q + 212, by ring⟩, by omega⟩
