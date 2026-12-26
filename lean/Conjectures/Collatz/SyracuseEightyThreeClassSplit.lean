import Mathlib

theorem Conjectures.Collatz.SyracuseEightyThreeClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 83 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 8) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 2) + 1) / 2) + 1) / 2) ∧ n < ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 2) + 1) / 2) + 1) / 2)) ∧ (n % 256 = 211 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 8) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 2) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 8) + 1) / 2) + 1) / 2) + 1) / 4 < n)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 83 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 83) + 1) / 2 = 384 * q + 125 := by
      rw [show 3 * (256 * q + 83) + 1 = 2 * (384 * q + 125) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 125) + 1) / 8 = 144 * q + 47 := by
      rw [show 3 * (384 * q + 125) + 1 = 8 * (144 * q + 47) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 47) + 1) / 2 = 216 * q + 71 := by
      rw [show 3 * (144 * q + 47) + 1 = 2 * (216 * q + 71) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 71) + 1) / 2 = 324 * q + 107 := by
      rw [show 3 * (216 * q + 71) + 1 = 2 * (324 * q + 107) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (324 * q + 107) + 1) / 2 = 486 * q + 161 := by
      rw [show 3 * (324 * q + 107) + 1 = 2 * (486 * q + 161) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨192 * q + 62, by ring⟩, ⟨72 * q + 23, by ring⟩, ⟨108 * q + 35, by ring⟩, ⟨162 * q + 53, by ring⟩, ⟨243 * q + 80, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 211 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 211) + 1) / 2 = 384 * q + 317 := by
      rw [show 3 * (256 * q + 211) + 1 = 2 * (384 * q + 317) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 317) + 1) / 8 = 144 * q + 119 := by
      rw [show 3 * (384 * q + 317) + 1 = 8 * (144 * q + 119) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (144 * q + 119) + 1) / 2 = 216 * q + 179 := by
      rw [show 3 * (144 * q + 119) + 1 = 2 * (216 * q + 179) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (216 * q + 179) + 1) / 2 = 324 * q + 269 := by
      rw [show 3 * (216 * q + 179) + 1 = 2 * (324 * q + 269) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨192 * q + 158, by ring⟩, ⟨72 * q + 59, by ring⟩, ⟨108 * q + 89, by ring⟩, ⟨162 * q + 134, by ring⟩, ⟨243 * q + 202, by ring⟩, ?_⟩
    rw [show 3 * (324 * q + 269) + 1 = 4 * (243 * q + 202) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
