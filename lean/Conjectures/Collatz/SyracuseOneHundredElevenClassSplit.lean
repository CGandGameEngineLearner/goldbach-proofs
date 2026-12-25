import Mathlib

theorem Conjectures.Collatz.SyracuseOneHundredElevenClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 111 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 2) + 1 ∧ n < (3 * ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 4) ∧ (n % 256 = 239 → Odd ((3 * (n) + 1) / 2) ∧ Odd ((3 * ((3 * (n) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2) ∧ n < (3 * ((3 * ((3 * ((3 * ((3 * ((3 * (n) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) + 1) / 2) + 1) / 2)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 111 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 111) + 1) / 2 = 384 * q + 167 := by
      rw [show 3 * (256 * q + 111) + 1 = 2 * (384 * q + 167) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 167) + 1) / 2 = 576 * q + 251 := by
      rw [show 3 * (384 * q + 167) + 1 = 2 * (576 * q + 251) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 251) + 1) / 2 = 864 * q + 377 := by
      rw [show 3 * (576 * q + 251) + 1 = 2 * (864 * q + 377) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (864 * q + 377) + 1) / 4 = 648 * q + 283 := by
      rw [show 3 * (864 * q + 377) + 1 = 4 * (648 * q + 283) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (648 * q + 283) + 1) / 2 = 972 * q + 425 := by
      rw [show 3 * (648 * q + 283) + 1 = 2 * (972 * q + 425) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    refine ⟨⟨192 * q + 83, by ring⟩, ⟨288 * q + 125, by ring⟩, ⟨432 * q + 188, by ring⟩, ⟨324 * q + 141, by ring⟩, ⟨486 * q + 212, by ring⟩, ⟨729 * q + 319, by ring⟩, ?_⟩
    rw [show 3 * (972 * q + 425) + 1 = 4 * (729 * q + 319) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 239 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 239) + 1) / 2 = 384 * q + 359 := by
      rw [show 3 * (256 * q + 239) + 1 = 2 * (384 * q + 359) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (384 * q + 359) + 1) / 2 = 576 * q + 539 := by
      rw [show 3 * (384 * q + 359) + 1 = 2 * (576 * q + 539) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (576 * q + 539) + 1) / 2 = 864 * q + 809 := by
      rw [show 3 * (576 * q + 539) + 1 = 2 * (864 * q + 809) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (864 * q + 809) + 1) / 4 = 648 * q + 607 := by
      rw [show 3 * (864 * q + 809) + 1 = 4 * (648 * q + 607) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (648 * q + 607) + 1) / 2 = 972 * q + 911 := by
      rw [show 3 * (648 * q + 607) + 1 = 2 * (972 * q + 911) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    have hZ : (3 * (972 * q + 911) + 1) / 2 = 1458 * q + 1367 := by
      rw [show 3 * (972 * q + 911) + 1 = 2 * (1458 * q + 1367) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hZ]
    exact ⟨⟨192 * q + 179, by ring⟩, ⟨288 * q + 269, by ring⟩, ⟨432 * q + 404, by ring⟩, ⟨324 * q + 303, by ring⟩, ⟨486 * q + 455, by ring⟩, ⟨729 * q + 683, by ring⟩, by omega⟩
