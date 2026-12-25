import Mathlib

theorem Conjectures.Collatz.SyracuseFiveStepSplit : (∀ n : ℕ, Odd n → (n % 128 = 127 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ n < (3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ (n % 128 = 31 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1 ∧ ¬ 8 ∣ 3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 127 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 127) + 1) / 2 = 192 * q + 191 := by
      rw [show 3 * (128 * q + 127) + 1 = 2 * (192 * q + 191) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 191) + 1) / 2 = 288 * q + 287 := by
      rw [show 3 * (192 * q + 191) + 1 = 2 * (288 * q + 287) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 287) + 1) / 2 = 432 * q + 431 := by
      rw [show 3 * (288 * q + 287) + 1 = 2 * (432 * q + 431) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 431) + 1) / 2 = 648 * q + 647 := by
      rw [show 3 * (432 * q + 431) + 1 = 2 * (648 * q + 647) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (648 * q + 647) + 1) / 2 = 972 * q + 971 := by
      rw [show 3 * (648 * q + 647) + 1 = 2 * (972 * q + 971) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    exact ⟨⟨96 * q + 95, by ring⟩, ⟨144 * q + 143, by ring⟩,
      ⟨216 * q + 215, by ring⟩, ⟨324 * q + 323, by ring⟩,
      ⟨486 * q + 485, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 31 := ⟨n / 128, by omega⟩
    subst hq
    have hA : (3 * (128 * q + 31) + 1) / 2 = 192 * q + 47 := by
      rw [show 3 * (128 * q + 31) + 1 = 2 * (192 * q + 47) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 47) + 1) / 2 = 288 * q + 71 := by
      rw [show 3 * (192 * q + 47) + 1 = 2 * (288 * q + 71) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 71) + 1) / 2 = 432 * q + 107 := by
      rw [show 3 * (288 * q + 71) + 1 = 2 * (432 * q + 107) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 107) + 1) / 2 = 648 * q + 161 := by
      rw [show 3 * (432 * q + 107) + 1 = 2 * (648 * q + 161) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD]
    refine ⟨⟨96 * q + 23, by ring⟩, ⟨144 * q + 35, by ring⟩,
      ⟨216 * q + 53, by ring⟩, ⟨324 * q + 80, by ring⟩,
      ⟨486 * q + 121, by ring⟩, ?_⟩
    intro hdvd
    obtain ⟨s, hs⟩ := hdvd
    omega
