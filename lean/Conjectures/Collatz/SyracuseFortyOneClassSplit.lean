import Mathlib

theorem Conjectures.Collatz.SyracuseFortyOneClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 41 → Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1 ∧ n < (3 * ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 4) ∧ (n % 256 = 169 → Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ n < (3 * ((3 * ((3 * ((3 * ((3 * ((3 * n + 1) / 4) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 41 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 41) + 1) / 4 = 192 * q + 31 := by
      rw [show 3 * (256 * q + 41) + 1 = 4 * (192 * q + 31) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 31) + 1) / 2 = 288 * q + 47 := by
      rw [show 3 * (192 * q + 31) + 1 = 2 * (288 * q + 47) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 47) + 1) / 2 = 432 * q + 71 := by
      rw [show 3 * (288 * q + 47) + 1 = 2 * (432 * q + 71) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 71) + 1) / 2 = 648 * q + 107 := by
      rw [show 3 * (432 * q + 71) + 1 = 2 * (648 * q + 107) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (648 * q + 107) + 1) / 2 = 972 * q + 161 := by
      rw [show 3 * (648 * q + 107) + 1 = 2 * (972 * q + 161) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE]
    refine ⟨⟨96 * q + 15, by ring⟩, ⟨144 * q + 23, by ring⟩, ⟨216 * q + 35, by ring⟩, ⟨324 * q + 53, by ring⟩, ⟨486 * q + 80, by ring⟩, ⟨729 * q + 121, by ring⟩, ?_⟩
    rw [show 3 * (972 * q + 161) + 1 = 4 * (729 * q + 121) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
    omega
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 169 := ⟨n / 256, by omega⟩
    subst hq
    have hA : (3 * (256 * q + 169) + 1) / 4 = 192 * q + 127 := by
      rw [show 3 * (256 * q + 169) + 1 = 4 * (192 * q + 127) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hB : (3 * (192 * q + 127) + 1) / 2 = 288 * q + 191 := by
      rw [show 3 * (192 * q + 127) + 1 = 2 * (288 * q + 191) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hC : (3 * (288 * q + 191) + 1) / 2 = 432 * q + 287 := by
      rw [show 3 * (288 * q + 191) + 1 = 2 * (432 * q + 287) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hD : (3 * (432 * q + 287) + 1) / 2 = 648 * q + 431 := by
      rw [show 3 * (432 * q + 287) + 1 = 2 * (648 * q + 431) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hE : (3 * (648 * q + 431) + 1) / 2 = 972 * q + 647 := by
      rw [show 3 * (648 * q + 431) + 1 = 2 * (972 * q + 647) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hF : (3 * (972 * q + 647) + 1) / 2 = 1458 * q + 971 := by
      rw [show 3 * (972 * q + 647) + 1 = 2 * (1458 * q + 971) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hA, hB, hC, hD, hE, hF]
    exact ⟨⟨96 * q + 63, by ring⟩, ⟨144 * q + 95, by ring⟩, ⟨216 * q + 143, by ring⟩, ⟨324 * q + 215, by ring⟩, ⟨486 * q + 323, by ring⟩, ⟨729 * q + 485, by ring⟩, by omega⟩
