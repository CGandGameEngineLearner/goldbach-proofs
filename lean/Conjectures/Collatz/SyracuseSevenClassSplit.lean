import Mathlib

theorem Conjectures.Collatz.SyracuseSevenClassSplit : (∀ n : ℕ, Odd n → (n % 32 = 7 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1 ∧ ¬ 8 ∣ 3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) ∧ (n % 32 = 23 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ 8 ∣ 3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 8 < n)) := by
  intro n hn
  obtain ⟨k, rfl⟩ := hn
  constructor
  · intro h
    have hex : ∃ q, 2 * k + 1 = 32 * q + 7 := by
      refine ⟨(2 * k + 1) / 32, ?_⟩
      have h' := Nat.mod_add_div (2 * k + 1) 32
      rw [h] at h'
      omega
    obtain ⟨q, hq⟩ := hex
    have hk : k = 16 * q + 3 := by omega
    rw [hk]
    have hA : (3 * (2 * (16 * q + 3) + 1) + 1) / 2 = 48 * q + 11 := by omega
    have hB : (3 * (48 * q + 11) + 1) / 2 = 72 * q + 17 := by omega
    rw [hA, hB]
    refine ⟨⟨24 * q + 5, by omega⟩, ⟨36 * q + 8, by omega⟩, ?_, ?_⟩
    · refine ⟨54 * q + 13, ?_⟩
      omega
    · intro h8
      rcases h8 with ⟨t, ht⟩
      omega
  · intro h
    have hex : ∃ q, 2 * k + 1 = 32 * q + 23 := by
      refine ⟨(2 * k + 1) / 32, ?_⟩
      have h' := Nat.mod_add_div (2 * k + 1) 32
      rw [h] at h'
      omega
    obtain ⟨q, hq⟩ := hex
    have hk : k = 16 * q + 11 := by omega
    rw [hk]
    have hA : (3 * (2 * (16 * q + 11) + 1) + 1) / 2 = 48 * q + 35 := by omega
    have hB : (3 * (48 * q + 35) + 1) / 2 = 72 * q + 53 := by omega
    rw [hA, hB]
    refine ⟨⟨24 * q + 17, by omega⟩, ⟨36 * q + 26, by omega⟩, ?_, ?_⟩
    · refine ⟨27 * q + 20, ?_⟩
      omega
    · have hdiv : (3 * (72 * q + 53) + 1) / 8 = 27 * q + 20 := by omega
      rw [hdiv]
      omega
