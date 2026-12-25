import Mathlib

theorem Conjectures.Collatz.SyracuseFourStepResidues : (∀ n : ℕ, Odd n → (n % 32 = 31 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ n < (3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 2) ∧ (n % 32 = 15 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1)) := by
  intro n _hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 32 * q + 31 := ⟨n / 32, by omega⟩
    subst hq
    have hA : (3 * (32 * q + 31) + 1) / 2 = 48 * q + 47 := by omega
    have hB : (3 * (48 * q + 47) + 1) / 2 = 72 * q + 71 := by omega
    have hC : (3 * (72 * q + 71) + 1) / 2 = 108 * q + 107 := by omega
    have hD : (3 * (108 * q + 107) + 1) / 2 = 162 * q + 161 := by omega
    rw [hA, hB, hC, hD]
    exact ⟨⟨24 * q + 23, by ring⟩, ⟨36 * q + 35, by ring⟩,
      ⟨54 * q + 53, by ring⟩, ⟨81 * q + 80, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 32 * q + 15 := ⟨n / 32, by omega⟩
    subst hq
    have hA : (3 * (32 * q + 15) + 1) / 2 = 48 * q + 23 := by omega
    have hB : (3 * (48 * q + 23) + 1) / 2 = 72 * q + 35 := by omega
    have hC : (3 * (72 * q + 35) + 1) / 2 = 108 * q + 53 := by omega
    rw [hA, hB, hC]
    exact ⟨⟨24 * q + 11, by ring⟩, ⟨36 * q + 17, by ring⟩,
      ⟨54 * q + 26, by ring⟩, ⟨81 * q + 40, by ring⟩⟩
