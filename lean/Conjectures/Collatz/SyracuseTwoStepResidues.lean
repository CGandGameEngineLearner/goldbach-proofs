import Mathlib

theorem Conjectures.Collatz.SyracuseTwoStepResidues : (∀ n : ℕ, Odd n → (n % 8 = 3 → Odd ((3 * n + 1) / 2) ∧ 4 ∣ 3 * ((3 * n + 1) / 2) + 1) ∧ (n % 8 = 7 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2))) := by
  intro n _
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 8 * q + 3 := ⟨n / 8, by omega⟩
    subst hq
    have hm : (3 * (8 * q + 3) + 1) / 2 = 12 * q + 5 := by omega
    rw [hm]
    exact ⟨⟨6 * q + 2, by ring⟩, ⟨9 * q + 4, by ring⟩⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 8 * q + 7 := ⟨n / 8, by omega⟩
    subst hq
    have hm : (3 * (8 * q + 7) + 1) / 2 = 12 * q + 11 := by omega
    rw [hm]
    refine ⟨⟨6 * q + 5, by ring⟩, ⟨9 * q + 8, by omega⟩⟩
