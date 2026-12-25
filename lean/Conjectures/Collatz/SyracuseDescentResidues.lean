import Mathlib

theorem Conjectures.Collatz.SyracuseDescentResidues : (∀ n : ℕ, Odd n → 1 < n → (n % 16 = 1 → 4 ∣ 3 * n + 1 ∧ Odd ((3 * n + 1) / 4) ∧ 4 ∣ 3 * ((3 * n + 1) / 4) + 1 ∧ (3 * ((3 * n + 1) / 4) + 1) / 4 < n) ∧ (n % 16 = 9 → 4 ∣ 3 * n + 1 ∧ Odd ((3 * n + 1) / 4) ∧ Odd ((3 * ((3 * n + 1) / 4) + 1) / 2))) := by
  intro n _ hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 16 * q + 1 := ⟨n / 16, by omega⟩
    subst hq
    have hA : (3 * (16 * q + 1) + 1) / 4 = 12 * q + 1 := by omega
    rw [hA]
    refine ⟨⟨12 * q + 1, by ring⟩, ⟨6 * q, by ring⟩, ⟨9 * q + 1, by ring⟩, by omega⟩
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 16 * q + 9 := ⟨n / 16, by omega⟩
    subst hq
    have hA : (3 * (16 * q + 9) + 1) / 4 = 12 * q + 7 := by omega
    have hB : (3 * (12 * q + 7) + 1) / 2 = 18 * q + 11 := by omega
    rw [hA, hB]
    exact ⟨⟨12 * q + 7, by ring⟩, ⟨6 * q + 3, by ring⟩, ⟨9 * q + 5, by ring⟩⟩
