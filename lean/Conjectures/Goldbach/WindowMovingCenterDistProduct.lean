import Mathlib

theorem Conjectures.Goldbach.WindowMovingCenterDistProduct : (∀ n p q : ℕ, Even n → Nat.Prime p → Nat.Prime q → p + q = n →
  (Nat.dist p q) ^ 4 ≤ n ^ 3 →
  4 * (p * q) ≤ n ^ 2 ∧ (n ^ 2 - 4 * (p * q)) ^ 2 ≤ n ^ 3 ∧
  Nat.dist p q ≤ n ∧ (Odd p ∧ Odd q ∨ p = 2 ∧ q = 2)) := by
  intro n p q hn hp hq hsum hdist
  have hident : n ^ 2 = 4 * (p * q) + (Nat.dist p q) ^ 2 := by
    rcases le_total p q with h | h
    · obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
      have hd : Nat.dist p (p + d) = d := by simp [Nat.dist]
      rw [hd]
      have hn' : n = 2 * p + d := by omega
      rw [hn']; ring
    · obtain ⟨d, rfl⟩ : ∃ d, p = q + d := ⟨p - q, by omega⟩
      have hd : Nat.dist (q + d) q = d := by simp [Nat.dist]
      rw [hd]
      have hn' : n = 2 * q + d := by omega
      rw [hn']; ring
  have h1 : 4 * (p * q) ≤ n ^ 2 := by omega
  have h2 : (n ^ 2 - 4 * (p * q)) ^ 2 ≤ n ^ 3 := by
    have he : n ^ 2 - 4 * (p * q) = (Nat.dist p q) ^ 2 := by omega
    rw [he, ← pow_mul]
    exact hdist
  have h3 : Nat.dist p q ≤ n := by
    rcases le_total p q with h | h <;> simp [Nat.dist] <;> omega
  have h4 : Odd p ∧ Odd q ∨ p = 2 ∧ q = 2 := by
    by_cases hp2 : p = 2
    · right
      refine ⟨hp2, ?_⟩
      obtain ⟨k, hk⟩ := hn
      have : Even q := ⟨k - 1, by omega⟩
      exact (hq.even_iff.mp this)
    · left
      have hpo : Odd p := hp.odd_of_ne_two hp2
      obtain ⟨a, ha⟩ := hpo
      obtain ⟨k, hk⟩ := hn
      exact ⟨⟨a, ha⟩, ⟨k - a - 1, by omega⟩⟩
  exact ⟨h1, h2, h3, h4⟩
