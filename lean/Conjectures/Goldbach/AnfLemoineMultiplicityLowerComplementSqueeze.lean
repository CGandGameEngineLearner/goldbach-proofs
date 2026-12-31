import Mathlib

theorem Conjectures.Goldbach.AnfLemoineMultiplicityLowerComplementSqueeze : (∀ n0 n q : ℕ,
  3 ≤ n0 → n0 ≤ n → 2 ≤ q → q ≤ n → q.Prime → (2 * n + 1 - 2 * q).Prime →
  Odd (2 * n + 1 - 2 * q) ∧ (2 * n + 1 - 2 * q) + 4 ≤ 2 * n + 1 ∧ 2 * q + 2 ≤ 2 * n + 1 ∧ q + 1 ≤ n) := by
  intro n0 n q hn0 hn hq2 hqn hq hc
  have hc2 := hc.two_le
  exact ⟨⟨n - q, by omega⟩, by omega, by omega, by omega⟩
