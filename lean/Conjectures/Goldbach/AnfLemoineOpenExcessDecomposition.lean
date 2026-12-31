import Mathlib

theorem Conjectures.Goldbach.AnfLemoineOpenExcessDecomposition : (∀ n p q : ℕ,
  3 ≤ n → p.Prime → q.Prime → 2 * n + 1 = p + 2 * q →
  ∃ u : ℕ, n = q + u ∧ p = 2 * u + 1 ∧ 1 ≤ u ∧ u < n ∧ q < n) := by
  intro n p q hn hp hq eq
  have lp := hp.two_le
  have lq := hq.two_le
  use n-q
  omega
