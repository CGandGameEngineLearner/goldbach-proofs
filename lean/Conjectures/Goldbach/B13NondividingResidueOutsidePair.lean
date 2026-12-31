import Mathlib

theorem Conjectures.Goldbach.B13NondividingResidueOutsidePair : (∀ n b r u v c E : ℕ, 1 ≤ b → 0 < r → r < b → b + r ≤ n → 1 ≤ u → 1 ≤ v → c ^ 2 < u * v → Nat.gcd u v ≤ c → (E < u ∨ E < v) → 1 ≤ r ∧ r + 1 ≤ b ∧ b < n ∧ r < n ∧ E + 1 < u + v ∧ (E < u ∨ E < v) ∧ c ^ 2 < u * v ∧ Nat.gcd u v ≤ c) := by
  intros; omega
