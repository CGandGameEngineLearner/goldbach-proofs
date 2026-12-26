import Mathlib

theorem Conjectures.MolsTen.UnionFindRankDoublingBound : ∀ (r a b : ℕ), 2 ^ r ≤ a → 2 ^ r ≤ b → 2 ^ (r + 1) ≤ a + b ∧ 2 ^ r ≤ a + b := by
  intro r a b ha hb
  have h : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
    rw [pow_succ]
    ring
  refine ⟨by omega, by omega⟩
