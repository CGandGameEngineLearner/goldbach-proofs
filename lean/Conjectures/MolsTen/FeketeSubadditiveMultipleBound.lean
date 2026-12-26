import Mathlib

theorem Conjectures.MolsTen.FeketeSubadditiveMultipleBound : ∀ (a : ℕ → ℝ), a 0 ≤ 0 → (∀ m n, a (m + n) ≤ a m + a n) → ∀ k n, a (k * n) ≤ (k : ℝ) * a n := by
  intro a ha0 hsub k n
  induction k with
  | zero => simpa using ha0
  | succ k ih =>
      have hsplit : (k + 1) * n = k * n + n := by ring
      calc a ((k + 1) * n) = a (k * n + n) := by rw [hsplit]
        _ ≤ a (k * n) + a n := hsub _ _
        _ ≤ (k : ℝ) * a n + a n := by linarith
        _ = ((k + 1 : ℕ) : ℝ) * a n := by
            push_cast
            ring
