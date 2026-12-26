import Mathlib

theorem Conjectures.MolsTen.ViterbiDpOptimalityCertificate : ∀ (n m : ℕ) (a : Fin m → ℝ) (w : ℕ → Fin m → Fin m → ℝ) (V : ℕ → Fin m → ℝ) (x : ℕ → Fin m), (∀ s, a s ≤ V 0 s) → (∀ k u v, V k u + w k u v ≤ V (k + 1) v) → a (x 0) + ∑ k ∈ Finset.range n, w k (x k) (x (k + 1)) ≤ V n (x n) := by
  intro n m a w V x ha hstep
  induction n with
  | zero => simpa using ha (x 0)
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := hstep n (x n) (x (n + 1))
    linarith [ih, h]
