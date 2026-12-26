import Mathlib

theorem Conjectures.MolsTen.ReservoirSamplingProductIdentity : ∀ (n : ℕ) (k : ℝ), 0 < k → ∏ i ∈ Finset.range n, (k + (i : ℝ)) / (k + (i : ℝ) + 1) = k / (k + (n : ℝ)) := by
  intro n k hk
  induction n with
  | zero => simp [ne_of_gt hk]
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hk1 : k + (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
      have hk2 : k + (n : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
      push_cast
      field_simp
      ring
