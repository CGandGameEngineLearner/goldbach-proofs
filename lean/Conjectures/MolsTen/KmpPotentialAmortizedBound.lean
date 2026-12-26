import Mathlib

theorem Conjectures.MolsTen.KmpPotentialAmortizedBound : ∀ (n : ℕ) (c Φ : ℕ → ℝ), (∀ i, c i + Φ (i + 1) - Φ i ≤ 1) → ∑ i ∈ Finset.range n, c i ≤ (n : ℝ) + Φ 0 - Φ n := by
  intro n c Φ h
  have hsum : ∑ i ∈ Finset.range n, (c i + Φ (i + 1) - Φ i)
      ≤ ∑ i ∈ Finset.range n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => h i
  have hsplit : ∑ i ∈ Finset.range n, (c i + Φ (i + 1) - Φ i)
      = ∑ i ∈ Finset.range n, c i + (Φ n - Φ 0) := by
    rw [Finset.sum_congr rfl (g := fun i => c i + (Φ (i + 1) - Φ i))
      (fun i _ => by ring), Finset.sum_add_distrib,
      Finset.sum_range_sub Φ n]
  rw [hsplit] at hsum
  simp [Finset.sum_const, Finset.card_range] at hsum
  linarith
