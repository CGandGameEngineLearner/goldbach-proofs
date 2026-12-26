import Mathlib

theorem Conjectures.MolsTen.ShapleyEfficiencyAveragingIdentity : ∀ (m n : ℕ) (v : Fin m → ℕ → ℝ) (A B : ℝ), (∀ k, v k 0 = A) → (∀ k, v k n = B) → ∑ k, ∑ i ∈ Finset.range n, (v k (i + 1) - v k i) = (m : ℝ) * (B - A) := by
  intro m n v A B hA hB
  calc ∑ k, ∑ i ∈ Finset.range n, (v k (i + 1) - v k i)
      = ∑ _k : Fin m, (B - A) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_range_sub (fun i => v k i) n, hB k, hA k]
    _ = (m : ℝ) * (B - A) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
