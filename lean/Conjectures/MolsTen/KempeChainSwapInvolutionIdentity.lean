import Mathlib

theorem Conjectures.MolsTen.KempeChainSwapInvolutionIdentity : ∀ (n : ℕ) (x s : Fin n → ℝ) (a b : ℝ), (∀ i, (s i) ^ 2 = s i) → (∀ i, (x i + s i * (a + b - 2 * x i)) + s i * (a + b - 2 * (x i + s i * (a + b - 2 * x i))) = x i) ∧ ∑ i, (x i + s i * (a + b - 2 * x i)) = ∑ i, x i + (a + b) * ∑ i, s i - 2 * ∑ i, s i * x i := by
  intro n x s a b hs
  refine ⟨fun i => ?_, ?_⟩
  · linear_combination (-2 * (a + b - 2 * x i)) * hs i
  · calc ∑ i, (x i + s i * (a + b - 2 * x i))
        = ∑ i, (x i + ((a + b) * s i - 2 * (s i * x i))) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, x i + (a + b) * ∑ i, s i - 2 * ∑ i, s i * x i := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
          ring
