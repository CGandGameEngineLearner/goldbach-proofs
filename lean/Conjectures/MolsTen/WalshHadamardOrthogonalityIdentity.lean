import Mathlib

theorem Conjectures.MolsTen.WalshHadamardOrthogonalityIdentity : ∀ (n : ℕ) (s t : Fin n → ℝ), (∀ i, (s i) ^ 2 = 1) → (∀ i, (t i) ^ 2 = 1) → ∑ i, s i * t i = 0 → ∑ i, (s i + t i) ^ 2 = 2 * (n : ℝ) ∧ ∑ i, (s i - t i) ^ 2 = 2 * (n : ℝ) := by
  intro n s t hs ht horth
  constructor
  · calc ∑ i, (s i + t i) ^ 2 = ∑ i, (2 + 2 * (s i * t i)) :=
          Finset.sum_congr rfl fun i _ => by
            linear_combination hs i + ht i
      _ = 2 * (n : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, horth,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  · calc ∑ i, (s i - t i) ^ 2 = ∑ i, (2 - 2 * (s i * t i)) :=
          Finset.sum_congr rfl fun i _ => by
            linear_combination hs i + ht i
      _ = 2 * (n : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, horth,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
