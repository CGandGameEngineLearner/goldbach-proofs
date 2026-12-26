import Mathlib

theorem Conjectures.MolsTen.FairDivisionEnvyFreeBound : ∀ (n : ℕ) (v : Fin n → Fin n → ℝ), (∀ i, ∑ j, v i j = 1) → (∀ i j, v i j ≤ v i i) → ∀ i, 1 ≤ (n : ℝ) * v i i := by
  intro n v hsum henvy i
  calc (1 : ℝ) = ∑ j, v i j := (hsum i).symm
    _ ≤ ∑ _j : Fin n, v i i :=
        Finset.sum_le_sum fun j _ => henvy i j
    _ = (n : ℝ) * v i i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
