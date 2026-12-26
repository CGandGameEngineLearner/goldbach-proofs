import Mathlib

theorem Conjectures.MolsTen.GrahamListSchedulingBound : ∀ (m n : ℕ) (load : Fin m → ℝ) (job : Fin n → ℝ) (C L p : ℝ), ∑ i, load i = ∑ i, job i → (∀ i, load i ≤ C) → C = L + p → L ≤ (∑ i, job i) / (m : ℝ) → ∑ i, job i ≤ (m : ℝ) * C ∧ C ≤ (∑ i, job i) / (m : ℝ) + p := by
  intro m n load job C L p hsum hload hC hL
  constructor
  · calc ∑ i, job i = ∑ i, load i := hsum.symm
      _ ≤ ∑ _i : Fin m, C := Finset.sum_le_sum fun i _ => hload i
      _ = (m : ℝ) * C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  · linarith
