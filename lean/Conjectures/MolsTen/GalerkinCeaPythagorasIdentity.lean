import Mathlib

theorem Conjectures.MolsTen.GalerkinCeaPythagorasIdentity : ∀ (n : ℕ) (u uh v : Fin n → ℝ), ∑ i, (u i - uh i) * (uh i - v i) = 0 → ∑ i, (u i - v i) ^ 2 = ∑ i, (u i - uh i) ^ 2 + ∑ i, (uh i - v i) ^ 2 ∧ ∑ i, (u i - uh i) ^ 2 ≤ ∑ i, (u i - v i) ^ 2 := by
  intro n u uh v horth
  have hid : ∑ i, (u i - v i) ^ 2
      = ∑ i, (u i - uh i) ^ 2 + ∑ i, (uh i - v i) ^ 2 := by
    calc ∑ i, (u i - v i) ^ 2
        = ∑ i, (((u i - uh i) ^ 2 + (uh i - v i) ^ 2)
            + 2 * ((u i - uh i) * (uh i - v i))) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, (u i - uh i) ^ 2 + ∑ i, (uh i - v i) ^ 2)
            + 2 * ∑ i, (u i - uh i) * (uh i - v i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum]
      _ = ∑ i, (u i - uh i) ^ 2 + ∑ i, (uh i - v i) ^ 2 := by
          rw [horth, mul_zero, add_zero]
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ ∑ i, (uh i - v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith
