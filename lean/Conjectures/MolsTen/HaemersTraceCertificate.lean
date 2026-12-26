import Mathlib

theorem Conjectures.MolsTen.HaemersTraceCertificate : ∀ (n d : ℕ) (u w : Fin n → Fin d → ℝ), (∀ i, ∑ j, u i j * w i j = 1) → (∀ j, ∑ i, w i j * u i j = 1) → (∀ i k, i ≠ k → ∑ j, u i j * w k j = 0) → (∀ j l, j ≠ l → ∑ i, w i j * u i l = 0) → (n : ℝ) = (d : ℝ) ∧ ∑ i, ∑ k, ∑ j, u i j * w k j = (n : ℝ) ∧ ∑ j, ∑ l, ∑ i, w i j * u i l = (d : ℝ) := by
  intro n d u w hrow hcol hrowoff hcoloff
  have hsum : ∑ i, ∑ j, u i j * w i j = (n : ℝ) := by
    calc ∑ i, ∑ j, u i j * w i j = ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ => hrow i
      _ = (n : ℝ) := by simp
  have hsum2 : ∑ j, ∑ i, w i j * u i j = (d : ℝ) := by
    calc ∑ j, ∑ i, w i j * u i j = ∑ _j : Fin d, (1 : ℝ) :=
          Finset.sum_congr rfl fun j _ => hcol j
      _ = (d : ℝ) := by simp
  have heq : ∑ i, ∑ j, u i j * w i j = ∑ j, ∑ i, w i j * u i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨by rw [hsum, hsum2] at heq; exact heq, ?_, ?_⟩
  · calc ∑ i, ∑ k, ∑ j, u i j * w k j
        = ∑ i : Fin n, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_eq_single i]
          · exact hrow i
          · intro k _ hk
            exact hrowoff i k (Ne.symm hk)
          · intro hi
            exact absurd (Finset.mem_univ i) hi
      _ = (n : ℝ) := by simp
  · calc ∑ j, ∑ l, ∑ i, w i j * u i l
        = ∑ j : Fin d, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_eq_single j]
          · exact hcol j
          · intro l _ hl
            exact hcoloff j l (Ne.symm hl)
          · intro hj
            exact absurd (Finset.mem_univ j) hj
      _ = (d : ℝ) := by simp
