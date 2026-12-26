import Mathlib

theorem Conjectures.MolsTen.DobrushinInfluenceUniqueness : ∀ (n : ℕ) (C : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (rho : ℝ), 0 < n → (∀ i j, 0 ≤ C i j) → (∀ i, ∑ j, C i j ≤ rho) → rho < 1 → (∀ i, 0 ≤ d i) → (∀ i, d i ≤ ∑ j, C i j * d j) → ∀ i, d i = 0 := by
  intro n C d rho hn hC hrow hrho hd hcontract i
  obtain ⟨i1, _, hmax⟩ := Finset.exists_max_image Finset.univ d
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hM_nonneg : 0 ≤ d i1 := hd i1
  have hbound : ∑ j, C i1 j * d j ≤ rho * d i1 := by
    calc ∑ j, C i1 j * d j
        ≤ ∑ j, C i1 j * d i1 := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left
            (hmax j (Finset.mem_univ j)) (hC i1 j)
      _ = (∑ j, C i1 j) * d i1 := by rw [Finset.sum_mul]
      _ ≤ rho * d i1 :=
          mul_le_mul_of_nonneg_right (hrow i1) hM_nonneg
  have hM : d i1 = 0 := by
    by_contra hne
    have hpos : 0 < d i1 := lt_of_le_of_ne hM_nonneg (Ne.symm hne)
    have hlt : rho * d i1 < d i1 := by
      have h := mul_lt_mul_of_pos_right hrho hpos
      simpa using h
    linarith [hcontract i1, hbound, hlt]
  have hi_le : d i ≤ d i1 := hmax i (Finset.mem_univ i)
  linarith [hd i, hi_le, hM]
