import Mathlib

theorem Conjectures.MolsTen.PermanentRowSumProductBound : ∀ (n : ℕ) (a : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ a i j) → ∑ σ : Equiv.Perm (Fin n), ∏ i, a i (σ i) ≤ ∏ i, ∑ j, a i j := by
  intro n a ha
  calc ∑ σ : Equiv.Perm (Fin n), ∏ i, a i (σ i)
      = ∑ f ∈ Finset.univ.image
          (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n)),
          ∏ i, a i (f i) := by
        rw [Finset.sum_image]
        intro σ _ τ _ h
        exact Equiv.ext fun i => congrFun h i
    _ ≤ ∑ f : Fin n → Fin n, ∏ i, a i (f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun f _ _ => Finset.prod_nonneg fun i _ => ha i (f i)
    _ = ∏ i, ∑ j, a i j := (Fintype.prod_sum (fun i j => a i j)).symm
