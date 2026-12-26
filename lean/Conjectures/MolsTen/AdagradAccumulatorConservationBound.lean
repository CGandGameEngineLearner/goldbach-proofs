import Mathlib

theorem Conjectures.MolsTen.AdagradAccumulatorConservationBound : (∀ (n : ℕ) (g G : ℕ → ℝ), (∀ i, G (i + 1) = G i + (g i) ^ 2) → G n = G 0 + ∑ i ∈ Finset.range n, (g i) ^ 2 ∧ G 0 ≤ G n ∧ ∀ i ∈ Finset.range n, (g i) ^ 2 ≤ G n - G 0) := by
  intro n g G h
  have s : G n = G 0 + ∑ i ∈ Finset.range n, (g i) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [h, Finset.sum_range_succ, ih, add_assoc]
  rw [s, add_sub_cancel_left]
  exact ⟨rfl, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _),
    fun i hi => Finset.single_le_sum (f := fun j => (g j)^2) (fun _ _ => sq_nonneg _) hi⟩
