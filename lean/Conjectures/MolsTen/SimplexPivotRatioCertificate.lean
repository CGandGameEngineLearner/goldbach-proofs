import Mathlib

theorem Conjectures.MolsTen.SimplexPivotRatioCertificate : ∀ (n : ℕ) (a b : Fin n → ℝ), 0 < n → (∀ i, 0 < a i) → ∃ i, (∀ j, b i / a i ≤ b j / a j) ∧ ∀ j, (b i / a i) * a j ≤ b j := by
  intro n a b hn ha
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => b i / a i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i, fun j => hi j (Finset.mem_univ j), fun j => ?_⟩
  calc (b i / a i) * a j ≤ (b j / a j) * a j :=
        mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j))
          (le_of_lt (ha j))
    _ = b j := div_mul_cancel₀ _ (ne_of_gt (ha j))
