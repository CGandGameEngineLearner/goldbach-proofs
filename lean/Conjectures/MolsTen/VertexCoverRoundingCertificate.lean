import Mathlib

theorem Conjectures.MolsTen.VertexCoverRoundingCertificate : ∀ (n : ℕ) (x : Fin n → ℝ) (E : Finset (Fin n × Fin n)), (∀ i, 0 ≤ x i) → (∀ e ∈ E, 1 ≤ x e.1 + x e.2) → (∀ e ∈ E, e.1 ∈ Finset.univ.filter (fun i => 1 / 2 ≤ x i) ∨ e.2 ∈ Finset.univ.filter (fun i => 1 / 2 ≤ x i)) ∧ ((Finset.univ.filter (fun i => 1 / 2 ≤ x i)).card : ℝ) ≤ 2 * ∑ i, x i := by
  intro n x E hx hE
  refine ⟨?_, ?_⟩
  · intro e he
    by_cases h1 : 1 / 2 ≤ x e.1
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have h := hE e he
      linarith
  · calc ((Finset.univ.filter (fun i => 1 / 2 ≤ x i)).card : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i => 1 / 2 ≤ x i), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => 1 / 2 ≤ x i), 2 * x i := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : 1 / 2 ≤ x i := (Finset.mem_filter.mp hi).2
          linarith
      _ ≤ ∑ i, 2 * x i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => by linarith [hx i]
      _ = 2 * ∑ i, x i := by rw [Finset.mul_sum]
