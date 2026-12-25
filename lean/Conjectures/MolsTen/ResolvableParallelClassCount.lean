import Mathlib

theorem Conjectures.MolsTen.ResolvableParallelClassCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (blocks : Finset (Finset α)) (k : ℕ), (∀ B ∈ blocks, B.card = k) → (∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → Disjoint B C) → blocks.biUnion id = Finset.univ → blocks.card * k = Fintype.card α := by
  intro α _ _ blocks k hcard hdisj hunion
  have h1 : (blocks.biUnion id).card = ∑ B ∈ blocks, B.card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun B _ => rfl)
    · intro B hB C hC hne
      exact hdisj B hB C hC hne
  rw [hunion, Finset.card_univ] at h1
  rw [Finset.sum_congr rfl (fun B hB => hcard B hB), Finset.sum_const,
    smul_eq_mul] at h1
  exact h1.symm
