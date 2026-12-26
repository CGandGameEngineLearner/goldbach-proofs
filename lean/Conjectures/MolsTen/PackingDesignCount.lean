import Mathlib

theorem Conjectures.MolsTen.PackingDesignCount : ∀ (v k t b : ℕ) (B : Fin b → Finset (Fin v)), (∀ i : Fin b, (B i).card = k) → (∀ T : Finset (Fin v), T.card = t → ∀ i j : Fin b, T ⊆ B i → T ⊆ B j → i = j) → b * Nat.choose k t ≤ Nat.choose v t := by
  intro v k t b B hcard hpack
  classical
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      ∀ j ∈ (Finset.univ : Finset (Fin b)), i ≠ j →
      Disjoint ((B i).powersetCard t) ((B j).powersetCard t) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro T hTi hTj
    rw [Finset.mem_powersetCard] at hTi hTj
    exact hij (hpack T hTi.2 i j hTi.1 hTj.1)
  have hsub : Finset.univ.biUnion (fun i : Fin b => (B i).powersetCard t)
      ⊆ (Finset.univ : Finset (Fin v)).powersetCard t := by
    intro T hT
    rw [Finset.mem_biUnion] at hT
    obtain ⟨i, _, hi⟩ := hT
    rw [Finset.mem_powersetCard] at hi ⊢
    exact ⟨Finset.subset_univ T, hi.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at h1
  have hsum : ∑ i : Fin b, ((B i).powersetCard t).card
      = b * Nat.choose k t := by
    calc ∑ i : Fin b, ((B i).powersetCard t).card
        = ∑ _i : Fin b, Nat.choose k t := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_powersetCard, hcard i]
      _ = b * Nat.choose k t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum] at h1
  exact h1
