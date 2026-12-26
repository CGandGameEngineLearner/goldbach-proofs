import Mathlib

theorem Conjectures.MolsTen.CoveringDesignCount : ∀ (v k t b : ℕ) (B : Fin b → Finset (Fin v)), (∀ i : Fin b, (B i).card = k) → (∀ T : Finset (Fin v), T.card = t → ∃ i : Fin b, T ⊆ B i) → Nat.choose v t ≤ b * Nat.choose k t := by
  intro v k t b B hcard hcover
  classical
  have hsub : (Finset.univ : Finset (Fin v)).powersetCard t
      ⊆ Finset.univ.biUnion (fun i : Fin b => (B i).powersetCard t) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨i, hi⟩ := hcover T hT.2
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, by
      rw [Finset.mem_powersetCard]
      exact ⟨hi, hT.2⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin b)))
    (t := fun i : Fin b => (B i).powersetCard t)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
  refine le_trans h1 (le_trans h2 ?_)
  have hsum : ∑ i : Fin b, ((B i).powersetCard t).card
      = b * Nat.choose k t := by
    calc ∑ i : Fin b, ((B i).powersetCard t).card
        = ∑ _i : Fin b, Nat.choose k t := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_powersetCard, hcard i]
      _ = b * Nat.choose k t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact hsum.le
