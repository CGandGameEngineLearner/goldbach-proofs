import Mathlib

theorem Conjectures.MolsTen.PairwiseBalancedPairCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (blocks : Finset (Finset α)), (∀ x y : α, x ≠ y → ∃! B : Finset α, B ∈ blocks ∧ x ∈ B ∧ y ∈ B) → ∑ B ∈ blocks, B.card.choose 2 = (Fintype.card α).choose 2 := by
  intro α _ _ blocks hpair
  classical
  have hunion : blocks.biUnion (Finset.powersetCard 2)
      = Finset.powersetCard 2 (Finset.univ : Finset α) := by
    ext P
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
    constructor
    · rintro ⟨B, -, -, hcard⟩
      exact ⟨Finset.subset_univ P, hcard⟩
    · rintro ⟨-, hcard⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      obtain ⟨B, ⟨hB, hxB, hyB⟩, -⟩ := hpair x y hxy
      refine ⟨B, hB, ?_, Finset.card_pair hxy⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxB
      · exact hyB
  have hdisj : ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C →
      Disjoint (Finset.powersetCard 2 B) (Finset.powersetCard 2 C) := by
    intro B hB C hC hne
    rw [Finset.disjoint_left]
    intro P hPB hPC
    simp only [Finset.mem_powersetCard] at hPB hPC
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPB.2
    obtain ⟨D, -, huniq⟩ := hpair x y hxy
    have hxB : x ∈ B := hPB.1 (by simp)
    have hyB : y ∈ B := hPB.1 (by simp)
    have hxC : x ∈ C := hPC.1 (by simp)
    have hyC : y ∈ C := hPC.1 (by simp)
    exact hne ((huniq B ⟨hB, hxB, hyB⟩).trans (huniq C ⟨hC, hxC, hyC⟩).symm)
  have h := congrArg Finset.card hunion
  rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.card_powersetCard]
