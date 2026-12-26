import Mathlib

theorem Conjectures.MolsTen.GddPairCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (groups blocks : Finset (Finset α)), (∀ x y : α, x ≠ y → (∃ G ∈ groups, x ∈ G ∧ y ∈ G) ∨ ∃! B : Finset α, B ∈ blocks ∧ x ∈ B ∧ y ∈ B) → (∀ x y : α, x ≠ y → ∀ G ∈ groups, ∀ H ∈ groups, x ∈ G → y ∈ G → x ∈ H → y ∈ H → G = H) → (∀ B ∈ blocks, ∀ G ∈ groups, ∀ x y : α, x ≠ y → x ∈ B → y ∈ B → x ∈ G → y ∈ G → False) → (∑ B ∈ blocks, B.card.choose 2) + (∑ G ∈ groups, G.card.choose 2) = (Fintype.card α).choose 2 := by
  intro α _ _ groups blocks hpair hgroupuniq hdisjBG
  classical
  -- pairs contained in a block / in a group
  set A := blocks.biUnion (Finset.powersetCard 2) with hA
  set Gp := groups.biUnion (Finset.powersetCard 2) with hGp
  have hunion : A ∪ Gp = Finset.powersetCard 2 (Finset.univ : Finset α) := by
    ext P
    simp only [Finset.mem_union, Finset.mem_powersetCard]
    constructor
    · rintro (h | h)
      · rw [hA] at h
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard] at h
        obtain ⟨B, -, -, hcard⟩ := h
        exact ⟨Finset.subset_univ P, hcard⟩
      · rw [hGp] at h
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard] at h
        obtain ⟨G, -, -, hcard⟩ := h
        exact ⟨Finset.subset_univ P, hcard⟩
    · rintro ⟨-, hcard⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
      rcases hpair x y hxy with hgroup | hblock
      · right
        rw [hGp]
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
        obtain ⟨G, hG, hxG, hyG⟩ := hgroup
        refine ⟨G, hG, ?_, Finset.card_pair hxy⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxG
        · exact hyG
      · left
        obtain ⟨B, ⟨hB, hxB, hyB⟩, -⟩ := hblock
        rw [hA]
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
        refine ⟨B, hB, ?_, Finset.card_pair hxy⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxB
        · exact hyB
  have hdisjAG : Disjoint A Gp := by
    rw [Finset.disjoint_left]
    intro P hPA hPG
    rw [hA] at hPA
    rw [hGp] at hPG
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard] at hPA hPG
    obtain ⟨B, hB, hsubB, hcard⟩ := hPA
    obtain ⟨G, hG, hsubG, -⟩ := hPG
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    exact hdisjBG B hB G hG x y hxy
      (hsubB (by simp)) (hsubB (by simp)) (hsubG (by simp)) (hsubG (by simp))
  have hdisjBlocks : ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C →
      Disjoint (Finset.powersetCard 2 B) (Finset.powersetCard 2 C) := by
    intro B hB C hC hne
    rw [Finset.disjoint_left]
    intro P hPB hPC
    simp only [Finset.mem_powersetCard] at hPB hPC
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPB.2
    have hxB : x ∈ B := hPB.1 (by simp)
    have hyB : y ∈ B := hPB.1 (by simp)
    have hxC : x ∈ C := hPC.1 (by simp)
    have hyC : y ∈ C := hPC.1 (by simp)
    rcases hpair x y hxy with ⟨G, hG, hxG, hyG⟩ | ⟨D, -, huniq⟩
    · exact hdisjBG B hB G hG x y hxy hxB hyB hxG hyG
    · exact hne ((huniq B ⟨hB, hxB, hyB⟩).trans (huniq C ⟨hC, hxC, hyC⟩).symm)
  have hdisjGroups : ∀ G ∈ groups, ∀ H ∈ groups, G ≠ H →
      Disjoint (Finset.powersetCard 2 G) (Finset.powersetCard 2 H) := by
    intro G hG H hH hne
    rw [Finset.disjoint_left]
    intro P hPG hPH
    simp only [Finset.mem_powersetCard] at hPG hPH
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPG.2
    exact hne (hgroupuniq x y hxy G hG H hH
      (hPG.1 (by simp)) (hPG.1 (by simp)) (hPH.1 (by simp)) (hPH.1 (by simp)))
  have hcardA : A.card = ∑ B ∈ blocks, B.card.choose 2 := by
    rw [hA, Finset.card_biUnion hdisjBlocks]
    apply Finset.sum_congr rfl
    intro B _
    rw [Finset.card_powersetCard]
  have hcardG : Gp.card = ∑ G ∈ groups, G.card.choose 2 := by
    rw [hGp, Finset.card_biUnion hdisjGroups]
    apply Finset.sum_congr rfl
    intro G _
    rw [Finset.card_powersetCard]
  have h := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisjAG, Finset.card_powersetCard,
    Finset.card_univ, hcardA, hcardG] at h
  exact h
