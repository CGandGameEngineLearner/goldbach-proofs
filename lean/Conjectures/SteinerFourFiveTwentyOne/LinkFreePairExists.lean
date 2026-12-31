import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkFreePairExists : (by
    classical
    exact
      ∀ D : Finset (Finset (Fin 21)), (∀ B ∈ D, B.card = 5) →
      (∀ Q : Finset (Fin 21), Q.card = 4 → ∃! B : Finset (Fin 21), B ∈ D ∧ Q ⊆ B) →
      ∀ B ∈ D, ∀ P ⊆ B, P.card = 2 →
      let X := (Finset.univ : Finset (Fin 21)) \ B
      let R := (D.filter (fun C => C ∩ B = P)).image (fun C => C \ B)
      let H := (D.filter (fun C => P ⊆ C ∧ (C ∩ B).card = 3)).image (fun C => C \ B)
      (∀ e ∈ X.powersetCard 2, ∀ C ∈ D, P ∪ e ⊆ C → C ∩ B = P ∨ ((C ∩ B).card = 3 ∧ C \ B = e)) →
      ∀ e ∈ X.powersetCard 2, e ∉ H → ∃ T ∈ R, e ⊆ T) := by
  classical
  intro D _ hd B _ P hp hc X R H hcase e he hout
  obtain ⟨hx, h2⟩ := Finset.mem_powersetCard.mp he
  have hdis : Disjoint P e := Finset.disjoint_sdiff.mono hp hx
  have h4 : (P ∪ e).card = 4 := by rw [Finset.card_union_of_disjoint hdis, hc, h2]
  obtain ⟨C, ⟨hC, hsub⟩, _⟩ := hd _ h4
  rcases hcase e he C hC hsub with h | ⟨h, heq⟩
  · refine ⟨C \ B, Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC,h⟩, rfl⟩, ?_⟩
    intro x hxe
    exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union_right _ hxe), (Finset.mem_sdiff.mp (hx hxe)).2⟩
  · exact (hout (Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr
      ⟨hC, Finset.subset_union_left.trans hsub, h⟩, heq⟩)).elim



