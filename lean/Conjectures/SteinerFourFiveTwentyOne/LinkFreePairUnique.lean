import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkFreePairUnique : (by
    classical
    exact
      ∀ D : Finset (Finset (Fin 21)), (∀ B ∈ D, B.card = 5) →
      (∀ Q : Finset (Fin 21), Q.card = 4 → ∃! B : Finset (Fin 21), B ∈ D ∧ Q ⊆ B) →
      ∀ B ∈ D, ∀ P ⊆ B, P.card = 2 →
      let X := (Finset.univ : Finset (Fin 21)) \ B
      let R := (D.filter (fun C => C ∩ B = P)).image (fun C => C \ B)
      ∀ e ∈ X.powersetCard 2, ∀ S ∈ R, ∀ T ∈ R, e ⊆ S → e ⊆ T → S = T) := by
  classical
  intro D _ hd B _ P hp hc X R e he S hS T hT hes het
  obtain ⟨hx, h2⟩ := Finset.mem_powersetCard.mp he
  have hdis : Disjoint P e := Finset.disjoint_sdiff.mono hp hx
  have h4 : (P ∪ e).card = 4 := by rw [Finset.card_union_of_disjoint hdis, hc, h2]
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨hcD, hcp⟩ := Finset.mem_filter.mp hC
  obtain ⟨hfD, hfp⟩ := Finset.mem_filter.mp hF
  have hpC : P ⊆ C := by rw [← hcp]; exact Finset.inter_subset_left
  have hpF : P ⊆ F := by rw [← hfp]; exact Finset.inter_subset_left
  have hh : C = F := (hd _ h4).unique
    ⟨hcD, Finset.union_subset hpC (hes.trans Finset.sdiff_subset)⟩
    ⟨hfD, Finset.union_subset hpF (het.trans Finset.sdiff_subset)⟩
  rw [hh]



