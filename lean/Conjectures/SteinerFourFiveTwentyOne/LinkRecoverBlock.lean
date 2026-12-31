import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkRecoverBlock : (by
    classical
    exact
      ∀ D : Finset (Finset (Fin 21)), ∀ P : Finset (Fin 21), P.card = 2 →
      let R := (D.filter (fun B => P ⊆ B)).image (fun B => B \ P)
      ∀ W ∈ R, P ∪ W ∈ D ∧ Disjoint P W) := by
  intro D P _ R W hW
  obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hW
  obtain ⟨hd,hp⟩ := Finset.mem_filter.mp hB
  exact ⟨by rwa [Finset.union_sdiff_of_subset hp],Finset.disjoint_sdiff⟩
