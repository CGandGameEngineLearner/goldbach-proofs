import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkProjectMatching : (by
    classical
    exact
      ∀ D : Finset (Finset (Fin 21)), ∀ P : Finset (Fin 21), P.card = 2 →
      let R := (D.filter (fun B => P ⊆ B)).image (fun B => B \ P)
      ∀ W ∈ R, ∀ x ∈ W,
      ((R.filter (fun V => x ∈ V ∧ V ≠ W)).image (fun V => V.erase x)) =
      ((D.filter (fun C => insert x P ⊆ C ∧ C ≠ P ∪ W)).image (fun C => C \ insert x P))) := by
  classical
  intro D P _ R W hW x hx
  obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hW
  have hpb := (Finset.mem_filter.mp hB).2
  have hxp := (Finset.mem_sdiff.mp hx).2
  have he (C : Finset (Fin 21)) : (C \ P).erase x = C \ insert x P := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
    tauto
  ext U
  constructor
  · intro h
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hvr, hxv, hne⟩ := Finset.mem_filter.mp hV
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hvr
    obtain ⟨hcd,hpc⟩ := Finset.mem_filter.mp hC
    refine Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hcd,
      Finset.insert_subset (Finset.mem_sdiff.mp hxv).1 hpc, ?_⟩, (he C).symm⟩
    rw [Finset.union_sdiff_of_subset hpb]
    exact fun eq => hne (by rw [eq])
  · intro h
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hcd,hs,hne⟩ := Finset.mem_filter.mp hc
    have hpc : P ⊆ C := fun y hy => hs (Finset.mem_insert_of_mem hy)
    refine Finset.mem_image.mpr ⟨C \ P, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨C, Finset.mem_filter.mpr ⟨hcd,hpc⟩, rfl⟩,
      Finset.mem_sdiff.mpr ⟨hs (Finset.mem_insert_self _ _), hxp⟩, ?_⟩, he C⟩
    intro eq
    apply hne
    rw [← eq, Finset.union_sdiff_of_subset hpc]



