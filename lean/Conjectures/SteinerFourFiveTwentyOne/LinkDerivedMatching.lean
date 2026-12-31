import Mathlib
theorem Conjectures.SteinerFourFiveTwentyOne.LinkDerivedMatching : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), Y.card = 19 → ∀ D : Finset (Finset (Fin 21)), D ⊆ Y.powersetCard 3 →
      (∀ e ∈ Y.powersetCard 2, ∃! T : Finset (Fin 21), T ∈ D ∧ e ⊆ T) →
      ∀ B ∈ D, ∀ p ∈ B,
      let M := (D.filter (fun T => p ∈ T ∧ T ≠ B)).image (fun T => T.erase p)
      M ⊆ (Y \ B).powersetCard 2) := by
  classical
  intro Y _ D hD hu B hB p hp M e he
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hT, hpt, hne⟩ := Finset.mem_filter.mp hT
  obtain ⟨hTY, h3⟩ := Finset.mem_powersetCard.mp (hD hT)
  refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hxp, hxt⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_sdiff.mpr ⟨hTY hxt, fun hxb => hne ?_⟩
    have hsub : ({x,p} : Finset (Fin 21)) ⊆ T := Finset.insert_subset_iff.mpr ⟨hxt,Finset.singleton_subset_iff.mpr hpt⟩
    have hpair : ({x,p} : Finset (Fin 21)) ∈ Y.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨hsub.trans hTY, by simp [hxp]⟩
    exact (hu _ hpair).unique ⟨hT,hsub⟩ ⟨hB,Finset.insert_subset_iff.mpr ⟨hxb,Finset.singleton_subset_iff.mpr hp⟩⟩
  · rw [Finset.card_erase_of_mem hpt, h3]