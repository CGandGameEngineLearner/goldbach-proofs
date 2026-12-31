import Mathlib
theorem Conjectures.SteinerFourFiveTwentyOne.LinkDerivedCover : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), Y.card = 19 → ∀ D : Finset (Finset (Fin 21)), D ⊆ Y.powersetCard 3 →
      (∀ e ∈ Y.powersetCard 2, ∃! T : Finset (Fin 21), T ∈ D ∧ e ⊆ T) →
      ∀ B ∈ D, ∀ p ∈ B,
      let M := (D.filter (fun T => p ∈ T ∧ T ≠ B)).image (fun T => T.erase p)
      ∀ x ∈ Y \ B, ∃! e : Finset (Fin 21), e ∈ M ∧ x ∈ e) := by
  classical
  intro Y _ D hD hu B hB p hp M x hx
  obtain ⟨hxy,hxb⟩ := Finset.mem_sdiff.mp hx
  have hxp : x ≠ p := by rintro rfl; exact hxb hp
  have hpy := (Finset.mem_powersetCard.mp (hD hB)).1 hp
  have hpair : ({x,p} : Finset (Fin 21)) ∈ Y.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hxy,Finset.singleton_subset_iff.mpr hpy⟩, by simp [hxp]⟩
  obtain ⟨T, ⟨hT, hsub⟩, huniq⟩ := hu _ hpair
  have hxt : x ∈ T := hsub (by simp)
  have hpt : p ∈ T := hsub (by simp)
  have hne : T ≠ B := by rintro rfl; exact hxb hxt
  refine ⟨T.erase p, ⟨Finset.mem_image.mpr
    ⟨T, Finset.mem_filter.mpr ⟨hT,hpt,hne⟩, rfl⟩, Finset.mem_erase.mpr ⟨hxp,hxt⟩⟩, ?_⟩
  rintro e ⟨he,hxe⟩
  obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨hF, hpf, _⟩ := Finset.mem_filter.mp hF
  have hxf := (Finset.mem_erase.mp hxe).2
  have hh := huniq F ⟨hF, Finset.insert_subset_iff.mpr ⟨hxf,Finset.singleton_subset_iff.mpr hpf⟩⟩
  rw [hh]