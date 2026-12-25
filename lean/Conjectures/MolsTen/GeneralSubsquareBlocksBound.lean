import Mathlib

theorem Conjectures.MolsTen.GeneralSubsquareBlocksBound : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (R C S : Finset ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → R.card = C.card → R.card = S.card → (∀ r ∈ R, ∀ c ∈ C, X r c ∈ S) → (∀ r ∈ R, ∀ c : ι, c ∉ C → X r c ∉ S) ∧ (∀ r : ι, r ∉ R → ∀ c ∈ C, X r c ∉ S) ∧ (R.card = Fintype.card ι ∨ 2 * R.card ≤ Fintype.card ι) := by
  intro ι _ _ X R C S hXr hXc hRC hRS hclosed
  have hrow_image : ∀ r ∈ R, C.image (fun c => X r c) = S := by
    intro r hr
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
      exact hclosed r hr c hc
    · have hcard : (C.image (fun c => X r c)).card = C.card := by
        apply Finset.card_image_of_injOn
        intro c₁ _ c₂ _ h
        exact hXr r c₁ c₂ h
      rw [hcard]
      omega
  have hcol_image : ∀ c ∈ C, R.image (fun r => X r c) = S := by
    intro c hc
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      exact hclosed r hr c hc
    · have hcard : (R.image (fun r => X r c)).card = R.card := by
        apply Finset.card_image_of_injOn
        intro r₁ _ r₂ _ h
        exact hXc r₁ r₂ c h
      rw [hcard]
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro r hr c hc hmem
    have hmem_image : X r c ∈ C.image (fun c' => X r c') := by
      rw [hrow_image r hr]
      exact hmem
    obtain ⟨c', hc', hEq⟩ := Finset.mem_image.mp hmem_image
    have he : c' = c := hXr r c' c hEq
    exact hc (he ▸ hc')
  · intro r hr c hc hmem
    have hmem_image : X r c ∈ R.image (fun r' => X r' c) := by
      rw [hcol_image c hc]
      exact hmem
    obtain ⟨r', hr', hEq⟩ := Finset.mem_image.mp hmem_image
    have he : r' = r := hXc r' r c hEq
    exact hr (he ▸ hr')
  · by_cases hex : ∃ r : ι, r ∉ R
    · right
      obtain ⟨r, hr⟩ := hex
      have himage_sub : C.image (fun c => X r c) ⊆ Finset.univ \ S := by
        intro s hs
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hmem
        have hmem_image : X r c ∈ R.image (fun r' => X r' c) := by
          rw [hcol_image c hc]
          exact hmem
        obtain ⟨r', hr', hEq⟩ := Finset.mem_image.mp hmem_image
        have he : r' = r := hXc r' r c hEq
        exact hr (he ▸ hr')
      have hcard_image : (C.image (fun c => X r c)).card = C.card := by
        apply Finset.card_image_of_injOn
        intro c₁ _ c₂ _ h
        exact hXr r c₁ c₂ h
      have hle := Finset.card_le_card himage_sub
      rw [hcard_image] at hle
      have hsdiff : (Finset.univ \ S).card = Fintype.card ι - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      rw [hsdiff] at hle
      have hSle : S.card ≤ Fintype.card ι := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ S)
      omega
    · left
      push_neg at hex
      have hRuniv : R = Finset.univ := by
        ext r
        simp [hex r]
      rw [hRuniv, Finset.card_univ]
