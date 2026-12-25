import Mathlib

theorem Conjectures.MolsTen.LatinSubsquareHalfComplement : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (A : Finset ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → (∀ r ∈ A, ∀ c ∈ A, X r c ∈ A) → 2 * A.card = Fintype.card ι → ∀ r : ι, r ∉ A → ∀ c : ι, c ∉ A → X r c ∈ A := by
  intro ι _ _ X A hXr hXc hclosed hhalf r hr c hc
  by_contra hnot
  have houtside : ∀ c' ∈ A, X r c' ∉ A := by
    intro c' hc' hmem
    have himage_sub : A.image (fun r' => X r' c') ⊆ A := by
      intro s hs
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hs
      exact hclosed r' hr' c' hc'
    have himage_card : (A.image (fun r' => X r' c')).card = A.card := by
      apply Finset.card_image_of_injOn
      intro r₁ _ r₂ _ h
      exact hXc r₁ r₂ c' h
    have himage_eq : A.image (fun r' => X r' c') = A :=
      Finset.eq_of_subset_of_card_le himage_sub (le_of_eq himage_card.symm)
    have hmem_image : X r c' ∈ A.image (fun r' => X r' c') := by
      rw [himage_eq]; exact hmem
    obtain ⟨r₁, hr₁, hEq⟩ := Finset.mem_image.mp hmem_image
    have he : r₁ = r := hXc r₁ r c' hEq
    exact hr (he ▸ hr₁)
  have himage_sub : A.image (fun c' => X r c') ⊆ Aᶜ := by
    intro s hs
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_compl.mpr (houtside c' hc')
  have himage_card : (A.image (fun c' => X r c')).card = A.card := by
    apply Finset.card_image_of_injOn
    intro c₁ _ c₂ _ h
    exact hXr r c₁ c₂ h
  have hcompl : Aᶜ.card = Fintype.card ι - A.card := Finset.card_compl A
  have hcard_le : A.card ≤ Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ A)
  have himage_eq : A.image (fun c' => X r c') = Aᶜ :=
    Finset.eq_of_subset_of_card_le himage_sub (by rw [himage_card]; omega)
  have hmem_image : X r c ∈ A.image (fun c' => X r c') := by
    rw [himage_eq]
    exact Finset.mem_compl.mpr hnot
  obtain ⟨c', hc', hEq⟩ := Finset.mem_image.mp hmem_image
  have he : c' = c := hXr r c' c hEq
  exact hc (he ▸ hc')
