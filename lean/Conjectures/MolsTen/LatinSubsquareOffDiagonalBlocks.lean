import Mathlib

theorem Conjectures.MolsTen.LatinSubsquareOffDiagonalBlocks : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (A : Finset ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → (∀ r ∈ A, ∀ c ∈ A, X r c ∈ A) → (∀ r ∈ A, ∀ c : ι, c ∉ A → X r c ∉ A) ∧ (∀ r : ι, r ∉ A → ∀ c ∈ A, X r c ∉ A) := by
  intro ι _ _ X A hXr hXc hclosed
  constructor
  · intro r hr c hc hmem
    have himage_sub : A.image (fun c' => X r c') ⊆ A := by
      intro s hs
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hs
      exact hclosed r hr c' hc'
    have himage_card : (A.image (fun c' => X r c')).card = A.card := by
      apply Finset.card_image_of_injOn
      intro c₁ _ c₂ _ h
      exact hXr r c₁ c₂ h
    have himage_eq : A.image (fun c' => X r c') = A :=
      Finset.eq_of_subset_of_card_le himage_sub (le_of_eq himage_card.symm)
    have hmem_image : X r c ∈ A.image (fun c' => X r c') := by
      rw [himage_eq]; exact hmem
    obtain ⟨c', hc', hEq⟩ := Finset.mem_image.mp hmem_image
    have he : c' = c := hXr r c' c hEq
    exact hc (he ▸ hc')
  · intro r hr c hc hmem
    have himage_sub : A.image (fun r' => X r' c) ⊆ A := by
      intro s hs
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hs
      exact hclosed r' hr' c hc
    have himage_card : (A.image (fun r' => X r' c)).card = A.card := by
      apply Finset.card_image_of_injOn
      intro r₁ _ r₂ _ h
      exact hXc r₁ r₂ c h
    have himage_eq : A.image (fun r' => X r' c) = A :=
      Finset.eq_of_subset_of_card_le himage_sub (le_of_eq himage_card.symm)
    have hmem_image : X r c ∈ A.image (fun r' => X r' c) := by
      rw [himage_eq]; exact hmem
    obtain ⟨r', hr', hEq⟩ := Finset.mem_image.mp hmem_image
    have he : r' = r := hXc r' r c hEq
    exact hr (he ▸ hr')
