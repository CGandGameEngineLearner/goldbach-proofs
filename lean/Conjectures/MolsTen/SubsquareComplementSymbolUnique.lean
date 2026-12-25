import Mathlib

theorem Conjectures.MolsTen.SubsquareComplementSymbolUnique : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (R C S : Finset ι) (s : ι), (∀ r c c' : ι, X r c = X r c' → c = c') → (∀ r r' c : ι, X r c = X r' c → r = r') → R.card = C.card → R.card = S.card → (∀ r ∈ R, ∀ c ∈ C, X r c ∈ S) → s ∈ S → (∀ r : ι, r ∉ R → ∃! c : ι, c ∉ C ∧ X r c = s) ∧ (∀ c : ι, c ∉ C → ∃! r : ι, r ∉ R ∧ X r c = s) := by
  intro ι _ _ X R C S s hXr hXc hRC hRS hclosed hs
  have hrow_image : ∀ r ∈ R, C.image (fun c => X r c) = S := by
    intro r hr
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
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
    · intro t ht
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
      exact hclosed r hr c hc
    · have hcard : (R.image (fun r => X r c)).card = R.card := by
        apply Finset.card_image_of_injOn
        intro r₁ _ r₂ _ h
        exact hXc r₁ r₂ c h
      rw [hcard]
      omega
  have havoid_row : ∀ r ∈ R, ∀ c : ι, c ∉ C → X r c ∉ S := by
    intro r hr c hc hmem
    have hmem_image : X r c ∈ C.image (fun c' => X r c') := by
      rw [hrow_image r hr]
      exact hmem
    obtain ⟨c', hc', hEq⟩ := Finset.mem_image.mp hmem_image
    have he : c' = c := hXr r c' c hEq
    exact hc (he ▸ hc')
  have havoid_col : ∀ r : ι, r ∉ R → ∀ c ∈ C, X r c ∉ S := by
    intro r hr c hc hmem
    have hmem_image : X r c ∈ R.image (fun r' => X r' c) := by
      rw [hcol_image c hc]
      exact hmem
    obtain ⟨r', hr', hEq⟩ := Finset.mem_image.mp hmem_image
    have he : r' = r := hXc r' r c hEq
    exact hr (he ▸ hr')
  constructor
  · intro r hr
    obtain ⟨c, hc⟩ :=
      Finite.injective_iff_surjective.mp (fun c₁ c₂ h => hXr r c₁ c₂ h) s
    have hcC : c ∉ C := by
      intro hcC
      exact havoid_col r hr c hcC (hc ▸ hs)
    refine ⟨c, ⟨hcC, hc⟩, ?_⟩
    intro c' hc'
    apply hXr r c' c
    rw [hc'.2, hc]
  · intro c hc
    obtain ⟨r, hr⟩ :=
      Finite.injective_iff_surjective.mp (fun r₁ r₂ h => hXc r₁ r₂ c h) s
    change X r c = s at hr
    have hrR : r ∉ R := by
      intro hrR
      exact havoid_row r hrR c hc (hr ▸ hs)
    refine ⟨r, ⟨hrR, hr⟩, ?_⟩
    intro r' hr'
    apply hXc r' r c
    rw [hr'.2, hr]
