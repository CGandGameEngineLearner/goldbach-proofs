import Mathlib

theorem Conjectures.MolsTen.SubsquareIntersectionEquality : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (R₁ C₁ S₁ R₂ C₂ S₂ : Finset ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → R₁.card = C₁.card → R₁.card = S₁.card → R₂.card = C₂.card → R₂.card = S₂.card → (∀ r ∈ R₁, ∀ c ∈ C₁, X r c ∈ S₁) → (∀ r ∈ R₂, ∀ c ∈ C₂, X r c ∈ S₂) → (∃ r : ι, r ∈ R₁ ∩ R₂) → (∃ c : ι, c ∈ C₁ ∩ C₂) → (∀ r ∈ R₁ ∩ R₂, ∀ c ∈ C₁ ∩ C₂, X r c ∈ S₁ ∩ S₂) ∧ (R₁ ∩ R₂).card = (C₁ ∩ C₂).card ∧ (R₁ ∩ R₂).card = (S₁ ∩ S₂).card := by
  intro ι _ _ X R₁ C₁ S₁ R₂ C₂ S₂ hXr hXc hR₁C₁ hR₁S₁ hR₂C₂ hR₂S₂ hclosed₁ hclosed₂ ⟨r₀, hr₀⟩ ⟨c₀, hc₀⟩
  obtain ⟨hr₀₁, hr₀₂⟩ := Finset.mem_inter.mp hr₀
  obtain ⟨hc₀₁, hc₀₂⟩ := Finset.mem_inter.mp hc₀
  have havoid : ∀ R C S : Finset ι, R.card = C.card → R.card = S.card →
      (∀ r ∈ R, ∀ c ∈ C, X r c ∈ S) →
      (∀ r ∈ R, ∀ c : ι, c ∉ C → X r c ∉ S) ∧
        (∀ r : ι, r ∉ R → ∀ c ∈ C, X r c ∉ S) := by
    intro R C S hRC hRS hclosed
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
    constructor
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
  obtain ⟨havoid₂row, havoid₂col⟩ :=
    havoid R₂ C₂ S₂ hR₂C₂ hR₂S₂ hclosed₂
  have hclosed_inter : ∀ r ∈ R₁ ∩ R₂, ∀ c ∈ C₁ ∩ C₂, X r c ∈ S₁ ∩ S₂ := by
    intro r hr c hc
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_inter.mp hr
    obtain ⟨hc₁, hc₂⟩ := Finset.mem_inter.mp hc
    exact Finset.mem_inter.mpr
      ⟨hclosed₁ r hr₁ c hc₁, hclosed₂ r hr₂ c hc₂⟩
  have hb_le_d : (C₁ ∩ C₂).card ≤ (S₁ ∩ S₂).card := by
    apply Finset.card_le_card_of_injOn (fun c => X r₀ c)
    · intro c hc
      exact hclosed_inter r₀ hr₀ c hc
    · intro c₁ _ c₂ _ h
      exact hXr r₀ c₁ c₂ h
  have hd_le_b : (S₁ ∩ S₂).card ≤ (C₁ ∩ C₂).card := by
    have hle : (C₁ \ C₂).card ≤ (S₁ \ S₂).card := by
      apply Finset.card_le_card_of_injOn (fun c => X r₀ c)
      · intro c hc
        obtain ⟨hc₁, hc₂⟩ := Finset.mem_sdiff.mp hc
        exact Finset.mem_sdiff.mpr
          ⟨hclosed₁ r₀ hr₀₁ c hc₁, havoid₂row r₀ hr₀₂ c hc₂⟩
      · intro c₁ _ c₂ _ h
        exact hXr r₀ c₁ c₂ h
    have hCsdiff : (C₁ \ C₂).card = C₁.card - (C₁ ∩ C₂).card := by
      rw [Finset.card_sdiff, Finset.inter_comm C₂ C₁]
    have hSsdiff : (S₁ \ S₂).card = S₁.card - (S₁ ∩ S₂).card := by
      rw [Finset.card_sdiff, Finset.inter_comm S₂ S₁]
    have hCle : (C₁ ∩ C₂).card ≤ C₁.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hSle : (S₁ ∩ S₂).card ≤ S₁.card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  have ha_le_d : (R₁ ∩ R₂).card ≤ (S₁ ∩ S₂).card := by
    apply Finset.card_le_card_of_injOn (fun r => X r c₀)
    · intro r hr
      exact hclosed_inter r hr c₀ hc₀
    · intro r₁ _ r₂ _ h
      exact hXc r₁ r₂ c₀ h
  have hd_le_a : (S₁ ∩ S₂).card ≤ (R₁ ∩ R₂).card := by
    have hle : (R₁ \ R₂).card ≤ (S₁ \ S₂).card := by
      apply Finset.card_le_card_of_injOn (fun r => X r c₀)
      · intro r hr
        obtain ⟨hr₁, hr₂⟩ := Finset.mem_sdiff.mp hr
        exact Finset.mem_sdiff.mpr
          ⟨hclosed₁ r hr₁ c₀ hc₀₁, havoid₂col r hr₂ c₀ hc₀₂⟩
      · intro r₁ _ r₂ _ h
        exact hXc r₁ r₂ c₀ h
    have hRsdiff : (R₁ \ R₂).card = R₁.card - (R₁ ∩ R₂).card := by
      rw [Finset.card_sdiff, Finset.inter_comm R₂ R₁]
    have hSsdiff : (S₁ \ S₂).card = S₁.card - (S₁ ∩ S₂).card := by
      rw [Finset.card_sdiff, Finset.inter_comm S₂ S₁]
    have hRle : (R₁ ∩ R₂).card ≤ R₁.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hSle : (S₁ ∩ S₂).card ≤ S₁.card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  exact ⟨hclosed_inter, by omega, by omega⟩
