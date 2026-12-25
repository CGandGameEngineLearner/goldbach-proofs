import Mathlib

theorem Conjectures.MolsTen.GroupSubsquareIdentityInverse : ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G), A.Nonempty → (∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) → (1 : G) ∈ A ∧ ∀ a ∈ A, a⁻¹ ∈ A := by
  intro G _ _ A hA hclosed
  have key : ∀ a ∈ A, (1 : G) ∈ A ∧ a⁻¹ ∈ A := by
    intro a ha
    have himage_sub : A.image (fun x => a * x) ⊆ A := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hclosed a ha x hx
    have himage_card : (A.image (fun x => a * x)).card = A.card := by
      apply Finset.card_image_of_injOn
      intro x _ y _ h
      exact mul_left_cancel h
    have himage_eq : A.image (fun x => a * x) = A :=
      Finset.eq_of_subset_of_card_le himage_sub (le_of_eq himage_card.symm)
    have ha_image : a ∈ A.image (fun x => a * x) := by
      rw [himage_eq]
      exact ha
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp ha_image
    have he1 : e = 1 := by
      have h := congrArg (fun x => a⁻¹ * x) heq
      simpa using h
    have h1A : (1 : G) ∈ A := he1 ▸ he
    have h1_image : (1 : G) ∈ A.image (fun x => a * x) := by
      rw [himage_eq]
      exact h1A
    obtain ⟨b, hb, hbq⟩ := Finset.mem_image.mp h1_image
    have hb_eq : b = a⁻¹ := by
      have h := congrArg (fun x => a⁻¹ * x) hbq
      simpa using h
    exact ⟨h1A, hb_eq ▸ hb⟩
  obtain ⟨a₀, ha₀⟩ := hA
  exact ⟨(key a₀ ha₀).1, fun a ha => (key a ha).2⟩
