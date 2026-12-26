import Mathlib

theorem Conjectures.MolsTen.SumsetIntegerLowerBound : ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → A.card + B.card - 1 ≤ ((A ×ˢ B).image (fun p : ℤ × ℤ => p.1 + p.2)).card := by
  intro A B hA hB
  obtain ⟨amax, hamax_mem, hamax⟩ := Finset.exists_max_image A id hA
  obtain ⟨bmin, hbmin_mem, hbmin⟩ := Finset.exists_min_image B id hB
  simp only [id] at hamax hbmin
  set S1 : Finset ℤ := A.image (fun a => a + bmin) with hS1
  set S2 : Finset ℤ := B.image (fun b => amax + b) with hS2
  have hS1card : S1.card = A.card := by
    rw [hS1, Finset.card_image_of_injective]
    intro a a' h
    simp only at h
    linarith [h]
  have hS2card : S2.card = B.card := by
    rw [hS2, Finset.card_image_of_injective]
    intro b b' h
    simp only at h
    linarith [h]
  have hunion_sub : S1 ∪ S2 ⊆ (A ×ˢ B).image (fun p : ℤ × ℤ => p.1 + p.2) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_image]
    rcases hx with hx | hx
    · rw [hS1, Finset.mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨(a, bmin), Finset.mem_product.mpr ⟨ha, hbmin_mem⟩, rfl⟩
    · rw [hS2, Finset.mem_image] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨(amax, b), Finset.mem_product.mpr ⟨hamax_mem, hb⟩, rfl⟩
  have hinter : S1 ∩ S2 = {amax + bmin} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := hx
      rw [hS1, Finset.mem_image] at hx1
      rw [hS2, Finset.mem_image] at hx2
      obtain ⟨a, ha, ha_eq⟩ := hx1
      obtain ⟨b, hb, hb_eq⟩ := hx2
      have h1 : a ≤ amax := hamax a ha
      have h2 : bmin ≤ b := hbmin b hb
      have h3 : a + bmin = amax + b := by rw [ha_eq, hb_eq]
      have h4 : a = amax := by linarith
      rw [← ha_eq, h4]
    · intro hx
      rw [hx]
      constructor
      · rw [hS1, Finset.mem_image]
        exact ⟨amax, hamax_mem, rfl⟩
      · rw [hS2, Finset.mem_image]
        exact ⟨bmin, hbmin_mem, rfl⟩
  have hcard_union : (S1 ∪ S2).card + 1 = A.card + B.card := by
    have h := Finset.card_union_add_card_inter S1 S2
    rw [hinter, Finset.card_singleton, hS1card, hS2card] at h
    omega
  have hle : (S1 ∪ S2).card ≤ ((A ×ˢ B).image (fun p : ℤ × ℤ => p.1 + p.2)).card := Finset.card_le_card hunion_sub
  omega
