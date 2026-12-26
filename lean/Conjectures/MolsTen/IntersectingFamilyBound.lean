import Mathlib

theorem Conjectures.MolsTen.IntersectingFamilyBound : ∀ (n : ℕ) (F : Finset (Finset (Fin n))), (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) → 2 * F.card ≤ 2 ^ n := by
  intro n F hF
  classical
  set G := F.image (fun A => Aᶜ) with hG
  have hcardG : G.card = F.card := by
    apply Finset.card_image_of_injOn
    intro A _ B _ h
    have h2 := congrArg (fun A : Finset (Fin n) => Aᶜ) h
    simpa using h2
  have hdisj : Disjoint F G := by
    rw [Finset.disjoint_left]
    intro A hA hAG
    obtain ⟨B, hB, hBA⟩ := Finset.mem_image.mp hAG
    obtain ⟨x, hx⟩ := hF A hA B hB
    rw [Finset.mem_inter] at hx
    rw [← hBA] at hx
    simp at hx
  calc 2 * F.card = (F ∪ G).card := by
        rw [Finset.card_union_of_disjoint hdisj, hcardG]; ring
    _ ≤ ((Finset.univ : Finset (Fin n)).powerset).card := by
        apply Finset.card_le_card
        intro A _
        simp
    _ = 2 ^ n := by simp
