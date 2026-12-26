import Mathlib

theorem Conjectures.MolsTen.VcShatterCountingBound : ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (S : Finset (Fin n)), (∀ B ⊆ S, ∃ A ∈ F, A ∩ S = B) → 2 ^ S.card ≤ F.card := by
  intro n F S hshatter
  calc 2 ^ S.card = (Finset.powerset S).card := by
        rw [Finset.card_powerset]
    _ ≤ (F.image (fun A => A ∩ S)).card := by
        apply Finset.card_le_card
        intro B hB
        rw [Finset.mem_powerset] at hB
        obtain ⟨A, hA, hAB⟩ := hshatter B hB
        rw [Finset.mem_image]
        exact ⟨A, hA, hAB⟩
    _ ≤ F.card := Finset.card_image_le
