import Mathlib

theorem Conjectures.MolsTen.DifferenceSetTranslateIntersection : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (lam : ℕ), (∀ g : G, g ≠ 0 → ((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card = lam) → ∀ g : G, g ≠ 0 → (D ∩ D.image (fun x => x + g)).card = lam := by
  intro G _ _ _ D lam hdiff g hg
  classical
  have hbij : (D ∩ D.image (fun x => x + g)).card
      = ((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card := by
    apply Finset.card_bij (fun a _ => (a, a - g))
    · intro a ha
      simp only [Finset.mem_inter, Finset.mem_image] at ha
      obtain ⟨haD, b, hbD, hab⟩ := ha
      have hag : a - g = b := by rw [← hab]; abel
      have hab2 : a - b = g := by rw [← hab]; abel
      simp [haD, hag, hbD, hab2]
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hpdiff⟩ := hp
      refine ⟨p.1, ?_, ?_⟩
      · simp only [Finset.mem_inter, Finset.mem_image]
        refine ⟨hp1, p.2, hp2, ?_⟩
        have : p.1 = p.2 + g := by rw [← hpdiff]; abel
        exact this.symm
      · have h2 : p.1 - g = p.2 := by rw [← hpdiff]; abel
        ext <;> simp [h2]
  rw [hbij]
  exact hdiff g hg
