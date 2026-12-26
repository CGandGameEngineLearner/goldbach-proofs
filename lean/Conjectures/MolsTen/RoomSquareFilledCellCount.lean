import Mathlib

theorem Conjectures.MolsTen.RoomSquareFilledCellCount : ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n + 1 → ∀ content : Fin n × Fin n → Finset α, (∀ c, content c = ∅ ∨ (content c).card = 2) → (∀ s : Finset α, s.card = 2 → ∃! c, content c = s) → (Finset.univ.filter (fun c => content c ≠ ∅)).card = (n + 1).choose 2 := by
  intro n α _ _ hα content hcell huniq
  classical
  have hbij : (Finset.univ.filter (fun c => content c ≠ ∅)).card
      = ((Finset.univ : Finset α).powersetCard 2).card := by
    apply Finset.card_bij (fun c _ => content c)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rcases hcell c with h | h
      · exact absurd h hc
      · exact h
    · intro c hc d hd hcd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hd
      have hcard : (content c).card = 2 := by
        rcases hcell c with h | h
        · exact absurd h hc
        · exact h
      obtain ⟨c0, _, huniq'⟩ := huniq (content c) hcard
      have hc0 : c = c0 := huniq' c rfl
      have hd0 : d = c0 := huniq' d hcd.symm
      rw [hc0, hd0]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨c, hc, _⟩ := huniq s hs.2
      refine ⟨c, ?_, hc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hempty
      rw [hc] at hempty
      rw [hempty] at hs
      simp at hs
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, hα]
