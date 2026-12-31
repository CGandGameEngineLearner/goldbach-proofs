import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkSmallOverlap : (by
    classical
    exact
      ∀ X : Finset (Fin 21), ∀ E : Finset (Finset (Fin 21)),
      let closed := fun S : Finset (Fin 21) => S ⊆ X ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S
      (∀ S, closed S → S.Nonempty → 4 ≤ S.card) → (∀ S T, closed S → closed T → closed (S ∩ T) ∧ closed (S \ T)) →
      ∀ S T, closed S → closed T → S.card < 8 → T.card < 8 → S ≠ T → Disjoint S T) := by
  intro X E closed hmin h S T hs ht h1 h2 hne
  by_contra hd
  have hi := hmin _ (h S T hs ht).1 (Finset.not_disjoint_iff_nonempty_inter.mp hd)
  have a := Finset.card_sdiff_add_card_inter S T
  have b := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at b
  apply hne
  apply Finset.Subset.antisymm
  · by_contra hn
    have := hmin _ (h S T hs ht).2 (Finset.sdiff_nonempty.mpr hn)
    omega
  · by_contra hn
    have := hmin _ (h T S ht hs).2 (Finset.sdiff_nonempty.mpr hn)
    omega
