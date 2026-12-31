import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkLinkUnion : (by
    classical
    exact
      ∀ M N K : Finset (Finset (Fin 21)), M.card = 8 → N.card = 8 → K.card = 8 →
      Disjoint M N → Disjoint M K → Disjoint N K → (M ∪ N ∪ K).card = 24) := by
  classical
  intro M N K hm hn hk hmn hmk hnk
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hmk,hnk⟩),
    Finset.card_union_of_disjoint hmn,hm,hn,hk]

