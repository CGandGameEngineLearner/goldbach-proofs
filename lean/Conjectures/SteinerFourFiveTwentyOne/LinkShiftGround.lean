import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkShiftGround : (by
    classical
    exact
      ∀ B P : Finset (Fin 21), P ⊆ B → B.card = 5 → P.card = 2 →
      let Y := (Finset.univ : Finset (Fin 21)) \ P
      let W := B \ P
      Y.card = 19 ∧ W ∈ Y.powersetCard 3 ∧ Y \ W = (Finset.univ : Finset (Fin 21)) \ B) := by
  intro B P hp hb hc Y W
  refine ⟨by simp [Y,Finset.card_sdiff_of_subset,hc],Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · exact fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
  · rw [show W = B \ P from rfl, Finset.card_sdiff_of_subset hp,hb,hc]
  · ext x
    simp only [Y,W,Finset.mem_sdiff,Finset.mem_univ]
    have h : x ∈ P → x ∈ B := fun hx => hp hx
    tauto
