import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkFourthSquare : (by
    classical
    exact
      ∀ X : Finset (Fin 21), ∀ E : Finset (Finset (Fin 21)),
      let closed := fun S : Finset (Fin 21) => S ⊆ X ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S
      X.card = 16 → (∀ e ∈ E, e ⊆ X) → (∀ S T, closed S → closed T → closed (S \ T)) →
      ∀ U V W, closed U → closed V → closed W → U.card = 4 → V.card = 4 → W.card = 4 →
      Disjoint U V → Disjoint U W → Disjoint V W →
      closed (X \ (U ∪ V ∪ W)) ∧ (X \ (U ∪ V ∪ W)).card = 4) := by
  intro X E closed hx he hd U V W hu hv hw a b c d e f
  have hX : closed X := ⟨Finset.Subset.refl _,fun i h => Or.inl (he i h)⟩
  have hs := hd _ _ (hd _ _ (hd _ _ hX hu) hv) hw
  have eq : X \ (U ∪ V ∪ W) = ((X \ U) \ V) \ W := by ext; simp only [Finset.mem_sdiff,Finset.mem_union]; tauto
  refine ⟨eq.symm ▸ hs,?_⟩
  rw [Finset.card_sdiff_of_subset (Finset.union_subset (Finset.union_subset hu.1 hv.1) hw.1),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨e,f⟩),
    Finset.card_union_of_disjoint d,hx,a,b,c]
