import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkClosedDiff : (by
    classical
    exact
      ∀ X : Finset (Fin 21), ∀ E : Finset (Finset (Fin 21)),
      let closed := fun S : Finset (Fin 21) => S ⊆ X ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S
      ∀ S T, closed S → closed T → closed (S \ T)) := by
  intro X E closed S T h k
  refine ⟨Finset.sdiff_subset.trans h.1, fun e he => ?_⟩
  rcases h.2 e he with a|a
  · rcases k.2 e he with b|b
    · exact Or.inr (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (b hx))
    · exact Or.inl (fun _ hx => Finset.mem_sdiff.mpr ⟨a hx, Finset.disjoint_left.mp b hx⟩)
  · exact Or.inr (a.mono_right Finset.sdiff_subset)
