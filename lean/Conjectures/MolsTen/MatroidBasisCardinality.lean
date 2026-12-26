import Mathlib

theorem Conjectures.MolsTen.MatroidBasisCardinality : ∀ (α : Type) [DecidableEq α] (I : Finset α → Prop), (∀ A B : Finset α, I A → I B → A.card < B.card → ∃ x ∈ B, x ∉ A ∧ I (insert x A)) → ∀ A B : Finset α, I A → I B → (∀ x ∉ A, ¬ I (insert x A)) → (∀ x ∉ B, ¬ I (insert x B)) → A.card = B.card := by
  intro α _ I haug A B hA hB hmaxA hmaxB
  rcases lt_trichotomy A.card B.card with h | h | h
  · obtain ⟨x, _hxB, hxA, hIx⟩ := haug A B hA hB h
    exact absurd hIx (hmaxA x hxA)
  · exact h
  · obtain ⟨x, _hxA, hxB, hIx⟩ := haug B A hB hA h
    exact absurd hIx (hmaxB x hxB)
