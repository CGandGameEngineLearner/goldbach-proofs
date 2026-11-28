import Mathlib

theorem Conjectures.Cuts.Task0d959ecd730c507b73e49e2c : (∀ (x1 : ℕ) (x2 : Finset (Fin x1 × Fin (4 : ℕ))) (x3 : Fin x1 × Fin (4 : ℕ) → ℕ), Function.Injective x3 → (∀ x5 ∈ x2, {x7 ∈ x2 | x3 x5 < x3 x7}.card ≤ (1 : ℕ)) → x2.card ≤ (2 : ℕ)) := by
  intro n T f hinj hbound
  by_contra h
  push_neg at h
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image T f hne
  have hsub : T.erase a ⊆ {x7 ∈ T | f a < f x7} := by
    intro x hx
    obtain ⟨hxa, hxT⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_filter.mpr ⟨hxT, ?_⟩
    have hle := hmin x hxT
    have hne' : f a ≠ f x := fun hh => hxa (hinj hh).symm
    omega
  have h1 := hbound a ha
  have h2 := Finset.card_le_card hsub
  have h3 : (T.erase a).card = T.card - 1 := Finset.card_erase_of_mem ha
  omega
