import Mathlib

theorem Conjectures.MolsTen.ResidualDerivedDesignParameters : ∀ (α : Type) [Fintype α] [DecidableEq α] (blocks : Finset (Finset α)) (B0 : Finset α) (v k lam : ℕ), Fintype.card α = v → B0 ∈ blocks → (∀ B ∈ blocks, B.card = k) → (∀ B ∈ blocks, B ≠ B0 → (B ∩ B0).card = lam) → (Finset.univ \ B0).card = v - k ∧ (blocks.erase B0).card = blocks.card - 1 ∧ ∀ B ∈ blocks, B ≠ B0 → (B \ B0).card = k - lam := by
  intro α _ _ blocks B0 v k lam hv hB0 hcard hinter
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (Finset.univ \ B0).card + B0.card = Fintype.card α := by
      have h2 := Finset.card_sdiff_add_card (s := (Finset.univ : Finset α)) (t := B0)
      simpa using h2
    rw [hcard B0 hB0, hv] at h1
    omega
  · exact Finset.card_erase_of_mem hB0
  · intro B hB hne
    have h1 : (B \ B0).card + (B ∩ B0).card = B.card :=
      Finset.card_sdiff_add_card_inter B B0
    rw [hinter B hB hne, hcard B hB] at h1
    omega
