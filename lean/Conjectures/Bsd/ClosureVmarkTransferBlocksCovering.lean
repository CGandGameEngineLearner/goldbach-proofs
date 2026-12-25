import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferBlocksCovering : (∀ (c : Conjectures.Bsd.SeedC03.Color) (t : Finset ℕ), (∀ i ∈ t, Conjectures.Bsd.SeedC03.color i = c) → ∃ z l r : Finset ℕ, Disjoint z (l ∪ r) ∧ Disjoint l r ∧ z.card = l.card ∧ l.card = r.card ∧ 2 ≤ z.card ∧ (∀ i ∈ z, Conjectures.Bsd.SeedC03.color i = c) ∧ (∀ i ∈ l ∪ r, Conjectures.Bsd.SeedC03.color i = c) ∧ t ⊆ r) := by
  intro c t hc
  let p : Set ℕ := {i | Conjectures.Bsd.SeedC03.color i = c}
  have hp : p.Infinite :=
    Set.infinite_coe_iff.mp (inferInstanceAs (Infinite {i : ℕ // Conjectures.Bsd.SeedC03.color i = c}))
  obtain ⟨u, hu, nu⟩ := hp.exists_subset_card_eq 2
  let r := t ∪ u
  obtain ⟨l, hl, nl⟩ := (hp.sdiff r.finite_toSet).exists_subset_card_eq r.card
  obtain ⟨z, hz, nz⟩ := (hp.sdiff (l ∪ r).finite_toSet).exists_subset_card_eq l.card
  refine ⟨z, l, r, Finset.disjoint_left.mpr fun _ h => (hz h).2,
    Finset.disjoint_left.mpr fun _ h => (hl h).2, nz, nl, ?_,
    fun _ h => (hz h).1, ?_, Finset.subset_union_left⟩
  · rw [nz, nl, ← nu]
    exact Finset.card_le_card Finset.subset_union_right
  · intro i h
    rcases Finset.mem_union.mp h with h | h
    · exact (hl h).1
    rcases Finset.mem_union.mp h with h | h
    · exact hc _ h
    · exact hu h
