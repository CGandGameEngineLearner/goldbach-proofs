import Mathlib

theorem Conjectures.MolsTen.ErdosGallaiSubsetInequality : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)), (∀ x y : Fin n, adj x y = adj y x) → (∀ x : Fin n, adj x x = false) → (∑ i ∈ S, (Finset.univ.filter (fun j => adj i j = true)).card) ≤ S.card * (S.card - 1) + ∑ j ∈ Finset.univ \ S, min (Finset.univ.filter (fun i => adj j i = true)).card S.card := by
  intro n adj S hsymm hirr
  classical
  set deg : Fin n → ℕ :=
    fun i => (Finset.univ.filter (fun j => adj i j = true)).card with hdeg
  have hsplit : ∀ i : Fin n,
      deg i = (S.filter (fun j => adj i j = true)).card
        + ((Finset.univ \ S).filter (fun j => adj i j = true)).card := by
    intro i
    rw [hdeg]
    simp only []
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun j => j ∈ S)
    -- Partition the neighbour set according to membership in S.
    have hpart : Finset.univ.filter (fun j => adj i j = true)
        = (S.filter (fun j => adj i j = true))
          ∪ ((Finset.univ \ S).filter (fun j => adj i j = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hj
        by_cases hjS : j ∈ S
        · exact Or.inl ⟨hjS, hj⟩
        · exact Or.inr ⟨hjS, hj⟩
      · rintro (⟨-, hj⟩ | ⟨-, hj⟩) <;> exact hj
    have hdisj : Disjoint (S.filter (fun j => adj i j = true))
        ((Finset.univ \ S).filter (fun j => adj i j = true)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have hjS : j ∈ S := (Finset.mem_filter.mp hj1).1
      have hjnot : j ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj2).1).2
      exact hjnot hjS
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hinside : ∀ i ∈ S,
      (S.filter (fun j => adj i j = true)).card ≤ S.card - 1 := by
    intro i hi
    have hsub : S.filter (fun j => adj i j = true) ⊆ S.erase i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_erase]
      refine ⟨?_, hj.1⟩
      intro hji
      subst hji
      rw [hirr j] at hj
      exact absurd hj.2 (by simp)
    calc (S.filter (fun j => adj i j = true)).card
        ≤ (S.erase i).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hi
  have hcross : (∑ i ∈ S, ((Finset.univ \ S).filter
        (fun j => adj i j = true)).card)
      ≤ ∑ j ∈ Finset.univ \ S, min (deg j) S.card := by
    have hexpand : ∀ i : Fin n,
        ((Finset.univ \ S).filter (fun j => adj i j = true)).card
          = ∑ j ∈ Finset.univ \ S, (if adj i j = true then 1 else 0) := by
      intro i
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun i _ => hexpand i), Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    have hcount : (∑ i ∈ S, (if adj i j = true then 1 else 0))
        = (S.filter (fun i => adj i j = true)).card := by
      rw [Finset.card_filter]
    rw [hcount]
    apply le_min
    · -- Neighbours of j inside S are neighbours of j.
      have hsub : S.filter (fun i => adj i j = true)
          ⊆ Finset.univ.filter (fun i => adj j i = true) := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ i, by rw [hsymm j i]; exact hi.2⟩
      calc (S.filter (fun i => adj i j = true)).card
          ≤ (Finset.univ.filter (fun i => adj j i = true)).card :=
            Finset.card_le_card hsub
        _ = deg j := rfl
    · exact Finset.card_filter_le S _
  calc (∑ i ∈ S, deg i)
      = (∑ i ∈ S, (S.filter (fun j => adj i j = true)).card)
        + ∑ i ∈ S, ((Finset.univ \ S).filter
            (fun j => adj i j = true)).card := by
        rw [Finset.sum_congr rfl (fun i _ => hsplit i),
          Finset.sum_add_distrib]
    _ ≤ S.card * (S.card - 1)
        + ∑ j ∈ Finset.univ \ S, min (deg j) S.card := by
        apply Nat.add_le_add _ hcross
        calc (∑ i ∈ S, (S.filter (fun j => adj i j = true)).card)
            ≤ ∑ _i ∈ S, (S.card - 1) :=
              Finset.sum_le_sum (fun i hi => hinside i hi)
          _ = S.card * (S.card - 1) := by
              rw [Finset.sum_const, smul_eq_mul]
