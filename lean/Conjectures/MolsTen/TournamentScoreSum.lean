import Mathlib

theorem Conjectures.MolsTen.TournamentScoreSum : ∀ (α : Type) [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R], (∀ x : α, ¬ R x x) → (∀ x y : α, x ≠ y → (R x y ∧ ¬ R y x) ∨ (R y x ∧ ¬ R x y)) → 2 * ∑ x : α, (Finset.univ.filter (R x)).card = Fintype.card α * (Fintype.card α - 1) := by
  intro α _ _ R _ hirr hpair
  classical
  have hpoint : ∀ x : α, (Finset.univ.filter (R x)).card +
      (Finset.univ.filter (fun y => R y x)).card = Fintype.card α - 1 := by
    intro x
    have hunion : Finset.univ.filter (R x) ∪ Finset.univ.filter (fun y => R y x)
        = Finset.univ.erase x := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, ne_eq]
      constructor
      · rintro (h | h)
        · refine ⟨fun hyx => hirr x ?_, trivial⟩
          rw [hyx] at h; exact h
        · refine ⟨fun hyx => hirr x ?_, trivial⟩
          rw [hyx] at h; exact h
      · rintro ⟨hyx, -⟩
        rcases hpair x y (Ne.symm hyx) with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
    have hdisj : Disjoint (Finset.univ.filter (R x))
        (Finset.univ.filter (fun y => R y x)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      by_cases hyx : y = x
      · subst hyx; exact hirr _ hy1
      · rcases hpair x y (Ne.symm hyx) with ⟨-, h⟩ | ⟨-, h⟩
        · exact h hy2
        · exact h hy1
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem
      (Finset.mem_univ x), Finset.card_univ] at h
    exact h
  have hswap : ∑ x : α, (Finset.univ.filter (fun y => R y x)).card
      = ∑ x : α, (Finset.univ.filter (R x)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum : ∑ x : α, ((Finset.univ.filter (R x)).card +
      (Finset.univ.filter (fun y => R y x)).card)
      = Fintype.card α * (Fintype.card α - 1) := by
    simp_rw [hpoint]
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Finset.sum_add_distrib, hswap] at hsum
  omega
