import Mathlib

theorem Conjectures.Cuts.Refute88d64e7dc5eb6b67a786afac : ¬ (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {x : G // x ^ 3 ≠ 1}) ∧ 4 ≤ Nat.card {x : G // x ^ 3 ≠ 1}) := by
  intro h
  -- The six symmetries of a triangle have class sizes 1, 2, and 3.
  have table :
      ∀ a b : DihedralGroup 3,
      Fintype.card {y : DihedralGroup 3 // ∃ g : DihedralGroup 3, g * a * g⁻¹ = y} =
      Fintype.card {y : DihedralGroup 3 // ∃ g : DihedralGroup 3, g * b * g⁻¹ = y} →
      ∃ g : DihedralGroup 3, g * a * g⁻¹ = b := by decide +kernel
  have size (a : DihedralGroup 3) :
      Nat.card (ConjClasses.mk a).carrier =
      Fintype.card {y : DihedralGroup 3 // ∃ g : DihedralGroup 3, g * a * g⁻¹ = y} := by
    have e : (ConjClasses.mk a).carrier =
        {y : DihedralGroup 3 | ∃ g : DihedralGroup 3, g * a * g⁻¹ = y} :=
      Set.ext fun _ => isConj_iff
    rw [e]
    exact Nat.card_eq_fintype_card
  have distinct : ∀ c d : ConjClasses (DihedralGroup 3),
      Nat.card c.carrier = Nat.card d.carrier → c = d := by
    refine ConjClasses.forall_isConj.mpr fun a => ConjClasses.forall_isConj.mpr fun b => ?_
    rw [size, size, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact table a b
  -- Exactly the three reflections have nonidentity cube.
  have count : Nat.card {x : DihedralGroup 3 // x ^ 3 ≠ 1} = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have lower := (h (DihedralGroup 3) distinct).2
  rw [count] at lower
  exact (by decide : ¬ (4 : ℕ) ≤ 3) lower
