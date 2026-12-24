import Mathlib

theorem Conjectures.CenterManuscripts.MazurGroupShapes : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let G := E.toAffine.Point; let T := {P : G | ∃ n : ℕ, 0 < n ∧ n • P = 0}; ( (∃ n : ℕ, 0 < n ∧ (n ≤ 10 ∨ n = 12) ∧ Nonempty (T ≃ ZMod n)) ∨ (∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ∧ Nonempty (T ≃ (ZMod 2 × ZMod (2*m)))) ) → T.Finite ∧ T.ncard ≤ 16) := by
  classical
  intro E _ G T h
  rcases h with ⟨n, hn_pos, hn_le, ⟨e⟩⟩ | ⟨m, hm1, hm4, ⟨e⟩⟩
  · have : NeZero n := ⟨hn_pos.ne'⟩
    let : Fintype T := Fintype.ofEquiv (ZMod n) e.symm
    refine ⟨Set.toFinite T, ?_⟩
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_congr e, ZMod.card]
    omega
  · have : NeZero (2 * m) := ⟨by omega⟩
    let : Fintype T := Fintype.ofEquiv (ZMod 2 × ZMod (2 * m)) e.symm
    refine ⟨Set.toFinite T, ?_⟩
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_congr e,
      Fintype.card_prod, ZMod.card, ZMod.card]
    omega
