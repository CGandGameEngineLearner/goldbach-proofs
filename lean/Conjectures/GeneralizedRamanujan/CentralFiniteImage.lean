import Mathlib

theorem Conjectures.GeneralizedRamanujan.CentralFiniteImage : (by
  classical
  exact ∀ (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G] (H : Type) [Group H] [TopologicalSpace H] [DiscreteTopology H] (χ : G →* H), Continuous χ → (Set.range χ).Finite ∧ ∃ n : ℕ, 0 < n ∧ ∀ g, χ g ^ n=1) := by
  intro G _ _ _ H _ _ _ χ hχ
  have h : (Set.range χ).Finite := isCompact_iff_finite.mp (isCompact_range hχ)
  let _ : Finite χ.range := h.to_subtype
  refine ⟨h, Nat.card χ.range, Nat.card_pos, fun g => ?_⟩
  have e : (χ.rangeRestrict g) ^ Nat.card χ.range = 1 := pow_card_eq_one'
  exact congrArg (fun a : χ.range => (a : H)) e
