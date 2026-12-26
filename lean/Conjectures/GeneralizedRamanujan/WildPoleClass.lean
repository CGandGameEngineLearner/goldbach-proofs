import Mathlib

theorem Conjectures.GeneralizedRamanujan.WildPoleClass : (by
  classical
  exact ∀ (G : Type) [Group G] (V : Type) [AddCommGroup V] [DistribMulAction G V] (U : AddSubgroup V) (x y : V), (x : V ⧸ U)=(y : V ⧸ U) → ∃ z ∈ U, ∀ g : G, (x-g • x)-(y-g • y)=z-g • z) := by
  intro G _ V _ _ U x y h
  refine ⟨x - y, QuotientAddGroup.eq_iff_sub_mem.mp h, ?_⟩
  intro g
  rw [smul_sub]
  abel
