import Mathlib

theorem Conjectures.CenterManuscripts.SectionRestrictionRank : (by
  classical
  exact ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n m : ℕ) (f : V →ₗ[K] (Fin m → K)), Module.finrank K V = n → m < n → Module.finrank K (LinearMap.ker f) = n - m → Function.Surjective f) := by
  intro K V _ _ _ _ n m f hn hmn hd
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi, Fintype.card_fin]
  have hr := f.finrank_range_add_finrank_ker
  omega
