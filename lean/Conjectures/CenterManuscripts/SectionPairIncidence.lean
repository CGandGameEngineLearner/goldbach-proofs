import Mathlib

theorem Conjectures.CenterManuscripts.SectionPairIncidence : (by
  classical
  exact ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n : ℕ) (d : V →ₗ[K] K), Module.finrank K V = n → d ≠ 0 → Module.finrank K ((LinearMap.ker d) × (LinearMap.ker d)) + 2 = 2 * n) := by
  intro K V _ _ _ _ n d hn hd
  have ht : LinearMap.range d = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hd)
  have hr := d.finrank_range_add_finrank_ker
  rw [ht, finrank_top, Module.finrank_self] at hr
  rw [Module.finrank_prod]
  omega
