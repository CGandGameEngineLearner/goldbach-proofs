import Mathlib

theorem Conjectures.CenterManuscripts.SectionTangentChoice : (by
  classical
  exact ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : V →ₗ[K] (Fin 2 → K)), Function.Surjective f → ∀ u : V, f u 0 ≠ 0 → ∃ w : V, f u 0 * f w 1 - f u 1 * f w 0 = 1) := by
  intro K V _ _ _ _ f hf u hu
  obtain ⟨w,hw⟩ := hf ![0, (f u 0)⁻¹]
  refine ⟨w, ?_⟩
  rw [hw]
  change f u 0 * (f u 0)⁻¹ - f u 1 * 0 = 1
  rw [mul_inv_cancel₀ hu, mul_zero, sub_zero]
