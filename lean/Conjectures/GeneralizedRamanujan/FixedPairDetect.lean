import Mathlib


theorem Conjectures.GeneralizedRamanujan.FixedPairDetect : (by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℚ V] (ρ : G →* Module.End ℚ V) (W : Type) [AddCommGroup W] [Module ℚ W] (σ : G →* Module.End ℚ W) (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ), (∀ g x y, B (ρ g x) (σ g y)=B x y) → (∀ x, x ≠ 0 → ∃ y, B x y ≠ 0) → ∀ x, x ≠ 0 → (∀ g, ρ g x=x) → ∃ y, (∀ g, σ g y=y) ∧ B x y=1) := by
  intro G _ _ V _ _ ρ W _ _ σ B h nd x xn hx
  obtain ⟨y, hy⟩ := nd x xn
  let z := ∑ g : G, σ g y
  have hz (k : G) : σ k z = z := by
    unfold z
    rw [map_sum]
    simp_rw [← Module.End.mul_apply, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft k) (fun g => σ g y)
  have aux (g : G) : B x (σ g y) = B x y := by
    simpa only [hx] using h g x y
  have ne : B x z ≠ 0 := by
    simp [z, aux, hy, Fintype.card_ne_zero]
  refine ⟨(B x z)⁻¹ • z, fun k => by rw [map_smul, hz], ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ne]
