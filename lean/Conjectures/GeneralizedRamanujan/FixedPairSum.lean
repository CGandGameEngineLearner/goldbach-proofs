import Mathlib

theorem Conjectures.GeneralizedRamanujan.FixedPairSum : (by
  classical
  exact ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℚ V] (ρ : G →* Module.End ℚ V) (W : Type) [AddCommGroup W] [Module ℚ W] (σ : G →* Module.End ℚ W) (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ), (∀ g x y, B (ρ g x) (σ g y)=B x y) → ∀ x, (∀ g, ρ g x=x) → ∀ y, (∀ h, σ h (∑ g, σ g y)=∑ g, σ g y) ∧ B x (∑ g, σ g y)=(Fintype.card G:ℚ)*B x y) := by
  classical
  intro G _ _ V _ _ ρ W _ _ σ B hB x hx y
  refine ⟨fun h => ?_, ?_⟩
  · rw [map_sum]
    have hmul : ∀ g : G, σ h (σ g y) = σ (h * g) y := fun g => by
      rw [map_mul]; rfl
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
  · rw [map_sum]
    have hterm : ∀ g : G, B x (σ g y) = B x y := fun g => by
      have h1 := hB g x y
      rw [hx g] at h1
      exact h1
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
