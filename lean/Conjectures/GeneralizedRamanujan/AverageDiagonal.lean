import Mathlib

theorem Conjectures.GeneralizedRamanujan.AverageDiagonal : (by
  classical
  exact ∀ (G : Type) [Group G] (K : Subgroup G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (P : Module.End ℂ V), (∀ k ∈ K, ∀ v, P (ρ k v)=P v) → ∀ (a g k : G), k ∈ K → ∀ v, P (ρ ((a*g*k)⁻¹) (ρ a v))=P (ρ (g⁻¹) v)) := by
  intro G _ K V _ _ ρ P h a g k hk v
  rw [← mul_apply_eq_comp (ρ (a*g*k)⁻¹) (ρ a), ← map_mul, show (a*g*k)⁻¹*a = k⁻¹*g⁻¹ by group,
    map_mul, mul_apply_eq_comp, h _ (K.inv_mem hk)]
