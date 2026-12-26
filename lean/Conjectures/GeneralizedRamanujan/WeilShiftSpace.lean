import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Basic.Complex.Basic

theorem Conjectures.GeneralizedRamanujan.WeilShiftSpace : (by
  classical
  exact ∀ (G : Type) [Group G] (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (w : G →* ℂ), ∃ L : Submodule ℂ (Module.End ℂ V), (∀ N, (N ∈ L ↔ ∀ g, ρ g*N=w g • (N*ρ g))) ∧ ∀ (u : V ≃ₗ[ℂ] V), (∀ g, Commute u.toLinearMap (ρ g)) → ∀ N ∈ L, u.toLinearMap*N*u.symm.toLinearMap ∈ L) := by
  -- Volume 2 V1, 02-local-parameters/paper.md#L39. Weil shift and centralizer action.
  intro G _ V _ _ ρ w
  let S : Set (Module.End ℂ V) := {N | ∀ g, ρ g * N = w g • (N * ρ g)}
  have hA : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x + y ∈ S := by
    intro x y hx hy g
    rw [mul_add, add_mul, smul_add, hx g, hy g]
  have hZ : 0 ∈ S := by
    intro g
    rw [mul_zero, zero_mul, smul_zero]
  have hS : ∀ (r : ℂ) (x : Module.End ℂ V), x ∈ S → r • x ∈ S := by
    intro r x hx g
    rw [mul_smul_comm, smul_mul_assoc, hx g, smul_comm r]
  refine ⟨⟨⟨⟨S, fun hx hy => hA hx hy⟩, hZ⟩, hS⟩, fun _ => Iff.rfl, ?_⟩
  intro u hu N hN g
  have hc (x : V) : u (ρ g x) = ρ g (u x) :=
    DFunLike.congr_fun (hu g).eq x
  have hd (x : V) : ρ g (u.symm x) = u.symm (ρ g x) := by
    apply u.injective
    rw [hc, u.apply_symm_apply, u.apply_symm_apply]
  have he (x : V) : ρ g (N x) = w g • N (ρ g x) :=
    DFunLike.congr_fun (hN g) x
  apply LinearMap.ext
  intro x
  change ρ g (u (N (u.symm x))) = w g • u (N (u.symm (ρ g x)))
  rw [← hc, he, hd, map_smul]
