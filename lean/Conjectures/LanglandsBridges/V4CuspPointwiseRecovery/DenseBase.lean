import Mathlib
namespace CPR

set_option maxHeartbeats 400000 in
theorem jacobi (M : Type) [AddCommGroup M] [Module ℂ M]
    (R : Type) [Ring R] [Algebra ℂ R] [Module R M] [IsScalarTower ℂ R M] [IsSimpleModule R M]
    (v : M) (hv : v ≠ 0)
    (U : Submodule ℂ M) [FiniteDimensional ℂ U]
    (hu : ∀ e : Module.End R M, e v ∈ U)
    (T : Module.End ℂ M) (s : Finset M) :
    ∃ r : R, ∀ m ∈ s, T m = r • m := by
  classical
  let eval : Module.End R M →ₗ[ℂ] M :=
    { toFun := fun f => f v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective (eval.codRestrict U hu) := by
    intro a b h
    have e : a v = b v := congrArg Subtype.val h
    ext x
    obtain ⟨r, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective R hv x
    change a (r • v) = b (r • v)
    rw [map_smul, map_smul, e]
  letI : Module.Finite ℂ (Module.End R M) := Module.Finite.of_injective _ hi
  have surj : Function.Surjective (algebraMap ℂ (Module.End R M)) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2
  let t : Module.End (Module.End R M) M :=
    { toFun := T
      map_add' := fun _ _ => map_add T _ _
      map_smul' := by
        intro r x
        obtain ⟨c,rfl⟩ := surj r
        change T (c • x) = c • T x
        exact map_smul T c x }
  exact jacobson_density t s
end CPR