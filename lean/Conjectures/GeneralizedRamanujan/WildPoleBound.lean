import Mathlib

theorem Conjectures.GeneralizedRamanujan.WildPoleBound : (by
  classical
  exact ∀ (K V P H : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup P] [Module K P] [FiniteDimensional K P] [AddCommGroup H] [Module K H] (p : V →ₗ[K] P) (q : V →ₗ[K] H), LinearMap.ker p ≤ LinearMap.ker q → Function.Surjective q → Module.Finite K H ∧ Module.finrank K H ≤ Module.finrank K P) := by
  intro K V P H _ _ _ _ _ _ _ _ p q hk hq
  let e := p.quotKerEquivRange
  let f := (LinearMap.ker p).liftQ q hk
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  letI : Module.Finite K (V ⧸ LinearMap.ker p) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  refine ⟨Module.Finite.of_surjective f hf, ?_⟩
  calc
    Module.finrank K H ≤ Module.finrank K (V ⧸ LinearMap.ker p) :=
      LinearMap.finrank_le_finrank_of_surjective hf
    _ = Module.finrank K (LinearMap.range p) := e.finrank_eq
    _ ≤ Module.finrank K P := Submodule.finrank_le _
