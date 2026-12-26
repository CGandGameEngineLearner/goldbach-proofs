import Mathlib

theorem Conjectures.GeneralizedRamanujan.MonodromyImageQuotient : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (N : Module.End ℂ V) (c : ℂ), T*N=c • (N*T) → ∃ e : (V ⧸ LinearMap.ker N) ≃ₗ[ℂ] LinearMap.range N, (∀ x, (e (Submodule.mkQ (LinearMap.ker N) x)).val=N x) ∧ ∀ x, T (e (Submodule.mkQ (LinearMap.ker N) x)).val=c • (e (Submodule.mkQ (LinearMap.ker N) (T x))).val) := by
  classical
  intro V _ _ T N c h
  refine ⟨LinearMap.quotKerEquivRange N, ?_, ?_⟩
  · intro x
    exact LinearMap.quotKerEquivRange_apply_mk N x
  · intro x
    change T (N x) = c • N (T x)
    have hx := congrArg (fun f : Module.End ℂ V => f x) h
    simpa using hx
