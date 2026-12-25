import Mathlib
import Conjectures.Bsd.ClosureLowerSeedBridgeV1

theorem Conjectures.Bsd.LowerLsC03UpBundleGlue : (Conjectures.Bsd.LowerSeedBridgeV1.Glue.LsC03UpBundleGlue) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι U C _ h
    exact h.exists_model U C
  · intro ι U α
    refine ⟨fun f => Filter.Eventually.of_forall fun _ => rfl, ?_, ?_⟩
    · intro f g h
      exact h.mono fun _ e => e.symm
    · intro f g q h₁ h₂
      exact (h₁.and h₂).mono fun _ e => e.1.trans e.2
  · intro ι U f g h h₁ h₂
    exact (h₁.and h₂).mono fun _ e => le_trans e.1 e.2
  · intro ι U s P h
    exact (Filter.eventually_all_finset s).mpr h
