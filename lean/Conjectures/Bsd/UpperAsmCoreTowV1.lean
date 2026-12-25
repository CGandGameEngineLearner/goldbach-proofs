import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyCoreV1

theorem Conjectures.Bsd.UpperAsmCoreTowV1 : (Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreTowProp) := by
  refine ⟨fun h1 h2 => ⟨by linarith, h2⟩, ?_⟩
  intro r G d q fuel lossVal _ _ _
  exact ⟨_, le_rfl⟩
