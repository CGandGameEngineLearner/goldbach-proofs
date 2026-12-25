import Mathlib
import Conjectures.Bsd.ClosureShaApproxS4FlatsBridgeV1
import Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux

theorem Conjectures.Bsd.ShaAvS4SeedSmallV1 : (Conjectures.Bsd.ShaApproxS4FlatsBridgeV1.S4SeedSmallProp) := by
  intro _ _ _ _ _ _ _
  exact Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.SmallMod.seedSmallTheory_proof
