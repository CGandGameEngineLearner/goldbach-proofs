import Mathlib
import Conjectures.Bsd.ClosureBridgeShaMega
import Conjectures.Bsd.BridgeShaCohomToRational

open Conjectures.Bsd

theorem Conjectures.Bsd.BridgeShaFullAssemblyRational : (
Conjectures.Bsd.BridgeShaMega.FullAssemblyRationalBridge
) := by
  intro _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ transport
  have noSeeds := transport.seed_impossible_transport NsaShaMega.Assembly.ImpossibleTheory.impossible
  exact Conjectures.Bsd.BridgeShaCohomToRational
    (ShaSeedMainMega.main_of_seed_assembly noSeeds)

