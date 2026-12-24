import Mathlib
import Conjectures.Bsd.ClosureBridgeShaMega
import Conjectures.Bsd.BridgeShaCohomToRational

theorem Conjectures.Bsd.BridgeShaSeedMegaToRational : (Conjectures.Bsd.BridgeShaMega.SeedMegaToRationalBridge) := by
  intro pads approx _ _ step impossible
  have := pads.pads
  exact Conjectures.Bsd.BridgeShaCohomToRational
    (step.reduceToSeed approx.approx impossible)
