import Mathlib
import Conjectures.Bsd.ClosureBridgeUpperMega
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureExportErUpperMegaA
import Conjectures.Bsd.ClosureExportHwCoreMega
import Conjectures.Bsd.ClosureExportRcBalletMega
import Conjectures.Bsd.ClosureExportRcSqVfMega
import Conjectures.Bsd.BridgeUpperRcBalletAndSqvfToErA
import Conjectures.Bsd.ClosureErUpperOfHwTests

open Conjectures.Bsd
open Conjectures.Bsd.BridgeUpperMega

/-- The tested arithmetic implication does not need separate existence
of any completed L-function. Each universal conclusion supplies its own L. -/
theorem WindowTransfer.arithmetic (env : ErUpperMegaA.EC.Existence)
    (tests : ErUpperMegaA.HW.Tests) : Frozen.ErArithmeticRoot := by
  intro E hE
  have radial := WindowTransfer.radial env tests E
  refine ⟨?_, ?_, radial⟩
  · intro L hL
    exact (PortErRadialImpliesPair E hE radial ⟨L, hL⟩).1 L hL
  · intro L Λ hΛ
    exact (PortErRadialImpliesPair E hE radial ⟨L, hΛ.1⟩).2 L Λ hΛ

theorem Conjectures.Bsd.BridgeUpperErArithmeticRoot : (Conjectures.Bsd.BridgeUpperMega.Adapters.StitchToFrozenErArithmeticRoot) := by
  intro _ ballet circuit clean fold runway prism left right pnt coupons finish desk activate env
    _ _ _ _ _ _ _ _
  have tests := BridgeUpperRcBalletAndSqvfToErA ballet circuit clean fold runway prism
    left right pnt coupons finish desk activate env
  exact WindowTransfer.arithmetic env tests
