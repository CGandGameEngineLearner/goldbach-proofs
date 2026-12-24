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

/-- Only the rank parameter, angles, signs and untwisted condition of
the environment enter the change of the test provider. -/
theorem WindowTransfer.provider (tests : ErUpperMegaA.HW.Tests)
    (matchEnv : Adapters.SeedEnvToErAEnv) : Frozen.HwTestsProvider := by
  intro e r hr T hT
  obtain ⟨env, rank, angles, signs, untwisted⟩ := matchEnv e
  have ok : r = 0 ∨ r = env.r ∧ env.Untwisted := by
    rwa [rank, untwisted]
  obtain ⟨S, sub, cofin, cells⟩ := tests env r ok T hT
  rw [angles, signs] at cells
  exact ⟨S, sub, cofin, WindowTransfer.transfer cells⟩

theorem Conjectures.Bsd.BridgeUpperHwTestsProvider : (Conjectures.Bsd.BridgeUpperMega.Adapters.StitchToFrozenHwTestsProvider) := by
  intro _ ballet circuit clean fold runway prism left right pnt coupons finish desk activate env matchEnv
  have tests := BridgeUpperRcBalletAndSqvfToErA ballet circuit clean fold runway prism
    left right pnt coupons finish desk activate env
  exact WindowTransfer.provider tests matchEnv
