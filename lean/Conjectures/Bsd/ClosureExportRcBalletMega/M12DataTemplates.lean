import Conjectures.Bsd.ClosureExportRcBalletMega.M11AssemblyTargets

/-!
Non-provider data constructors and sanity definitions for `ClosureExportRcBalletMega`
(zero target theorems and zero upstream provider instances).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.RcBalletMega.Templates

open Conjectures.Bsd.RcBalletMega
open Conjectures.Bsd.RcBalletMega.Cash
open Conjectures.Bsd.RcBalletMega.Ballet
open Conjectures.Bsd.RcBalletMega.Assembly

/-- Default test recipe (`rank = false`, `N = 1`, `η = 1 / 20`). -/
def defaultTestRecipe : Recipe where
  rank := false
  N := 1
  η := 1 / 20
  pos := le_rfl
  test := fun _ => rfl
  jitter := by norm_num
  small := by norm_num
  integer := ⟨10, by norm_num⟩

/-- Default positive strip template (`x = 0`, `ℓ = 1/10`, `m = 1`, `C = 1`, `b = 2000`, `σ = 1`). -/
def defaultStrip : Strip where
  x := 0
  ℓ := 1 / 10
  m := 1
  C := 1
  b := 2000
  σ := 1
  pos := by norm_num
  short := le_rfl
  weight := zero_lt_one
  clip := zero_lt_one
  bank := by norm_num
  sign := Or.inl rfl

/-- Default Cash rational sample (`3 / 2`). -/
def sampleQ : Proof.Q := ⟨3, 0, 1⟩

/-- Default `SharpProtocols.Band` sample (`[1, 3/2]`). -/
def sampleBand : SharpProtocols.Band where
  a := 1
  b := 3 / 2
  pos := zero_lt_one
  le := by norm_num

/-- Summary manifest of the 13 target propositions exported by this bundle. -/
def allTargets : List Prop :=
  [ Targets.CashProofCertSoundness
  , Targets.CashLogMaskBoxSoundness
  , Targets.MoneyFreezeAndEngSoundness
  , Targets.SqAccountAndCashout
  , Targets.BalletBudgetAndStripBounds
  , Targets.BalletRunwayFromFit
  , Targets.BalletPerformanceOfRun
  , Targets.AssemblyPictureLegalAndCost
  , Targets.AssemblyAccountOfScenario
  , Targets.AssemblyDeliverAndSharpAir
  , Targets.AssemblyLedgerAndClutch
  , Targets.AssemblyCabAirBudgetSink
  , Targets.SharpProtocolsKiteSink
  ]

end Conjectures.Bsd.RcBalletMega.Templates
