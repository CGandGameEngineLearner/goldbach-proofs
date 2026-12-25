import Conjectures.Bsd.ClosurePatchUpperBalletAirV4.BalletV4
import Conjectures.Bsd.ClosurePatchUpperBalletAirV4.AirV4

/-!
Clean stitch definition combining the faithful V4 Ballet and AirBudget
interfaces (all 5 audited export bugs fixed verbatim from openai/math).

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
No extra public theorems, lemmas, or typeclass instances are declared.
-/

noncomputable section

namespace Conjectures.Bsd.PatchUpperBalletAirV4.Stitch

open Conjectures.Bsd.PatchUpperBalletAirV4

/-- Faithful V4 Ballet + AirBudget bundle replacing the broken
`PatchUpperFaithfulV2.Stitch.BalletAndAirBudgetV2`. -/
def BalletAndAirBudgetV4 : Prop :=
  BalletV4.BalletRunTheoremV4 ∧
  BalletV4.BalletPerformanceOfRunV4 ∧
  Air.AirBudgetDeliversCellTestsV4

end Conjectures.Bsd.PatchUpperBalletAirV4.Stitch
