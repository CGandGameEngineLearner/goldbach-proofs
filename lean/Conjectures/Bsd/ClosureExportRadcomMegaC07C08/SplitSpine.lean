import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.UPTensor
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.CohNeutralInst
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.LitCoords
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.ArrMetricLabel

/-!
`Split.Spine`: representation splitting in rank ultralimits of the monster neutral category.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C08/Split/Spine.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.RadcomC06Faithful

/-- Splitting in rank ultralimits of the monster neutral category (`C08/Split/Spine.lean`). -/
class SplitSpine [UPTheory] : Prop where
  splitting (W : Coh) [W.Here] [CohLinear W SeedC03.KB] [W.Dense] [W.Trimmed]
    [W.Scaled] [Monster W]
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U] :
    @RepSplitting (UPP.upSheet U (fun _ => cohN W)) inferInstance inferInstance UPP.instUPTensor

end Conjectures.Bsd.RadcomMegaC07C08
