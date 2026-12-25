import Conjectures.Bsd.ClosureUpperClutchSinkV1
import Conjectures.Bsd.UpperAcAirClutchToRankUpper

/-!
# `UpperCsAirbudgetFromSupply` — Standalone Package for `L-bsd-upper-cs-airbudget-from-supply`

Proves `Conjectures.Bsd.UpperClutchSinkV1.CsAirBudgetFromSupply` in 3 lines
from merged `Conjectures.Bsd.UpperAcAirClutchToRankUpper`.
Ready to stamp & submit in <1 min once `p463` (`ClosureUpperClutchSinkV1`) merges.
-/

theorem Conjectures.Bsd.UpperCsAirbudgetFromSupply :
    Conjectures.Bsd.UpperClutchSinkV1.CsAirBudgetFromSupply := by
  intro hSupply
  have hAir : Conjectures.Bsd.UpperSweetSpotV1.AirBudgetProducerProp :=
    Conjectures.Bsd.UpperAcAirClutchToRankUpper.2.1 hSupply
  exact ⟨hAir, fun hDel e r hr T hT => hDel e (hAir e) r hr T hT⟩
