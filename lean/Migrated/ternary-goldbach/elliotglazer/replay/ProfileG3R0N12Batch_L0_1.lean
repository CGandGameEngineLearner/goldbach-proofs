import DirectSound
import ProfileG3R0N12Entries
import ProfileTape16positiveFormula
import ProfileTape2touchingFormula
import ProfileTape8positiveFormula
import ProfileNumbers
open ScaledGrid GoldbachEnergy
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem scalar8 : (profilePriceExpr 8 false).real (fun i => val (v8 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked8 410 (by decide +kernel) _ ProfileTape8positive.formula cap8
theorem scalar9 : (profilePriceExpr 8 false).real (fun i => val (v9 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked9 410 (by decide +kernel) _ ProfileTape8positive.formula cap9
theorem scalar10 : (profilePriceExpr 16 false).real (fun i => val (v10 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked10 656 (by decide +kernel) _ ProfileTape16positive.formula cap10
theorem scalar11 : (profilePriceExpr 16 false).real (fun i => val (v11 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked11 656 (by decide +kernel) _ ProfileTape16positive.formula cap11
end ProfileG3R0N12
