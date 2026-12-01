import DirectSound
import ProfileG3R12N9Entries
import ProfileTape16positiveFormula
import ProfileNumbers
open ScaledGrid GoldbachEnergy
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem scalar20 : (profilePriceExpr 16 false).real (fun i => val (v20 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked20 656 (by decide +kernel) _ ProfileTape16positive.formula cap20
end ProfileG3R12N9
