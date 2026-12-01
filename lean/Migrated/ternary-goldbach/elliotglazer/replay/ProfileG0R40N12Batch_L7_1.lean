import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R40N12Batch_L1_2
import ProfileG0R40N12Batch_L1_3
import ProfileG0R40N12Batch_L3_2
import ProfileG0R40N12Batch_L5_1
import ProfileG0R40N12Batch_L6_0
open ScaledGrid
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R40N12
open ScaledGrid ExpLookup
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R40N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar48 : (profilePriceExpr 1 false).real (fun i => val (v48 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked48 184 (by decide +kernel) _ ProfileTape1positive.formula cap48
theorem scalar49 : (profilePriceExpr 1 false).real (fun i => val (v49 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked49 184 (by decide +kernel) _ ProfileTape1positive.formula cap49
theorem scalar50 : (profilePriceExpr 1 false).real (fun i => val (v50 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked50 184 (by decide +kernel) _ ProfileTape1positive.formula cap50
theorem scalar51 : (profilePriceExpr 1 false).real (fun i => val (v51 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked51 184 (by decide +kernel) _ ProfileTape1positive.formula cap51
end ProfileG0R40N12
