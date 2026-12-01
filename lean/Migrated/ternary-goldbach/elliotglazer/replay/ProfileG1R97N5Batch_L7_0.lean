import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R97N5Batch_L1_0
import ProfileG1R97N5Batch_L1_1
import ProfileG1R97N5Batch_L3_0
import ProfileG1R97N5Batch_L5_0
import ProfileG1R97N5Batch_L6_0
open ScaledGrid
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R97N5
open ScaledGrid ExpLookup
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R97N5
open ScaledGrid GoldbachEnergy
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar97 : (profilePriceExpr 1 false).real (fun i => val (v97 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked97 184 (by decide +kernel) _ ProfileTape1positive.formula cap97
theorem scalar98 : (profilePriceExpr 1 false).real (fun i => val (v98 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked98 184 (by decide +kernel) _ ProfileTape1positive.formula cap98
theorem scalar99 : (profilePriceExpr 1 false).real (fun i => val (v99 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked99 184 (by decide +kernel) _ ProfileTape1positive.formula cap99
theorem scalar100 : (profilePriceExpr 1 false).real (fun i => val (v100 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked100 184 (by decide +kernel) _ ProfileTape1positive.formula cap100
theorem scalar101 : (profilePriceExpr 1 false).real (fun i => val (v101 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked101 184 (by decide +kernel) _ ProfileTape1positive.formula cap101
end ProfileG1R97N5
