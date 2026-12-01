import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R16N12Batch_L1_0
import ProfileG0R16N12Batch_L1_1
import ProfileG0R16N12Batch_L1_2
import ProfileG0R16N12Batch_L3_0
import ProfileG0R16N12Batch_L3_1
import ProfileG0R16N12Batch_L5_0
import ProfileG0R16N12Batch_L5_1
import ProfileG0R16N12Batch_L6_0
open ScaledGrid
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R16N12
open ScaledGrid ExpLookup
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R16N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar16 : (profilePriceExpr 1 false).real (fun i => val (v16 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked16 184 (by decide +kernel) _ ProfileTape1positive.formula cap16
theorem scalar17 : (profilePriceExpr 1 false).real (fun i => val (v17 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked17 184 (by decide +kernel) _ ProfileTape1positive.formula cap17
theorem scalar18 : (profilePriceExpr 1 false).real (fun i => val (v18 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked18 184 (by decide +kernel) _ ProfileTape1positive.formula cap18
theorem scalar19 : (profilePriceExpr 1 false).real (fun i => val (v19 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked19 184 (by decide +kernel) _ ProfileTape1positive.formula cap19
theorem scalar20 : (profilePriceExpr 1 false).real (fun i => val (v20 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked20 184 (by decide +kernel) _ ProfileTape1positive.formula cap20
theorem scalar21 : (profilePriceExpr 1 false).real (fun i => val (v21 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked21 184 (by decide +kernel) _ ProfileTape1positive.formula cap21
theorem scalar22 : (profilePriceExpr 1 false).real (fun i => val (v22 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked22 184 (by decide +kernel) _ ProfileTape1positive.formula cap22
theorem scalar23 : (profilePriceExpr 1 false).real (fun i => val (v23 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked23 184 (by decide +kernel) _ ProfileTape1positive.formula cap23
end ProfileG0R16N12
