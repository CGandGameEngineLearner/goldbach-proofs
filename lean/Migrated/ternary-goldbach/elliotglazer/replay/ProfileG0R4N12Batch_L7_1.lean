import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R4N12Batch_L1_2
import ProfileG0R4N12Batch_L1_3
import ProfileG0R4N12Batch_L3_2
import ProfileG0R4N12Batch_L5_1
import ProfileG0R4N12Batch_L6_0
open ScaledGrid
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R4N12
open ScaledGrid ExpLookup
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R4N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar12 : (profilePriceExpr 1 false).real (fun i => val (v12 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked12 184 (by decide +kernel) _ ProfileTape1positive.formula cap12
theorem scalar13 : (profilePriceExpr 1 false).real (fun i => val (v13 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked13 184 (by decide +kernel) _ ProfileTape1positive.formula cap13
theorem scalar14 : (profilePriceExpr 1 false).real (fun i => val (v14 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked14 184 (by decide +kernel) _ ProfileTape1positive.formula cap14
theorem scalar15 : (profilePriceExpr 1 false).real (fun i => val (v15 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked15 184 (by decide +kernel) _ ProfileTape1positive.formula cap15
end ProfileG0R4N12
