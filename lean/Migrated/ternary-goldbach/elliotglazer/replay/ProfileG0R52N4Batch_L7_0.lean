import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R52N4Batch_L1_0
import ProfileG0R52N4Batch_L1_1
import ProfileG0R52N4Batch_L3_0
import ProfileG0R52N4Batch_L5_0
import ProfileG0R52N4Batch_L6_0
open ScaledGrid
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R52N4
open ScaledGrid ExpLookup
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R52N4
open ScaledGrid GoldbachEnergy
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar52 : (profilePriceExpr 1 false).real (fun i => val (v52 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked52 184 (by decide +kernel) _ ProfileTape1positive.formula cap52
theorem scalar53 : (profilePriceExpr 1 false).real (fun i => val (v53 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked53 184 (by decide +kernel) _ ProfileTape1positive.formula cap53
theorem scalar54 : (profilePriceExpr 1 false).real (fun i => val (v54 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked54 184 (by decide +kernel) _ ProfileTape1positive.formula cap54
theorem scalar55 : (profilePriceExpr 1 false).real (fun i => val (v55 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked55 184 (by decide +kernel) _ ProfileTape1positive.formula cap55
end ProfileG0R52N4
