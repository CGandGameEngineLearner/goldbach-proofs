import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R28N12Batch_L1_2
import ProfileG0R28N12Batch_L1_3
import ProfileG0R28N12Batch_L3_2
import ProfileG0R28N12Batch_L5_1
import ProfileG0R28N12Batch_L6_0
open ScaledGrid
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R28N12
open ScaledGrid ExpLookup
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R28N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar36 : (profilePriceExpr 1 false).real (fun i => val (v36 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked36 184 (by decide +kernel) _ ProfileTape1positive.formula cap36
theorem scalar37 : (profilePriceExpr 1 false).real (fun i => val (v37 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked37 184 (by decide +kernel) _ ProfileTape1positive.formula cap37
theorem scalar38 : (profilePriceExpr 1 false).real (fun i => val (v38 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked38 184 (by decide +kernel) _ ProfileTape1positive.formula cap38
theorem scalar39 : (profilePriceExpr 1 false).real (fun i => val (v39 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked39 184 (by decide +kernel) _ ProfileTape1positive.formula cap39
end ProfileG0R28N12
