import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L1_2
import ProfileG1R13N12Batch_L1_3
import ProfileG1R13N12Batch_L3_2
import ProfileG1R13N12Batch_L5_1
import ProfileG1R13N12Batch_L6_0
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R13N12
open ScaledGrid ExpLookup
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R13N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar21 : (profilePriceExpr 2 false).real (fun i => val (v21 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked21 224 (by decide +kernel) _ ProfileTape2positive.formula cap21
theorem scalar22 : (profilePriceExpr 1 false).real (fun i => val (v22 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked22 184 (by decide +kernel) _ ProfileTape1positive.formula cap22
theorem scalar23 : (profilePriceExpr 1 false).real (fun i => val (v23 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked23 184 (by decide +kernel) _ ProfileTape1positive.formula cap23
theorem scalar24 : (profilePriceExpr 1 false).real (fun i => val (v24 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked24 184 (by decide +kernel) _ ProfileTape1positive.formula cap24
end ProfileG1R13N12
