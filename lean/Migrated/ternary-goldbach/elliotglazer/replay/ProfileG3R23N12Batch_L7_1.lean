import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape1positive
import ProfileTape4positive
import ProfileTape8positive
import ScaledEntries
import DirectSound
import ProfileTape16positiveFormula
import ProfileTape1positiveFormula
import ProfileTape4positiveFormula
import ProfileTape8positiveFormula
import ProfileNumbers
import ProfileG3R23N12Batch_L1_2
import ProfileG3R23N12Batch_L1_3
import ProfileG3R23N12Batch_L3_2
import ProfileG3R23N12Batch_L5_1
import ProfileG3R23N12Batch_L6_0
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG3R23N12
open ScaledGrid ExpLookup
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG3R23N12
open ScaledGrid GoldbachEnergy
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar31 : (profilePriceExpr 1 false).real (fun i => val (v31 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked31 184 (by decide +kernel) _ ProfileTape1positive.formula cap31
theorem scalar32 : (profilePriceExpr 1 false).real (fun i => val (v32 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked32 184 (by decide +kernel) _ ProfileTape1positive.formula cap32
theorem scalar33 : (profilePriceExpr 1 false).real (fun i => val (v33 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked33 184 (by decide +kernel) _ ProfileTape1positive.formula cap33
theorem scalar34 : (profilePriceExpr 1 false).real (fun i => val (v34 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked34 184 (by decide +kernel) _ ProfileTape1positive.formula cap34
end ProfileG3R23N12
