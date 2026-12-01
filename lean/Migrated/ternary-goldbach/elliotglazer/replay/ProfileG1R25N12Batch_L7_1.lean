import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R25N12Batch_L1_2
import ProfileG1R25N12Batch_L1_3
import ProfileG1R25N12Batch_L3_2
import ProfileG1R25N12Batch_L5_1
import ProfileG1R25N12Batch_L6_0
open ScaledGrid
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R25N12
open ScaledGrid ExpLookup
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R25N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar33 : (profilePriceExpr 1 false).real (fun i => val (v33 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked33 184 (by decide +kernel) _ ProfileTape1positive.formula cap33
theorem scalar34 : (profilePriceExpr 1 false).real (fun i => val (v34 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked34 184 (by decide +kernel) _ ProfileTape1positive.formula cap34
theorem scalar35 : (profilePriceExpr 1 false).real (fun i => val (v35 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked35 184 (by decide +kernel) _ ProfileTape1positive.formula cap35
theorem scalar36 : (profilePriceExpr 1 false).real (fun i => val (v36 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked36 184 (by decide +kernel) _ ProfileTape1positive.formula cap36
end ProfileG1R25N12
