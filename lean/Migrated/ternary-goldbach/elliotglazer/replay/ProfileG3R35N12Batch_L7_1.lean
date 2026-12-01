import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG3R35N12Batch_L1_2
import ProfileG3R35N12Batch_L1_3
import ProfileG3R35N12Batch_L3_2
import ProfileG3R35N12Batch_L5_1
import ProfileG3R35N12Batch_L6_0
open ScaledGrid
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG3R35N12
open ScaledGrid ExpLookup
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG3R35N12
open ScaledGrid GoldbachEnergy
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar43 : (profilePriceExpr 1 false).real (fun i => val (v43 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked43 184 (by decide +kernel) _ ProfileTape1positive.formula cap43
theorem scalar44 : (profilePriceExpr 1 false).real (fun i => val (v44 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked44 184 (by decide +kernel) _ ProfileTape1positive.formula cap44
theorem scalar45 : (profilePriceExpr 1 false).real (fun i => val (v45 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked45 184 (by decide +kernel) _ ProfileTape1positive.formula cap45
theorem scalar46 : (profilePriceExpr 1 false).real (fun i => val (v46 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked46 184 (by decide +kernel) _ ProfileTape1positive.formula cap46
end ProfileG3R35N12
