import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R73N12Batch_L1_2
import ProfileG1R73N12Batch_L1_3
import ProfileG1R73N12Batch_L3_2
import ProfileG1R73N12Batch_L5_1
import ProfileG1R73N12Batch_L6_0
open ScaledGrid
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R73N12
open ScaledGrid ExpLookup
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R73N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar81 : (profilePriceExpr 1 false).real (fun i => val (v81 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked81 184 (by decide +kernel) _ ProfileTape1positive.formula cap81
theorem scalar82 : (profilePriceExpr 1 false).real (fun i => val (v82 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked82 184 (by decide +kernel) _ ProfileTape1positive.formula cap82
theorem scalar83 : (profilePriceExpr 1 false).real (fun i => val (v83 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked83 184 (by decide +kernel) _ ProfileTape1positive.formula cap83
theorem scalar84 : (profilePriceExpr 1 false).real (fun i => val (v84 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked84 184 (by decide +kernel) _ ProfileTape1positive.formula cap84
end ProfileG1R73N12
