import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L1_0
import ProfileG1R13N12Batch_L1_1
import ProfileG1R13N12Batch_L1_2
import ProfileG1R13N12Batch_L3_0
import ProfileG1R13N12Batch_L3_1
import ProfileG1R13N12Batch_L5_0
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
theorem scalar13 : (profilePriceExpr 1 false).real (fun i => val (v13 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked13 184 (by decide +kernel) _ ProfileTape1positive.formula cap13
theorem scalar14 : (profilePriceExpr 1 false).real (fun i => val (v14 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked14 184 (by decide +kernel) _ ProfileTape1positive.formula cap14
theorem scalar15 : (profilePriceExpr 1 false).real (fun i => val (v15 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked15 184 (by decide +kernel) _ ProfileTape1positive.formula cap15
theorem scalar16 : (profilePriceExpr 1 false).real (fun i => val (v16 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked16 184 (by decide +kernel) _ ProfileTape1positive.formula cap16
theorem scalar17 : (profilePriceExpr 1 false).real (fun i => val (v17 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked17 184 (by decide +kernel) _ ProfileTape1positive.formula cap17
theorem scalar18 : (profilePriceExpr 1 false).real (fun i => val (v18 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked18 184 (by decide +kernel) _ ProfileTape1positive.formula cap18
theorem scalar19 : (profilePriceExpr 1 false).real (fun i => val (v19 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked19 184 (by decide +kernel) _ ProfileTape1positive.formula cap19
theorem scalar20 : (profilePriceExpr 2 false).real (fun i => val (v20 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked20 224 (by decide +kernel) _ ProfileTape2positive.formula cap20
end ProfileG1R13N12
