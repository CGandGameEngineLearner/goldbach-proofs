import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ProfileTape2touching
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileTape2touchingFormula
import ProfileNumbers
import ProfileG1R0N12Batch_L1_0
import ProfileG1R0N12Batch_L1_1
import ProfileG1R0N12Batch_L1_2
import ProfileG1R0N12Batch_L3_0
import ProfileG1R0N12Batch_L3_1
import ProfileG1R0N12Batch_L5_0
import ProfileG1R0N12Batch_L5_1
import ProfileG1R0N12Batch_L6_0
open ScaledGrid
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R0N12
open ScaledGrid ExpLookup
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R0N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar0 : (profilePriceExpr 2 true).real (fun i => val (v0 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked0 215 (by decide +kernel) _ ProfileTape2touching.formula cap0
theorem scalar1 : (profilePriceExpr 2 false).real (fun i => val (v1 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked1 224 (by decide +kernel) _ ProfileTape2positive.formula cap1
theorem scalar2 : (profilePriceExpr 1 false).real (fun i => val (v2 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked2 184 (by decide +kernel) _ ProfileTape1positive.formula cap2
theorem scalar3 : (profilePriceExpr 1 false).real (fun i => val (v3 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked3 184 (by decide +kernel) _ ProfileTape1positive.formula cap3
theorem scalar4 : (profilePriceExpr 2 false).real (fun i => val (v4 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked4 224 (by decide +kernel) _ ProfileTape2positive.formula cap4
theorem scalar5 : (profilePriceExpr 1 false).real (fun i => val (v5 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked5 184 (by decide +kernel) _ ProfileTape1positive.formula cap5
theorem scalar6 : (profilePriceExpr 1 false).real (fun i => val (v6 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked6 184 (by decide +kernel) _ ProfileTape1positive.formula cap6
theorem scalar7 : (profilePriceExpr 1 false).real (fun i => val (v7 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked7 184 (by decide +kernel) _ ProfileTape1positive.formula cap7
end ProfileG1R0N12
