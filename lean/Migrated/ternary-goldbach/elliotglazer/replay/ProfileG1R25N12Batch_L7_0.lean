import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R25N12Batch_L1_0
import ProfileG1R25N12Batch_L1_1
import ProfileG1R25N12Batch_L1_2
import ProfileG1R25N12Batch_L3_0
import ProfileG1R25N12Batch_L3_1
import ProfileG1R25N12Batch_L5_0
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
theorem scalar25 : (profilePriceExpr 1 false).real (fun i => val (v25 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked25 184 (by decide +kernel) _ ProfileTape1positive.formula cap25
theorem scalar26 : (profilePriceExpr 1 false).real (fun i => val (v26 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked26 184 (by decide +kernel) _ ProfileTape1positive.formula cap26
theorem scalar27 : (profilePriceExpr 1 false).real (fun i => val (v27 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked27 184 (by decide +kernel) _ ProfileTape1positive.formula cap27
theorem scalar28 : (profilePriceExpr 1 false).real (fun i => val (v28 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked28 184 (by decide +kernel) _ ProfileTape1positive.formula cap28
theorem scalar29 : (profilePriceExpr 1 false).real (fun i => val (v29 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked29 184 (by decide +kernel) _ ProfileTape1positive.formula cap29
theorem scalar30 : (profilePriceExpr 1 false).real (fun i => val (v30 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked30 184 (by decide +kernel) _ ProfileTape1positive.formula cap30
theorem scalar31 : (profilePriceExpr 1 false).real (fun i => val (v31 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked31 184 (by decide +kernel) _ ProfileTape1positive.formula cap31
theorem scalar32 : (profilePriceExpr 1 false).real (fun i => val (v32 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked32 184 (by decide +kernel) _ ProfileTape1positive.formula cap32
end ProfileG1R25N12
