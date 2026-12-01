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
import ProfileG3R23N12Batch_L1_0
import ProfileG3R23N12Batch_L1_1
import ProfileG3R23N12Batch_L1_2
import ProfileG3R23N12Batch_L3_0
import ProfileG3R23N12Batch_L3_1
import ProfileG3R23N12Batch_L5_0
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
theorem scalar23 : (profilePriceExpr 16 false).real (fun i => val (v23 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked23 656 (by decide +kernel) _ ProfileTape16positive.formula cap23
theorem scalar24 : (profilePriceExpr 8 false).real (fun i => val (v24 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked24 410 (by decide +kernel) _ ProfileTape8positive.formula cap24
theorem scalar25 : (profilePriceExpr 4 false).real (fun i => val (v25 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked25 286 (by decide +kernel) _ ProfileTape4positive.formula cap25
theorem scalar26 : (profilePriceExpr 4 false).real (fun i => val (v26 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked26 286 (by decide +kernel) _ ProfileTape4positive.formula cap26
theorem scalar27 : (profilePriceExpr 4 false).real (fun i => val (v27 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked27 286 (by decide +kernel) _ ProfileTape4positive.formula cap27
theorem scalar28 : (profilePriceExpr 4 false).real (fun i => val (v28 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked28 286 (by decide +kernel) _ ProfileTape4positive.formula cap28
theorem scalar29 : (profilePriceExpr 4 false).real (fun i => val (v29 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked29 286 (by decide +kernel) _ ProfileTape4positive.formula cap29
theorem scalar30 : (profilePriceExpr 1 false).real (fun i => val (v30 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked30 184 (by decide +kernel) _ ProfileTape1positive.formula cap30
end ProfileG3R23N12
