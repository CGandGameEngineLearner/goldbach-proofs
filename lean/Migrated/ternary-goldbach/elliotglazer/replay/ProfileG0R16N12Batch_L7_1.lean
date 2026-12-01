import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R16N12Batch_L1_2
import ProfileG0R16N12Batch_L1_3
import ProfileG0R16N12Batch_L3_2
import ProfileG0R16N12Batch_L5_1
import ProfileG0R16N12Batch_L6_0
open ScaledGrid
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R16N12
open ScaledGrid ExpLookup
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R16N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar24 : (profilePriceExpr 1 false).real (fun i => val (v24 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked24 184 (by decide +kernel) _ ProfileTape1positive.formula cap24
theorem scalar25 : (profilePriceExpr 1 false).real (fun i => val (v25 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked25 184 (by decide +kernel) _ ProfileTape1positive.formula cap25
theorem scalar26 : (profilePriceExpr 1 false).real (fun i => val (v26 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked26 184 (by decide +kernel) _ ProfileTape1positive.formula cap26
theorem scalar27 : (profilePriceExpr 1 false).real (fun i => val (v27 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked27 184 (by decide +kernel) _ ProfileTape1positive.formula cap27
end ProfileG0R16N12
