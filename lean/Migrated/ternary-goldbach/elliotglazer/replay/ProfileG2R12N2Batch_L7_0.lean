import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG2R12N2Batch_L1_0
import ProfileG2R12N2Batch_L3_0
import ProfileG2R12N2Batch_L4_0
import ProfileG2R12N2Batch_L5_0
import ProfileG2R12N2Batch_L6_0
open ScaledGrid
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG2R12N2
open ScaledGrid ExpLookup
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG2R12N2
open ScaledGrid GoldbachEnergy
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar12 : (profilePriceExpr 1 false).real (fun i => val (v12 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked12 184 (by decide +kernel) _ ProfileTape1positive.formula cap12
theorem scalar13 : (profilePriceExpr 1 false).real (fun i => val (v13 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked13 184 (by decide +kernel) _ ProfileTape1positive.formula cap13
end ProfileG2R12N2
