import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R85N12Batch_L1_2
import ProfileG1R85N12Batch_L1_3
import ProfileG1R85N12Batch_L3_2
import ProfileG1R85N12Batch_L5_1
import ProfileG1R85N12Batch_L6_0
open ScaledGrid
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R85N12
open ScaledGrid ExpLookup
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R85N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar93 : (profilePriceExpr 1 false).real (fun i => val (v93 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked93 184 (by decide +kernel) _ ProfileTape1positive.formula cap93
theorem scalar94 : (profilePriceExpr 1 false).real (fun i => val (v94 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked94 184 (by decide +kernel) _ ProfileTape1positive.formula cap94
theorem scalar95 : (profilePriceExpr 1 false).real (fun i => val (v95 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked95 184 (by decide +kernel) _ ProfileTape1positive.formula cap95
theorem scalar96 : (profilePriceExpr 1 false).real (fun i => val (v96 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked96 184 (by decide +kernel) _ ProfileTape1positive.formula cap96
end ProfileG1R85N12
