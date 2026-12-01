import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R85N12Batch_L1_0
import ProfileG1R85N12Batch_L1_1
import ProfileG1R85N12Batch_L1_2
import ProfileG1R85N12Batch_L3_0
import ProfileG1R85N12Batch_L3_1
import ProfileG1R85N12Batch_L5_0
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
theorem scalar85 : (profilePriceExpr 1 false).real (fun i => val (v85 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked85 184 (by decide +kernel) _ ProfileTape1positive.formula cap85
theorem scalar86 : (profilePriceExpr 1 false).real (fun i => val (v86 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked86 184 (by decide +kernel) _ ProfileTape1positive.formula cap86
theorem scalar87 : (profilePriceExpr 1 false).real (fun i => val (v87 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked87 184 (by decide +kernel) _ ProfileTape1positive.formula cap87
theorem scalar88 : (profilePriceExpr 1 false).real (fun i => val (v88 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked88 184 (by decide +kernel) _ ProfileTape1positive.formula cap88
theorem scalar89 : (profilePriceExpr 1 false).real (fun i => val (v89 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked89 184 (by decide +kernel) _ ProfileTape1positive.formula cap89
theorem scalar90 : (profilePriceExpr 1 false).real (fun i => val (v90 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked90 184 (by decide +kernel) _ ProfileTape1positive.formula cap90
theorem scalar91 : (profilePriceExpr 1 false).real (fun i => val (v91 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked91 184 (by decide +kernel) _ ProfileTape1positive.formula cap91
theorem scalar92 : (profilePriceExpr 1 false).real (fun i => val (v92 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked92 184 (by decide +kernel) _ ProfileTape1positive.formula cap92
end ProfileG1R85N12
