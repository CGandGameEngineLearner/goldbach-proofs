import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R4N12Batch_L1_0
import ProfileG0R4N12Batch_L1_1
import ProfileG0R4N12Batch_L1_2
import ProfileG0R4N12Batch_L3_0
import ProfileG0R4N12Batch_L3_1
import ProfileG0R4N12Batch_L5_0
import ProfileG0R4N12Batch_L5_1
import ProfileG0R4N12Batch_L6_0
open ScaledGrid
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R4N12
open ScaledGrid ExpLookup
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R4N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar4 : (profilePriceExpr 1 false).real (fun i => val (v4 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked4 184 (by decide +kernel) _ ProfileTape1positive.formula cap4
theorem scalar5 : (profilePriceExpr 1 false).real (fun i => val (v5 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked5 184 (by decide +kernel) _ ProfileTape1positive.formula cap5
theorem scalar6 : (profilePriceExpr 1 false).real (fun i => val (v6 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked6 184 (by decide +kernel) _ ProfileTape1positive.formula cap6
theorem scalar7 : (profilePriceExpr 1 false).real (fun i => val (v7 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked7 184 (by decide +kernel) _ ProfileTape1positive.formula cap7
theorem scalar8 : (profilePriceExpr 1 false).real (fun i => val (v8 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked8 184 (by decide +kernel) _ ProfileTape1positive.formula cap8
theorem scalar9 : (profilePriceExpr 1 false).real (fun i => val (v9 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked9 184 (by decide +kernel) _ ProfileTape1positive.formula cap9
theorem scalar10 : (profilePriceExpr 1 false).real (fun i => val (v10 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked10 184 (by decide +kernel) _ ProfileTape1positive.formula cap10
theorem scalar11 : (profilePriceExpr 1 false).real (fun i => val (v11 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked11 184 (by decide +kernel) _ ProfileTape1positive.formula cap11
end ProfileG0R4N12
