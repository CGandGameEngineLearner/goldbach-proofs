import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R37N12Batch_L1_2
import ProfileG1R37N12Batch_L1_3
import ProfileG1R37N12Batch_L3_2
import ProfileG1R37N12Batch_L5_1
import ProfileG1R37N12Batch_L6_0
open ScaledGrid
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R37N12
open ScaledGrid ExpLookup
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R37N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar45 : (profilePriceExpr 1 false).real (fun i => val (v45 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked45 184 (by decide +kernel) _ ProfileTape1positive.formula cap45
theorem scalar46 : (profilePriceExpr 1 false).real (fun i => val (v46 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked46 184 (by decide +kernel) _ ProfileTape1positive.formula cap46
theorem scalar47 : (profilePriceExpr 1 false).real (fun i => val (v47 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked47 184 (by decide +kernel) _ ProfileTape1positive.formula cap47
theorem scalar48 : (profilePriceExpr 1 false).real (fun i => val (v48 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked48 184 (by decide +kernel) _ ProfileTape1positive.formula cap48
end ProfileG1R37N12
