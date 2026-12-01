import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R49N12Batch_L1_2
import ProfileG1R49N12Batch_L1_3
import ProfileG1R49N12Batch_L3_2
import ProfileG1R49N12Batch_L5_1
import ProfileG1R49N12Batch_L6_0
open ScaledGrid
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R49N12
open ScaledGrid ExpLookup
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R49N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem scalar57 : (profilePriceExpr 1 false).real (fun i => val (v57 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked57 184 (by decide +kernel) _ ProfileTape1positive.formula cap57
theorem scalar58 : (profilePriceExpr 1 false).real (fun i => val (v58 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked58 184 (by decide +kernel) _ ProfileTape1positive.formula cap58
theorem scalar59 : (profilePriceExpr 1 false).real (fun i => val (v59 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked59 184 (by decide +kernel) _ ProfileTape1positive.formula cap59
theorem scalar60 : (profilePriceExpr 1 false).real (fun i => val (v60 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked60 184 (by decide +kernel) _ ProfileTape1positive.formula cap60
end ProfileG1R49N12
