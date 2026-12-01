import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R40N12Batch_L0_3
import ProfileG0R40N12Batch_L0_4
import ProfileG0R40N12Batch_L1_2
import ProfileG0R40N12Batch_L7_1
open ScaledGrid
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R40N12
open ScaledGrid ExpLookup
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R40N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row48 : profilePrice (val (v48 0)) (val (v48 1)) (val (v48 2)) (val (v48 3)) 100000000 1 (val (v48 5)) (val (v48 6)) (val (v48 7)) (val (v48 8)) ≤ 0.315 := by
  have h := scalar48
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v48,args48,val,scale]
theorem row49 : profilePrice (val (v49 0)) (val (v49 1)) (val (v49 2)) (val (v49 3)) 100000000 1 (val (v49 5)) (val (v49 6)) (val (v49 7)) (val (v49 8)) ≤ 0.315 := by
  have h := scalar49
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v49,args49,val,scale]
theorem row50 : profilePrice (val (v50 0)) (val (v50 1)) (val (v50 2)) (val (v50 3)) 100000000 1 (val (v50 5)) (val (v50 6)) (val (v50 7)) (val (v50 8)) ≤ 0.315 := by
  have h := scalar50
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v50,args50,val,scale]
end ProfileG0R40N12
