import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R52N4Batch_L0_0
import ProfileG0R52N4Batch_L0_1
import ProfileG0R52N4Batch_L1_0
import ProfileG0R52N4Batch_L7_0
open ScaledGrid
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R52N4
open ScaledGrid ExpLookup
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R52N4
open ScaledGrid GoldbachEnergy
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row52 : profilePrice (val (v52 0)) (val (v52 1)) (val (v52 2)) (val (v52 3)) 100000000 1 (val (v52 5)) (val (v52 6)) (val (v52 7)) (val (v52 8)) ≤ 0.315 := by
  have h := scalar52
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v52,args52,val,scale]
theorem row53 : profilePrice (val (v53 0)) (val (v53 1)) (val (v53 2)) (val (v53 3)) 100000000 1 (val (v53 5)) (val (v53 6)) (val (v53 7)) (val (v53 8)) ≤ 0.315 := by
  have h := scalar53
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v53,args53,val,scale]
theorem row54 : profilePrice (val (v54 0)) (val (v54 1)) (val (v54 2)) (val (v54 3)) 100000000 1 (val (v54 5)) (val (v54 6)) (val (v54 7)) (val (v54 8)) ≤ 0.315 := by
  have h := scalar54
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v54,args54,val,scale]
end ProfileG0R52N4
