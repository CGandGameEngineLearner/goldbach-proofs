import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R4N12Batch_L0_3
import ProfileG0R4N12Batch_L0_4
import ProfileG0R4N12Batch_L1_2
import ProfileG0R4N12Batch_L7_1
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
theorem row12 : profilePrice (val (v12 0)) (val (v12 1)) (val (v12 2)) (val (v12 3)) 100000000 1 (val (v12 5)) (val (v12 6)) (val (v12 7)) (val (v12 8)) ≤ 0.315 := by
  have h := scalar12
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v12,args12,val,scale]
theorem row13 : profilePrice (val (v13 0)) (val (v13 1)) (val (v13 2)) (val (v13 3)) 100000000 1 (val (v13 5)) (val (v13 6)) (val (v13 7)) (val (v13 8)) ≤ 0.315 := by
  have h := scalar13
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v13,args13,val,scale]
theorem row14 : profilePrice (val (v14 0)) (val (v14 1)) (val (v14 2)) (val (v14 3)) 100000000 1 (val (v14 5)) (val (v14 6)) (val (v14 7)) (val (v14 8)) ≤ 0.315 := by
  have h := scalar14
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v14,args14,val,scale]
end ProfileG0R4N12
