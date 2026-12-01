import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG3R35N12Batch_L0_3
import ProfileG3R35N12Batch_L0_4
import ProfileG3R35N12Batch_L1_2
import ProfileG3R35N12Batch_L7_1
open ScaledGrid
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG3R35N12
open ScaledGrid ExpLookup
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG3R35N12
open ScaledGrid GoldbachEnergy
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row43 : profilePrice (val (v43 0)) (val (v43 1)) (val (v43 2)) (val (v43 3)) 48189030400 1 (val (v43 5)) (val (v43 6)) (val (v43 7)) (val (v43 8)) ≤ 0.315 := by
  have h := scalar43
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v43,args43,val,scale]
theorem row44 : profilePrice (val (v44 0)) (val (v44 1)) (val (v44 2)) (val (v44 3)) 48189030400 1 (val (v44 5)) (val (v44 6)) (val (v44 7)) (val (v44 8)) ≤ 0.315 := by
  have h := scalar44
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v44,args44,val,scale]
theorem row45 : profilePrice (val (v45 0)) (val (v45 1)) (val (v45 2)) (val (v45 3)) 48189030400 1 (val (v45 5)) (val (v45 6)) (val (v45 7)) (val (v45 8)) ≤ 0.315 := by
  have h := scalar45
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v45,args45,val,scale]
end ProfileG3R35N12
