import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R73N12Batch_L0_3
import ProfileG1R73N12Batch_L0_4
import ProfileG1R73N12Batch_L1_2
import ProfileG1R73N12Batch_L7_1
open ScaledGrid
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R73N12
open ScaledGrid ExpLookup
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R73N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row81 : profilePrice (val (v81 0)) (val (v81 1)) (val (v81 2)) (val (v81 3)) 4047962620 1 (val (v81 5)) (val (v81 6)) (val (v81 7)) (val (v81 8)) ≤ 0.315 := by
  have h := scalar81
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v81,args81,val,scale]
theorem row82 : profilePrice (val (v82 0)) (val (v82 1)) (val (v82 2)) (val (v82 3)) 4047962620 1 (val (v82 5)) (val (v82 6)) (val (v82 7)) (val (v82 8)) ≤ 0.315 := by
  have h := scalar82
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v82,args82,val,scale]
theorem row83 : profilePrice (val (v83 0)) (val (v83 1)) (val (v83 2)) (val (v83 3)) 4047962620 1 (val (v83 5)) (val (v83 6)) (val (v83 7)) (val (v83 8)) ≤ 0.315 := by
  have h := scalar83
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v83,args83,val,scale]
end ProfileG1R73N12
