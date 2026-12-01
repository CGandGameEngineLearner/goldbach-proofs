import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ProfileTape2touching
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileTape2touchingFormula
import ProfileNumbers
import ProfileG1R0N12Batch_L0_3
import ProfileG1R0N12Batch_L0_4
import ProfileG1R0N12Batch_L1_2
import ProfileG1R0N12Batch_L7_1
open ScaledGrid
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R0N12
open ScaledGrid ExpLookup
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R0N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row8 : profilePrice (val (v8 0)) (val (v8 1)) (val (v8 2)) (val (v8 3)) 4047962620 1 (val (v8 5)) (val (v8 6)) (val (v8 7)) (val (v8 8)) ≤ 0.315 := by
  have h := scalar8
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v8,args8,val,scale]
theorem row9 : profilePrice (val (v9 0)) (val (v9 1)) (val (v9 2)) (val (v9 3)) 4047962620 1 (val (v9 5)) (val (v9 6)) (val (v9 7)) (val (v9 8)) ≤ 0.315 := by
  have h := scalar9
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v9,args9,val,scale]
theorem row10 : profilePrice (val (v10 0)) (val (v10 1)) (val (v10 2)) (val (v10 3)) 4047962620 1 (val (v10 5)) (val (v10 6)) (val (v10 7)) (val (v10 8)) ≤ 0.315 := by
  have h := scalar10
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v10,args10,val,scale]
end ProfileG1R0N12
