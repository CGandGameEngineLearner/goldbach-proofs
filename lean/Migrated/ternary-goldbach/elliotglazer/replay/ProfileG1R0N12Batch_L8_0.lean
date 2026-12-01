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
import ProfileG1R0N12Batch_L0_0
import ProfileG1R0N12Batch_L0_1
import ProfileG1R0N12Batch_L0_2
import ProfileG1R0N12Batch_L0_3
import ProfileG1R0N12Batch_L1_0
import ProfileG1R0N12Batch_L1_1
import ProfileG1R0N12Batch_L1_2
import ProfileG1R0N12Batch_L7_0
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
theorem row0 : profilePrice (val (v0 0)) (val (v0 1)) (val (v0 2)) (val (v0 3)) 4047962620 2 (val (v0 5)) (val (v0 6)) (val (v0 7)) (val (v0 8)) ≤ 0.315 := by
  have h := scalar0
  rw [profilePriceExpr_real _ 2 4047962620 _] at h
  · exact h
  all_goals norm_num [v0,args0,val,scale]
theorem row1 : profilePrice (val (v1 0)) (val (v1 1)) (val (v1 2)) (val (v1 3)) 4047962620 2 (val (v1 5)) (val (v1 6)) (val (v1 7)) (val (v1 8)) ≤ 0.315 := by
  have h := scalar1
  rw [profilePriceExpr_real _ 2 4047962620 _] at h
  · exact h
  all_goals norm_num [v1,args1,val,scale]
theorem row2 : profilePrice (val (v2 0)) (val (v2 1)) (val (v2 2)) (val (v2 3)) 4047962620 1 (val (v2 5)) (val (v2 6)) (val (v2 7)) (val (v2 8)) ≤ 0.315 := by
  have h := scalar2
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v2,args2,val,scale]
theorem row3 : profilePrice (val (v3 0)) (val (v3 1)) (val (v3 2)) (val (v3 3)) 4047962620 1 (val (v3 5)) (val (v3 6)) (val (v3 7)) (val (v3 8)) ≤ 0.315 := by
  have h := scalar3
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v3,args3,val,scale]
theorem row4 : profilePrice (val (v4 0)) (val (v4 1)) (val (v4 2)) (val (v4 3)) 4047962620 2 (val (v4 5)) (val (v4 6)) (val (v4 7)) (val (v4 8)) ≤ 0.315 := by
  have h := scalar4
  rw [profilePriceExpr_real _ 2 4047962620 _] at h
  · exact h
  all_goals norm_num [v4,args4,val,scale]
theorem row5 : profilePrice (val (v5 0)) (val (v5 1)) (val (v5 2)) (val (v5 3)) 4047962620 1 (val (v5 5)) (val (v5 6)) (val (v5 7)) (val (v5 8)) ≤ 0.315 := by
  have h := scalar5
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v5,args5,val,scale]
theorem row6 : profilePrice (val (v6 0)) (val (v6 1)) (val (v6 2)) (val (v6 3)) 4047962620 1 (val (v6 5)) (val (v6 6)) (val (v6 7)) (val (v6 8)) ≤ 0.315 := by
  have h := scalar6
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v6,args6,val,scale]
theorem row7 : profilePrice (val (v7 0)) (val (v7 1)) (val (v7 2)) (val (v7 3)) 4047962620 1 (val (v7 5)) (val (v7 6)) (val (v7 7)) (val (v7 8)) ≤ 0.315 := by
  have h := scalar7
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v7,args7,val,scale]
end ProfileG1R0N12
