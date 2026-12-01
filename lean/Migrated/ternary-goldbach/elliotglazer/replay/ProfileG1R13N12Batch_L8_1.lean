import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L0_3
import ProfileG1R13N12Batch_L0_4
import ProfileG1R13N12Batch_L1_2
import ProfileG1R13N12Batch_L7_1
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R13N12
open ScaledGrid ExpLookup
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R13N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row21 : profilePrice (val (v21 0)) (val (v21 1)) (val (v21 2)) (val (v21 3)) 4047962620 2 (val (v21 5)) (val (v21 6)) (val (v21 7)) (val (v21 8)) ≤ 0.315 := by
  have h := scalar21
  rw [profilePriceExpr_real _ 2 4047962620 _] at h
  · exact h
  all_goals norm_num [v21,args21,val,scale]
theorem row22 : profilePrice (val (v22 0)) (val (v22 1)) (val (v22 2)) (val (v22 3)) 4047962620 1 (val (v22 5)) (val (v22 6)) (val (v22 7)) (val (v22 8)) ≤ 0.315 := by
  have h := scalar22
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v22,args22,val,scale]
theorem row23 : profilePrice (val (v23 0)) (val (v23 1)) (val (v23 2)) (val (v23 3)) 4047962620 1 (val (v23 5)) (val (v23 6)) (val (v23 7)) (val (v23 8)) ≤ 0.315 := by
  have h := scalar23
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v23,args23,val,scale]
end ProfileG1R13N12
