import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R85N12Batch_L0_3
import ProfileG1R85N12Batch_L0_4
import ProfileG1R85N12Batch_L1_2
import ProfileG1R85N12Batch_L7_1
open ScaledGrid
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R85N12
open ScaledGrid ExpLookup
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R85N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row93 : profilePrice (val (v93 0)) (val (v93 1)) (val (v93 2)) (val (v93 3)) 4047962620 1 (val (v93 5)) (val (v93 6)) (val (v93 7)) (val (v93 8)) ≤ 0.315 := by
  have h := scalar93
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v93,args93,val,scale]
theorem row94 : profilePrice (val (v94 0)) (val (v94 1)) (val (v94 2)) (val (v94 3)) 4047962620 1 (val (v94 5)) (val (v94 6)) (val (v94 7)) (val (v94 8)) ≤ 0.315 := by
  have h := scalar94
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v94,args94,val,scale]
theorem row95 : profilePrice (val (v95 0)) (val (v95 1)) (val (v95 2)) (val (v95 3)) 4047962620 1 (val (v95 5)) (val (v95 6)) (val (v95 7)) (val (v95 8)) ≤ 0.315 := by
  have h := scalar95
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v95,args95,val,scale]
end ProfileG1R85N12
