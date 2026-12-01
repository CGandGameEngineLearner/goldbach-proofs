import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R25N12Batch_L0_3
import ProfileG1R25N12Batch_L0_4
import ProfileG1R25N12Batch_L1_2
import ProfileG1R25N12Batch_L7_1
open ScaledGrid
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R25N12
open ScaledGrid ExpLookup
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R25N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row33 : profilePrice (val (v33 0)) (val (v33 1)) (val (v33 2)) (val (v33 3)) 4047962620 1 (val (v33 5)) (val (v33 6)) (val (v33 7)) (val (v33 8)) ≤ 0.315 := by
  have h := scalar33
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v33,args33,val,scale]
theorem row34 : profilePrice (val (v34 0)) (val (v34 1)) (val (v34 2)) (val (v34 3)) 4047962620 1 (val (v34 5)) (val (v34 6)) (val (v34 7)) (val (v34 8)) ≤ 0.315 := by
  have h := scalar34
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v34,args34,val,scale]
theorem row35 : profilePrice (val (v35 0)) (val (v35 1)) (val (v35 2)) (val (v35 3)) 4047962620 1 (val (v35 5)) (val (v35 6)) (val (v35 7)) (val (v35 8)) ≤ 0.315 := by
  have h := scalar35
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v35,args35,val,scale]
end ProfileG1R25N12
