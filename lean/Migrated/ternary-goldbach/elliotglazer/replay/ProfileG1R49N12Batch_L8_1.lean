import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R49N12Batch_L0_3
import ProfileG1R49N12Batch_L0_4
import ProfileG1R49N12Batch_L1_2
import ProfileG1R49N12Batch_L7_1
open ScaledGrid
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R49N12
open ScaledGrid ExpLookup
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R49N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row57 : profilePrice (val (v57 0)) (val (v57 1)) (val (v57 2)) (val (v57 3)) 4047962620 1 (val (v57 5)) (val (v57 6)) (val (v57 7)) (val (v57 8)) ≤ 0.315 := by
  have h := scalar57
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v57,args57,val,scale]
theorem row58 : profilePrice (val (v58 0)) (val (v58 1)) (val (v58 2)) (val (v58 3)) 4047962620 1 (val (v58 5)) (val (v58 6)) (val (v58 7)) (val (v58 8)) ≤ 0.315 := by
  have h := scalar58
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v58,args58,val,scale]
theorem row59 : profilePrice (val (v59 0)) (val (v59 1)) (val (v59 2)) (val (v59 3)) 4047962620 1 (val (v59 5)) (val (v59 6)) (val (v59 7)) (val (v59 8)) ≤ 0.315 := by
  have h := scalar59
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v59,args59,val,scale]
end ProfileG1R49N12
