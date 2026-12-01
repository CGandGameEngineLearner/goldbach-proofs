import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape1positive
import ProfileTape4positive
import ProfileTape8positive
import ScaledEntries
import DirectSound
import ProfileTape16positiveFormula
import ProfileTape1positiveFormula
import ProfileTape4positiveFormula
import ProfileTape8positiveFormula
import ProfileNumbers
import ProfileG3R23N12Batch_L0_5
import ProfileG3R23N12Batch_L0_6
import ProfileG3R23N12Batch_L1_2
import ProfileG3R23N12Batch_L7_1
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG3R23N12
open ScaledGrid ExpLookup
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG3R23N12
open ScaledGrid GoldbachEnergy
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row31 : profilePrice (val (v31 0)) (val (v31 1)) (val (v31 2)) (val (v31 3)) 48189030400 1 (val (v31 5)) (val (v31 6)) (val (v31 7)) (val (v31 8)) ≤ 0.315 := by
  have h := scalar31
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v31,args31,val,scale]
theorem row32 : profilePrice (val (v32 0)) (val (v32 1)) (val (v32 2)) (val (v32 3)) 48189030400 1 (val (v32 5)) (val (v32 6)) (val (v32 7)) (val (v32 8)) ≤ 0.315 := by
  have h := scalar32
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v32,args32,val,scale]
theorem row33 : profilePrice (val (v33 0)) (val (v33 1)) (val (v33 2)) (val (v33 3)) 48189030400 1 (val (v33 5)) (val (v33 6)) (val (v33 7)) (val (v33 8)) ≤ 0.315 := by
  have h := scalar33
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v33,args33,val,scale]
end ProfileG3R23N12
