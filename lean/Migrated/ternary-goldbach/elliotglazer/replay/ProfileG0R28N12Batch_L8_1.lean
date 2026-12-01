import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R28N12Batch_L0_3
import ProfileG0R28N12Batch_L0_4
import ProfileG0R28N12Batch_L1_2
import ProfileG0R28N12Batch_L7_1
open ScaledGrid
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R28N12
open ScaledGrid ExpLookup
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R28N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row36 : profilePrice (val (v36 0)) (val (v36 1)) (val (v36 2)) (val (v36 3)) 100000000 1 (val (v36 5)) (val (v36 6)) (val (v36 7)) (val (v36 8)) ≤ 0.315 := by
  have h := scalar36
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v36,args36,val,scale]
theorem row37 : profilePrice (val (v37 0)) (val (v37 1)) (val (v37 2)) (val (v37 3)) 100000000 1 (val (v37 5)) (val (v37 6)) (val (v37 7)) (val (v37 8)) ≤ 0.315 := by
  have h := scalar37
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v37,args37,val,scale]
theorem row38 : profilePrice (val (v38 0)) (val (v38 1)) (val (v38 2)) (val (v38 3)) 100000000 1 (val (v38 5)) (val (v38 6)) (val (v38 7)) (val (v38 8)) ≤ 0.315 := by
  have h := scalar38
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v38,args38,val,scale]
end ProfileG0R28N12
