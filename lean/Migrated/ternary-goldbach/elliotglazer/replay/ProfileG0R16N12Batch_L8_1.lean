import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R16N12Batch_L0_3
import ProfileG0R16N12Batch_L0_4
import ProfileG0R16N12Batch_L1_2
import ProfileG0R16N12Batch_L7_1
open ScaledGrid
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R16N12
open ScaledGrid ExpLookup
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R16N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row24 : profilePrice (val (v24 0)) (val (v24 1)) (val (v24 2)) (val (v24 3)) 100000000 1 (val (v24 5)) (val (v24 6)) (val (v24 7)) (val (v24 8)) ≤ 0.315 := by
  have h := scalar24
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v24,args24,val,scale]
theorem row25 : profilePrice (val (v25 0)) (val (v25 1)) (val (v25 2)) (val (v25 3)) 100000000 1 (val (v25 5)) (val (v25 6)) (val (v25 7)) (val (v25 8)) ≤ 0.315 := by
  have h := scalar25
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v25,args25,val,scale]
theorem row26 : profilePrice (val (v26 0)) (val (v26 1)) (val (v26 2)) (val (v26 3)) 100000000 1 (val (v26 5)) (val (v26 6)) (val (v26 7)) (val (v26 8)) ≤ 0.315 := by
  have h := scalar26
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v26,args26,val,scale]
end ProfileG0R16N12
