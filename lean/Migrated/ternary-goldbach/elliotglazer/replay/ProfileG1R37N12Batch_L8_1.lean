import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R37N12Batch_L0_3
import ProfileG1R37N12Batch_L0_4
import ProfileG1R37N12Batch_L1_2
import ProfileG1R37N12Batch_L7_1
open ScaledGrid
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R37N12
open ScaledGrid ExpLookup
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R37N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row45 : profilePrice (val (v45 0)) (val (v45 1)) (val (v45 2)) (val (v45 3)) 4047962620 1 (val (v45 5)) (val (v45 6)) (val (v45 7)) (val (v45 8)) ≤ 0.315 := by
  have h := scalar45
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v45,args45,val,scale]
theorem row46 : profilePrice (val (v46 0)) (val (v46 1)) (val (v46 2)) (val (v46 3)) 4047962620 1 (val (v46 5)) (val (v46 6)) (val (v46 7)) (val (v46 8)) ≤ 0.315 := by
  have h := scalar46
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v46,args46,val,scale]
theorem row47 : profilePrice (val (v47 0)) (val (v47 1)) (val (v47 2)) (val (v47 3)) 4047962620 1 (val (v47 5)) (val (v47 6)) (val (v47 7)) (val (v47 8)) ≤ 0.315 := by
  have h := scalar47
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v47,args47,val,scale]
end ProfileG1R37N12
