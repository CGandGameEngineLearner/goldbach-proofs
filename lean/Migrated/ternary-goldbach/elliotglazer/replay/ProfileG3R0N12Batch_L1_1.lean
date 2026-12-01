import DirectSound
import ProfileG3R0N12Entries
import ProfileTape16positiveFormula
import ProfileTape2touchingFormula
import ProfileTape8positiveFormula
import ProfileNumbers
import ProfileG3R0N12Batch_L0_1
open ScaledGrid GoldbachEnergy
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row8 : profilePrice (val (v8 0)) (val (v8 1)) (val (v8 2)) (val (v8 3)) 48189030400 8 (val (v8 5)) (val (v8 6)) (val (v8 7)) (val (v8 8)) ≤ 0.315 := by
  have h := scalar8
  rw [profilePriceExpr_real _ 8 48189030400 _] at h
  · exact h
  all_goals norm_num [v8,args8,val,scale]
theorem row9 : profilePrice (val (v9 0)) (val (v9 1)) (val (v9 2)) (val (v9 3)) 48189030400 8 (val (v9 5)) (val (v9 6)) (val (v9 7)) (val (v9 8)) ≤ 0.315 := by
  have h := scalar9
  rw [profilePriceExpr_real _ 8 48189030400 _] at h
  · exact h
  all_goals norm_num [v9,args9,val,scale]
theorem row10 : profilePrice (val (v10 0)) (val (v10 1)) (val (v10 2)) (val (v10 3)) 48189030400 16 (val (v10 5)) (val (v10 6)) (val (v10 7)) (val (v10 8)) ≤ 0.315 := by
  have h := scalar10
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v10,args10,val,scale]
end ProfileG3R0N12
