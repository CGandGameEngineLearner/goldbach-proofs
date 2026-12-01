import DirectSound
import ProfileG2R0N12Entries
import ProfileTape1positiveFormula
import ProfileTape1touchingFormula
import ProfileG2R0N12Scalar_L0_1
open ScaledGrid GoldbachEnergy
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row8 : profilePrice (val (v8 0)) (val (v8 1)) (val (v8 2)) (val (v8 3)) 100000000 1 (val (v8 5)) (val (v8 6)) (val (v8 7)) (val (v8 8)) ≤ 0.315 := by
  have h := scalar8
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v8,args8,val,scale]
theorem row9 : profilePrice (val (v9 0)) (val (v9 1)) (val (v9 2)) (val (v9 3)) 100000000 1 (val (v9 5)) (val (v9 6)) (val (v9 7)) (val (v9 8)) ≤ 0.315 := by
  have h := scalar9
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v9,args9,val,scale]
theorem row10 : profilePrice (val (v10 0)) (val (v10 1)) (val (v10 2)) (val (v10 3)) 100000000 1 (val (v10 5)) (val (v10 6)) (val (v10 7)) (val (v10 8)) ≤ 0.315 := by
  have h := scalar10
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v10,args10,val,scale]
theorem row11 : profilePrice (val (v11 0)) (val (v11 1)) (val (v11 2)) (val (v11 3)) 100000000 1 (val (v11 5)) (val (v11 6)) (val (v11 7)) (val (v11 8)) ≤ 0.315 := by
  have h := scalar11
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v11,args11,val,scale]
end ProfileG2R0N12
