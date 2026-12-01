import DirectSound
import ProfileG3R0N12Entries
import ProfileTape16positiveFormula
import ProfileTape2touchingFormula
import ProfileTape8positiveFormula
import ProfileNumbers
import ProfileG3R0N12Batch_L0_1
import ProfileG3R0N12Batch_L1_0
open ScaledGrid GoldbachEnergy
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row11 : profilePrice (val (v11 0)) (val (v11 1)) (val (v11 2)) (val (v11 3)) 48189030400 16 (val (v11 5)) (val (v11 6)) (val (v11 7)) (val (v11 8)) ≤ 0.315 := by
  have h := scalar11
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v11,args11,val,scale]
#print axioms row0
end ProfileG3R0N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG3R0N12
set_option maxRecDepth 65536
theorem one0 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 0 1 := by
  apply Between.one
  have shape : pieces3[0]! = (⟨0,105947395,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row0
  norm_num [Piece.Price,point,v0,args0,val,scale] at h ⊢ <;> exact h
theorem one1 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 1 2 := by
  apply Between.one
  have shape : pieces3[1]! = (⟨105947395,214508281,4,7,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row1
  norm_num [Piece.Price,point,v1,args1,val,scale] at h ⊢ <;> exact h
theorem one2 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 2 3 := by
  apply Between.one
  have shape : pieces3[2]! = (⟨214508281,269788867,4,7,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row2
  norm_num [Piece.Price,point,v2,args2,val,scale] at h ⊢ <;> exact h
theorem one3 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 3 4 := by
  apply Between.one
  have shape : pieces3[3]! = (⟨269788867,325747125,4,7,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row3
  norm_num [Piece.Price,point,v3,args3,val,scale] at h ⊢ <;> exact h
theorem one4 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 4 5 := by
  apply Between.one
  have shape : pieces3[4]! = (⟨325747125,382391361,6,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row4
  norm_num [Piece.Price,point,v4,args4,val,scale] at h ⊢ <;> exact h
theorem one5 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 5 6 := by
  apply Between.one
  have shape : pieces3[5]! = (⟨382391361,410973345,2,5,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row5
  norm_num [Piece.Price,point,v5,args5,val,scale] at h ⊢ <;> exact h
theorem one6 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 6 7 := by
  apply Between.one
  have shape : pieces3[6]! = (⟨410973345,439729987,2,5,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row6
  norm_num [Piece.Price,point,v6,args6,val,scale] at h ⊢ <;> exact h
end ProfileG3R0N12
