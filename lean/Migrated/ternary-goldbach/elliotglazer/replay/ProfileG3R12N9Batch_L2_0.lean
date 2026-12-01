import DirectSound
import ProfileG3R12N9Entries
import ProfileTape16positiveFormula
import ProfileNumbers
import ProfileG3R12N9Batch_L0_1
import ProfileG3R12N9Batch_L1_0
open ScaledGrid GoldbachEnergy
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row20 : profilePrice (val (v20 0)) (val (v20 1)) (val (v20 2)) (val (v20 3)) 48189030400 16 (val (v20 5)) (val (v20 6)) (val (v20 7)) (val (v20 8)) ≤ 0.315 := by
  have h := scalar20
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v20,args20,val,scale]
#print axioms row12
end ProfileG3R12N9
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG3R12N9
set_option maxRecDepth 65536
theorem one12 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 12 13 := by
  apply Between.one
  have shape : pieces3[12]! = (⟨586170615,615997836,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row12
  norm_num [Piece.Price,point,v12,args12,val,scale] at h ⊢ <;> exact h
theorem one13 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 13 14 := by
  apply Between.one
  have shape : pieces3[13]! = (⟨615997836,646007322,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row13
  norm_num [Piece.Price,point,v13,args13,val,scale] at h ⊢ <;> exact h
theorem one14 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 14 15 := by
  apply Between.one
  have shape : pieces3[14]! = (⟨646007322,676200188,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row14
  norm_num [Piece.Price,point,v14,args14,val,scale] at h ⊢ <;> exact h
theorem one15 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 15 16 := by
  apply Between.one
  have shape : pieces3[15]! = (⟨676200188,706577552,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row15
  norm_num [Piece.Price,point,v15,args15,val,scale] at h ⊢ <;> exact h
theorem one16 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 16 17 := by
  apply Between.one
  have shape : pieces3[16]! = (⟨706577552,737140545,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row16
  norm_num [Piece.Price,point,v16,args16,val,scale] at h ⊢ <;> exact h
theorem one17 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 17 18 := by
  apply Between.one
  have shape : pieces3[17]! = (⟨737140545,767890299,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row17
  norm_num [Piece.Price,point,v17,args17,val,scale] at h ⊢ <;> exact h
theorem one18 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 18 19 := by
  apply Between.one
  have shape : pieces3[18]! = (⟨767890299,798827956,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row18
  norm_num [Piece.Price,point,v18,args18,val,scale] at h ⊢ <;> exact h
end ProfileG3R12N9
