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
import ProfileG3R23N12Batch_L0_0
import ProfileG3R23N12Batch_L0_1
import ProfileG3R23N12Batch_L0_2
import ProfileG3R23N12Batch_L0_3
import ProfileG3R23N12Batch_L0_4
import ProfileG3R23N12Batch_L0_6
import ProfileG3R23N12Batch_L1_0
import ProfileG3R23N12Batch_L1_1
import ProfileG3R23N12Batch_L1_3
import ProfileG3R23N12Batch_L7_1
import ProfileG3R23N12Batch_L8_0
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
theorem row34 : profilePrice (val (v34 0)) (val (v34 1)) (val (v34 2)) (val (v34 3)) 48189030400 1 (val (v34 5)) (val (v34 6)) (val (v34 7)) (val (v34 8)) ≤ 0.315 := by
  have h := scalar34
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v34,args34,val,scale]
#print axioms row23
end ProfileG3R23N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG3R23N12
set_option maxRecDepth 65536
theorem one23 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 23 24 := by
  apply Between.one
  have shape : pieces3[23]! = (⟨924480682,956375216,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row23
  norm_num [Piece.Price,point,v23,args23,val,scale] at h ⊢ <;> exact h
theorem one24 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 24 25 := by
  apply Between.one
  have shape : pieces3[24]! = (⟨956375216,988464649,4,7,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row24
  norm_num [Piece.Price,point,v24,args24,val,scale] at h ⊢ <;> exact h
theorem one25 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 25 26 := by
  apply Between.one
  have shape : pieces3[25]! = (⟨988464649,1020750171,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row25
  norm_num [Piece.Price,point,v25,args25,val,scale] at h ⊢ <;> exact h
theorem one26 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 26 27 := by
  apply Between.one
  have shape : pieces3[26]! = (⟨1020750171,1053232982,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row26
  norm_num [Piece.Price,point,v26,args26,val,scale] at h ⊢ <;> exact h
theorem one27 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 27 28 := by
  apply Between.one
  have shape : pieces3[27]! = (⟨1053232982,1118795294,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row27
  norm_num [Piece.Price,point,v27,args27,val,scale] at h ⊢ <;> exact h
theorem one28 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 28 29 := by
  apply Between.one
  have shape : pieces3[28]! = (⟨1118795294,1185161320,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row28
  norm_num [Piece.Price,point,v28,args28,val,scale] at h ⊢ <;> exact h
theorem one29 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 29 30 := by
  apply Between.one
  have shape : pieces3[29]! = (⟨1185161320,1320344039,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row29
  norm_num [Piece.Price,point,v29,args29,val,scale] at h ⊢ <;> exact h
end ProfileG3R23N12
