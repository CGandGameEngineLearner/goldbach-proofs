import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ProfileTape2touching
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileTape2touchingFormula
import ProfileNumbers
import ProfileG1R0N12Batch_L0_0
import ProfileG1R0N12Batch_L0_1
import ProfileG1R0N12Batch_L0_2
import ProfileG1R0N12Batch_L0_3
import ProfileG1R0N12Batch_L0_5
import ProfileG1R0N12Batch_L1_0
import ProfileG1R0N12Batch_L1_1
import ProfileG1R0N12Batch_L1_3
import ProfileG1R0N12Batch_L7_1
import ProfileG1R0N12Batch_L8_0
open ScaledGrid
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R0N12
open ScaledGrid ExpLookup
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R0N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row11 : profilePrice (val (v11 0)) (val (v11 1)) (val (v11 2)) (val (v11 3)) 4047962620 1 (val (v11 5)) (val (v11 6)) (val (v11 7)) (val (v11 8)) ≤ 0.315 := by
  have h := scalar11
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v11,args11,val,scale]
#print axioms row0
end ProfileG1R0N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R0N12
set_option maxRecDepth 65536
theorem one0 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 0 1 := by
  apply Between.one
  have shape : pieces1[0]! = (⟨0,214508281,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row0
  norm_num [Piece.Price,point,v0,args0,val,scale] at h ⊢ <;> exact h
theorem one1 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 1 2 := by
  apply Between.one
  have shape : pieces1[1]! = (⟨214508281,439729987,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row1
  norm_num [Piece.Price,point,v1,args1,val,scale] at h ⊢ <;> exact h
theorem one2 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 2 3 := by
  apply Between.one
  have shape : pieces1[2]! = (⟨439729987,556524554,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row2
  norm_num [Piece.Price,point,v2,args2,val,scale] at h ⊢ <;> exact h
theorem one3 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 3 4 := by
  apply Between.one
  have shape : pieces1[3]! = (⟨556524554,676200188,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row3
  norm_num [Piece.Price,point,v3,args3,val,scale] at h ⊢ <;> exact h
theorem one4 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 4 5 := by
  apply Between.one
  have shape : pieces1[4]! = (⟨676200188,924480682,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row4
  norm_num [Piece.Price,point,v4,args4,val,scale] at h ⊢ <;> exact h
theorem one5 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 5 6 := by
  apply Between.one
  have shape : pieces1[5]! = (⟨924480682,1185161320,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row5
  norm_num [Piece.Price,point,v5,args5,val,scale] at h ⊢ <;> exact h
theorem one6 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 6 7 := by
  apply Between.one
  have shape : pieces1[6]! = (⟨1185161320,1458861420,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row6
  norm_num [Piece.Price,point,v6,args6,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
