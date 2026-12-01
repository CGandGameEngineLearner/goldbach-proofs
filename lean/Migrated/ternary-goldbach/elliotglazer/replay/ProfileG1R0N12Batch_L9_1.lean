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
import ProfileG1R0N12Batch_L0_3
import ProfileG1R0N12Batch_L0_4
import ProfileG1R0N12Batch_L1_2
import ProfileG1R0N12Batch_L8_0
import ProfileG1R0N12Batch_L8_1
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
end ProfileG1R0N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R0N12
set_option maxRecDepth 65536
theorem one7 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 7 8 := by
  apply Between.one
  have shape : pieces1[7]! = (⟨1458861420,1746231225,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row7
  norm_num [Piece.Price,point,v7,args7,val,scale] at h ⊢ <;> exact h
theorem one8 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 8 9 := by
  apply Between.one
  have shape : pieces1[8]! = (⟨1746231225,2047953458,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row8
  norm_num [Piece.Price,point,v8,args8,val,scale] at h ⊢ <;> exact h
theorem one9 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 9 10 := by
  apply Between.one
  have shape : pieces1[9]! = (⟨2047953458,2364744935,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row9
  norm_num [Piece.Price,point,v9,args9,val,scale] at h ⊢ <;> exact h
theorem one10 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 10 11 := by
  apply Between.one
  have shape : pieces1[10]! = (⟨2364744935,2697358278,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row10
  norm_num [Piece.Price,point,v10,args10,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
