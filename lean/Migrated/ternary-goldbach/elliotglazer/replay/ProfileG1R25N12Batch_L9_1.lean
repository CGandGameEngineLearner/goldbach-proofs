import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R25N12Batch_L0_3
import ProfileG1R25N12Batch_L0_4
import ProfileG1R25N12Batch_L1_2
import ProfileG1R25N12Batch_L8_0
import ProfileG1R25N12Batch_L8_1
open ScaledGrid
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R25N12
open ScaledGrid ExpLookup
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R25N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R25N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R25N12
set_option maxRecDepth 65536
theorem one32 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 32 33 := by
  apply Between.one
  have shape : pieces1[32]! = (⟨16135465114,20533063233,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row32
  norm_num [Piece.Price,point,v32,args32,val,scale] at h ⊢ <;> exact h
theorem one33 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 33 34 := by
  apply Between.one
  have shape : pieces1[33]! = (⟨20533063233,25877233056,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row33
  norm_num [Piece.Price,point,v33,args33,val,scale] at h ⊢ <;> exact h
theorem one34 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 34 35 := by
  apply Between.one
  have shape : pieces1[34]! = (⟨25877233056,32371721712,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row34
  norm_num [Piece.Price,point,v34,args34,val,scale] at h ⊢ <;> exact h
theorem one35 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 35 36 := by
  apply Between.one
  have shape : pieces1[35]! = (⟨32371721712,40264132377,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row35
  norm_num [Piece.Price,point,v35,args35,val,scale] at h ⊢ <;> exact h
end ProfileG1R25N12
