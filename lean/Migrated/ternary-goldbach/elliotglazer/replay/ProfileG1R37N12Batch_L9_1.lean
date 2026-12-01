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
import ProfileG1R37N12Batch_L8_0
import ProfileG1R37N12Batch_L8_1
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
end ProfileG1R37N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R37N12
set_option maxRecDepth 65536
theorem one44 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 44 45 := by
  apply Between.one
  have shape : pieces1[44]! = (⟨207665127256,253288993382,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row44
  norm_num [Piece.Price,point,v44,args44,val,scale] at h ⊢ <;> exact h
theorem one45 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 45 46 := by
  apply Between.one
  have shape : pieces1[45]! = (⟨253288993382,308733279550,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row45
  norm_num [Piece.Price,point,v45,args45,val,scale] at h ⊢ <;> exact h
theorem one46 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 46 47 := by
  apply Between.one
  have shape : pieces1[46]! = (⟨308733279550,376111805957,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row46
  norm_num [Piece.Price,point,v46,args46,val,scale] at h ⊢ <;> exact h
theorem one47 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 47 48 := by
  apply Between.one
  have shape : pieces1[47]! = (⟨376111805957,457993387174,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row47
  norm_num [Piece.Price,point,v47,args47,val,scale] at h ⊢ <;> exact h
end ProfileG1R37N12
