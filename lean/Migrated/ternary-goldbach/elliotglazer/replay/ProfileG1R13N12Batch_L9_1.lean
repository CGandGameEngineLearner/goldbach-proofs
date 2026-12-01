import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L0_3
import ProfileG1R13N12Batch_L0_4
import ProfileG1R13N12Batch_L1_2
import ProfileG1R13N12Batch_L8_0
import ProfileG1R13N12Batch_L8_1
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R13N12
open ScaledGrid ExpLookup
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R13N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R13N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R13N12
set_option maxRecDepth 65536
theorem one20 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 20 21 := by
  apply Between.one
  have shape : pieces1[20]! = (⟨6814681576,7088732179,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row20
  norm_num [Piece.Price,point,v20,args20,val,scale] at h ⊢ <;> exact h
theorem one21 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 21 22 := by
  apply Between.one
  have shape : pieces1[21]! = (⟨7088732179,7369543006,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row21
  norm_num [Piece.Price,point,v21,args21,val,scale] at h ⊢ <;> exact h
theorem one22 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 22 23 := by
  apply Between.one
  have shape : pieces1[22]! = (⟨7369543006,7657280820,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row22
  norm_num [Piece.Price,point,v22,args22,val,scale] at h ⊢ <;> exact h
theorem one23 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 23 24 := by
  apply Between.one
  have shape : pieces1[23]! = (⟨7657280820,7952116492,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row23
  norm_num [Piece.Price,point,v23,args23,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
