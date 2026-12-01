import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L0_4
import ProfileG1R13N12Batch_L1_3
import ProfileG1R13N12Batch_L9_0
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
theorem one24 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 24 25 := by
  apply Between.one
  have shape : pieces1[24]! = (⟨7952116492,8254225113,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row24
  norm_num [Piece.Price,point,v24,args24,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
