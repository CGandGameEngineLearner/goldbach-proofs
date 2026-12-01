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
import ProfileG1R0N12Batch_L0_5
import ProfileG1R0N12Batch_L1_3
import ProfileG1R0N12Batch_L9_0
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
theorem one11 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 11 12 := by
  apply Between.one
  have shape : pieces1[11]! = (⟨2697358278,3413250864,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row11
  norm_num [Piece.Price,point,v11,args11,val,scale] at h ⊢ <;> exact h
end ProfileG1R0N12
