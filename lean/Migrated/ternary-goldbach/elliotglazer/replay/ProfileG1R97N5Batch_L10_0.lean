import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R97N5Batch_L0_1
import ProfileG1R97N5Batch_L1_1
import ProfileG1R97N5Batch_L9_0
open ScaledGrid
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R97N5
open ScaledGrid ExpLookup
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R97N5
open ScaledGrid GoldbachEnergy
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R97N5
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R97N5
set_option maxRecDepth 65536
theorem one101 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 101 102 := by
  apply Between.one
  have shape : pieces1[101]! = (⟨1021332748363888,1125899906842624,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row101
  norm_num [Piece.Price,point,v101,args101,val,scale] at h ⊢ <;> exact h
end ProfileG1R97N5
