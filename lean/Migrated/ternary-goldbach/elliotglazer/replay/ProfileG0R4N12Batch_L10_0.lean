import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R4N12Batch_L0_4
import ProfileG0R4N12Batch_L1_3
import ProfileG0R4N12Batch_L9_0
open ScaledGrid
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R4N12
open ScaledGrid ExpLookup
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R4N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R4N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R4N12
set_option maxRecDepth 65536
theorem one15 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 15 16 := by
  apply Between.one
  have shape : pieces0[15]! = (⟨505323678325,557499768508,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row15
  norm_num [Piece.Price,point,v15,args15,val,scale] at h ⊢ <;> exact h
end ProfileG0R4N12
