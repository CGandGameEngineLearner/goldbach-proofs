import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG2R12N2Batch_L0_0
import ProfileG2R12N2Batch_L1_0
import ProfileG2R12N2Batch_L9_0
open ScaledGrid
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG2R12N2
open ScaledGrid ExpLookup
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG2R12N2
open ScaledGrid GoldbachEnergy
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG2R12N2
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG2R12N2
set_option maxRecDepth 65536
theorem one13 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 13 14 := by
  apply Between.one
  have shape : pieces2[13]! = (⟨516224934614696,1125899906842624,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row13
  norm_num [Piece.Price,point,v13,args13,val,scale] at h ⊢ <;> exact h
end ProfileG2R12N2
