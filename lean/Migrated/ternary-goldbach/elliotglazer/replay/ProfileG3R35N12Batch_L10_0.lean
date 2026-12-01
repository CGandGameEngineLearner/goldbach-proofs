import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG3R35N12Batch_L0_4
import ProfileG3R35N12Batch_L1_3
import ProfileG3R35N12Batch_L9_0
open ScaledGrid
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG3R35N12
open ScaledGrid ExpLookup
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG3R35N12
open ScaledGrid GoldbachEnergy
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG3R35N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG3R35N12
set_option maxRecDepth 65536
theorem one46 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 46 47 := by
  apply Between.one
  have shape : pieces3[46]! = (⟨22810007580578,49754063583642,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row46
  norm_num [Piece.Price,point,v46,args46,val,scale] at h ⊢ <;> exact h
end ProfileG3R35N12
