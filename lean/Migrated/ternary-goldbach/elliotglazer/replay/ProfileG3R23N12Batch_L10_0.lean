import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape1positive
import ProfileTape4positive
import ProfileTape8positive
import ScaledEntries
import DirectSound
import ProfileTape16positiveFormula
import ProfileTape1positiveFormula
import ProfileTape4positiveFormula
import ProfileTape8positiveFormula
import ProfileNumbers
import ProfileG3R23N12Batch_L0_6
import ProfileG3R23N12Batch_L1_3
import ProfileG3R23N12Batch_L9_0
open ScaledGrid
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG3R23N12
open ScaledGrid ExpLookup
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG3R23N12
open ScaledGrid GoldbachEnergy
namespace ProfileG3R23N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG3R23N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG3R23N12
set_option maxRecDepth 65536
theorem one34 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 34 35 := by
  apply Between.one
  have shape : pieces3[34]! = (⟨3413250864,5072425032,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row34
  norm_num [Piece.Price,point,v34,args34,val,scale] at h ⊢ <;> exact h
end ProfileG3R23N12
