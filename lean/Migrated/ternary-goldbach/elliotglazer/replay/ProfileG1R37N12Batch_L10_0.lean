import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R37N12Batch_L0_4
import ProfileG1R37N12Batch_L1_3
import ProfileG1R37N12Batch_L9_0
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
theorem one48 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 48 49 := by
  apply Between.one
  have shape : pieces1[48]! = (⟨457993387174,557499768508,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row48
  norm_num [Piece.Price,point,v48,args48,val,scale] at h ⊢ <;> exact h
end ProfileG1R37N12
