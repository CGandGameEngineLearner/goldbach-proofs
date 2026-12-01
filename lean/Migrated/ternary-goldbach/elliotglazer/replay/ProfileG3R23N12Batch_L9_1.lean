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
import ProfileG3R23N12Batch_L0_4
import ProfileG3R23N12Batch_L0_5
import ProfileG3R23N12Batch_L0_6
import ProfileG3R23N12Batch_L1_2
import ProfileG3R23N12Batch_L8_0
import ProfileG3R23N12Batch_L8_1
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
theorem one30 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 30 31 := by
  apply Between.one
  have shape : pieces3[30]! = (⟨1320344039,1458861420,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row30
  norm_num [Piece.Price,point,v30,args30,val,scale] at h ⊢ <;> exact h
theorem one31 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 31 32 := by
  apply Between.one
  have shape : pieces3[31]! = (⟨1458861420,1746231225,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row31
  norm_num [Piece.Price,point,v31,args31,val,scale] at h ⊢ <;> exact h
theorem one32 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 32 33 := by
  apply Between.one
  have shape : pieces3[32]! = (⟨1746231225,2047953458,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row32
  norm_num [Piece.Price,point,v32,args32,val,scale] at h ⊢ <;> exact h
theorem one33 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 33 34 := by
  apply Between.one
  have shape : pieces3[33]! = (⟨2047953458,3413250864,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row33
  norm_num [Piece.Price,point,v33,args33,val,scale] at h ⊢ <;> exact h
end ProfileG3R23N12
