import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG3R35N12Batch_L0_3
import ProfileG3R35N12Batch_L0_4
import ProfileG3R35N12Batch_L1_2
import ProfileG3R35N12Batch_L8_0
import ProfileG3R35N12Batch_L8_1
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
theorem one42 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 42 43 := by
  apply Between.one
  have shape : pieces3[42]! = (⟨1003963323632,2194732482556,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row42
  norm_num [Piece.Price,point,v42,args42,val,scale] at h ⊢ <;> exact h
theorem one43 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 43 44 := by
  apply Between.one
  have shape : pieces3[43]! = (⟨2194732482556,4791819052997,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row43
  norm_num [Piece.Price,point,v43,args43,val,scale] at h ⊢ <;> exact h
theorem one44 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 44 45 := by
  apply Between.one
  have shape : pieces3[44]! = (⟨4791819052997,10456106378402,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row44
  norm_num [Piece.Price,point,v44,args44,val,scale] at h ⊢ <;> exact h
theorem one45 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 45 46 := by
  apply Between.one
  have shape : pieces3[45]! = (⟨10456106378402,22810007580578,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row45
  norm_num [Piece.Price,point,v45,args45,val,scale] at h ⊢ <;> exact h
end ProfileG3R35N12
