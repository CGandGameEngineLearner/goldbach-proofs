import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R16N12Batch_L0_3
import ProfileG0R16N12Batch_L0_4
import ProfileG0R16N12Batch_L1_2
import ProfileG0R16N12Batch_L8_0
import ProfileG0R16N12Batch_L8_1
open ScaledGrid
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R16N12
open ScaledGrid ExpLookup
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R16N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R16N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R16N12
set_option maxRecDepth 65536
theorem one23 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 23 24 := by
  apply Between.one
  have shape : pieces0[23]! = (⟨1805235660949,2194732482556,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row23
  norm_num [Piece.Price,point,v23,args23,val,scale] at h ⊢ <;> exact h
theorem one24 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 24 25 := by
  apply Between.one
  have shape : pieces0[24]! = (⟨2194732482556,2668067494945,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row24
  norm_num [Piece.Price,point,v24,args24,val,scale] at h ⊢ <;> exact h
theorem one25 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 25 26 := by
  apply Between.one
  have shape : pieces0[25]! = (⟨2668067494945,3243286653424,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row25
  norm_num [Piece.Price,point,v25,args25,val,scale] at h ⊢ <;> exact h
theorem one26 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 26 27 := by
  apply Between.one
  have shape : pieces0[26]! = (⟨3243286653424,3942320258841,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row26
  norm_num [Piece.Price,point,v26,args26,val,scale] at h ⊢ <;> exact h
end ProfileG0R16N12
