import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R85N12Batch_L0_3
import ProfileG1R85N12Batch_L0_4
import ProfileG1R85N12Batch_L1_2
import ProfileG1R85N12Batch_L8_0
import ProfileG1R85N12Batch_L8_1
open ScaledGrid
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R85N12
open ScaledGrid ExpLookup
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R85N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R85N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R85N12
set_option maxRecDepth 65536
theorem one92 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 92 93 := by
  apply Between.one
  have shape : pieces1[92]! = (⟨424789220996966,468280692489761,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row92
  norm_num [Piece.Price,point,v92,args92,val,scale] at h ⊢ <;> exact h
theorem one93 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 93 94 := by
  apply Between.one
  have shape : pieces1[93]! = (⟨468280692489761,516224934614696,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row93
  norm_num [Piece.Price,point,v93,args93,val,scale] at h ⊢ <;> exact h
theorem one94 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 94 95 := by
  apply Between.one
  have shape : pieces1[94]! = (⟨516224934614696,569077833678252,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row94
  norm_num [Piece.Price,point,v94,args94,val,scale] at h ⊢ <;> exact h
theorem one95 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 95 96 := by
  apply Between.one
  have shape : pieces1[95]! = (⟨569077833678252,627341950819648,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row95
  norm_num [Piece.Price,point,v95,args95,val,scale] at h ⊢ <;> exact h
end ProfileG1R85N12
