import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R73N12Batch_L0_3
import ProfileG1R73N12Batch_L0_4
import ProfileG1R73N12Batch_L1_2
import ProfileG1R73N12Batch_L8_0
import ProfileG1R73N12Batch_L8_1
open ScaledGrid
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R73N12
open ScaledGrid ExpLookup
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R73N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R73N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R73N12
set_option maxRecDepth 65536
theorem one80 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 80 81 := by
  apply Between.one
  have shape : pieces1[80]! = (⟨131878944447258,145381495526352,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row80
  norm_num [Piece.Price,point,v80,args80,val,scale] at h ⊢ <;> exact h
theorem one81 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 81 82 := by
  apply Between.one
  have shape : pieces1[81]! = (⟨145381495526352,160266473109777,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row81
  norm_num [Piece.Price,point,v81,args81,val,scale] at h ⊢ <;> exact h
theorem one82 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 82 83 := by
  apply Between.one
  have shape : pieces1[82]! = (⟨160266473109777,176675413639695,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row82
  norm_num [Piece.Price,point,v82,args82,val,scale] at h ⊢ <;> exact h
theorem one83 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 83 84 := by
  apply Between.one
  have shape : pieces1[83]! = (⟨176675413639695,194764344429502,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row83
  norm_num [Piece.Price,point,v83,args83,val,scale] at h ⊢ <;> exact h
end ProfileG1R73N12
