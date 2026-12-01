import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R28N12Batch_L0_3
import ProfileG0R28N12Batch_L0_4
import ProfileG0R28N12Batch_L1_2
import ProfileG0R28N12Batch_L8_0
import ProfileG0R28N12Batch_L8_1
open ScaledGrid
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R28N12
open ScaledGrid ExpLookup
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R28N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R28N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R28N12
set_option maxRecDepth 65536
theorem one35 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 35 36 := by
  apply Between.one
  have shape : pieces0[35]! = (⟨18769085612938,22810007580578,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row35
  norm_num [Piece.Price,point,v35,args35,val,scale] at h ⊢ <;> exact h
theorem one36 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 36 37 := by
  apply Between.one
  have shape : pieces0[36]! = (⟨22810007580578,27720727626340,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row36
  norm_num [Piece.Price,point,v36,args36,val,scale] at h ⊢ <;> exact h
theorem one37 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 37 38 := by
  apply Between.one
  have shape : pieces0[37]! = (⟨27720727626340,33688467553261,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row37
  norm_num [Piece.Price,point,v37,args37,val,scale] at h ⊢ <;> exact h
theorem one38 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 38 39 := by
  apply Between.one
  have shape : pieces0[38]! = (⟨33688467553261,40940748176770,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row38
  norm_num [Piece.Price,point,v38,args38,val,scale] at h ⊢ <;> exact h
end ProfileG0R28N12
