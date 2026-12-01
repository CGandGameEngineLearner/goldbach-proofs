import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R61N12Batch_L0_0
import ProfileG1R61N12Batch_L0_1
import ProfileG1R61N12Batch_L0_2
import ProfileG1R61N12Batch_L0_4
import ProfileG1R61N12Batch_L1_0
import ProfileG1R61N12Batch_L1_1
import ProfileG1R61N12Batch_L1_3
import ProfileG1R61N12Batch_L7_1
import ProfileG1R61N12Batch_L8_0
open ScaledGrid
namespace ProfileG1R61N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R61N12
open ScaledGrid ExpLookup
namespace ProfileG1R61N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R61N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R61N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row72 : profilePrice (val (v72 0)) (val (v72 1)) (val (v72 2)) (val (v72 3)) 4047962620 1 (val (v72 5)) (val (v72 6)) (val (v72 7)) (val (v72 8)) ≤ 0.315 := by
  have h := scalar72
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v72,args72,val,scale]
#print axioms row61
end ProfileG1R61N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R61N12
set_option maxRecDepth 65536
theorem one61 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 61 62 := by
  apply Between.one
  have shape : pieces1[61]! = (⟨5824170281433,7078732461141,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row61
  norm_num [Piece.Price,point,v61,args61,val,scale] at h ⊢ <;> exact h
theorem one62 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 62 63 := by
  apply Between.one
  have shape : pieces1[62]! = (⟨7078732461141,8603335928835,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row62
  norm_num [Piece.Price,point,v62,args62,val,scale] at h ⊢ <;> exact h
theorem one63 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 63 64 := by
  apply Between.one
  have shape : pieces1[63]! = (⟨8603335928835,10456106378402,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row63
  norm_num [Piece.Price,point,v63,args63,val,scale] at h ⊢ <;> exact h
theorem one64 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 64 65 := by
  apply Between.one
  have shape : pieces1[64]! = (⟨10456106378402,12707680910090,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row64
  norm_num [Piece.Price,point,v64,args64,val,scale] at h ⊢ <;> exact h
theorem one65 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 65 66 := by
  apply Between.one
  have shape : pieces1[65]! = (⟨12707680910090,15443901078616,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row65
  norm_num [Piece.Price,point,v65,args65,val,scale] at h ⊢ <;> exact h
theorem one66 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 66 67 := by
  apply Between.one
  have shape : pieces1[66]! = (⟨15443901078616,18769085612938,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row66
  norm_num [Piece.Price,point,v66,args66,val,scale] at h ⊢ <;> exact h
theorem one67 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 67 68 := by
  apply Between.one
  have shape : pieces1[67]! = (⟨18769085612938,22810007580578,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row67
  norm_num [Piece.Price,point,v67,args67,val,scale] at h ⊢ <;> exact h
end ProfileG1R61N12
