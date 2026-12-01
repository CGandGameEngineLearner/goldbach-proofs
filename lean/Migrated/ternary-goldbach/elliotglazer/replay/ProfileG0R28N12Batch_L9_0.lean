import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R28N12Batch_L0_0
import ProfileG0R28N12Batch_L0_1
import ProfileG0R28N12Batch_L0_2
import ProfileG0R28N12Batch_L0_4
import ProfileG0R28N12Batch_L1_0
import ProfileG0R28N12Batch_L1_1
import ProfileG0R28N12Batch_L1_3
import ProfileG0R28N12Batch_L7_1
import ProfileG0R28N12Batch_L8_0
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
theorem row39 : profilePrice (val (v39 0)) (val (v39 1)) (val (v39 2)) (val (v39 3)) 100000000 1 (val (v39 5)) (val (v39 6)) (val (v39 7)) (val (v39 8)) ≤ 0.315 := by
  have h := scalar39
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v39,args39,val,scale]
#print axioms row28
end ProfileG0R28N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R28N12
set_option maxRecDepth 65536
theorem one28 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 28 29 := by
  apply Between.one
  have shape : pieces0[28]! = (⟨4791819052997,5824170281433,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row28
  norm_num [Piece.Price,point,v28,args28,val,scale] at h ⊢ <;> exact h
theorem one29 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 29 30 := by
  apply Between.one
  have shape : pieces0[29]! = (⟨5824170281433,7078732461141,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row29
  norm_num [Piece.Price,point,v29,args29,val,scale] at h ⊢ <;> exact h
theorem one30 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 30 31 := by
  apply Between.one
  have shape : pieces0[30]! = (⟨7078732461141,8603335928835,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row30
  norm_num [Piece.Price,point,v30,args30,val,scale] at h ⊢ <;> exact h
theorem one31 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 31 32 := by
  apply Between.one
  have shape : pieces0[31]! = (⟨8603335928835,10456106378402,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row31
  norm_num [Piece.Price,point,v31,args31,val,scale] at h ⊢ <;> exact h
theorem one32 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 32 33 := by
  apply Between.one
  have shape : pieces0[32]! = (⟨10456106378402,12707680910090,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row32
  norm_num [Piece.Price,point,v32,args32,val,scale] at h ⊢ <;> exact h
theorem one33 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 33 34 := by
  apply Between.one
  have shape : pieces0[33]! = (⟨12707680910090,15443901078616,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row33
  norm_num [Piece.Price,point,v33,args33,val,scale] at h ⊢ <;> exact h
theorem one34 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 34 35 := by
  apply Between.one
  have shape : pieces0[34]! = (⟨15443901078616,18769085612938,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row34
  norm_num [Piece.Price,point,v34,args34,val,scale] at h ⊢ <;> exact h
end ProfileG0R28N12
