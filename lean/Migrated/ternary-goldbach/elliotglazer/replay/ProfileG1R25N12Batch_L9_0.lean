import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R25N12Batch_L0_0
import ProfileG1R25N12Batch_L0_1
import ProfileG1R25N12Batch_L0_2
import ProfileG1R25N12Batch_L0_4
import ProfileG1R25N12Batch_L1_0
import ProfileG1R25N12Batch_L1_1
import ProfileG1R25N12Batch_L1_3
import ProfileG1R25N12Batch_L7_1
import ProfileG1R25N12Batch_L8_0
open ScaledGrid
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R25N12
open ScaledGrid ExpLookup
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R25N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row36 : profilePrice (val (v36 0)) (val (v36 1)) (val (v36 2)) (val (v36 3)) 4047962620 1 (val (v36 5)) (val (v36 6)) (val (v36 7)) (val (v36 8)) ≤ 0.315 := by
  have h := scalar36
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v36,args36,val,scale]
#print axioms row25
end ProfileG1R25N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R25N12
set_option maxRecDepth 65536
theorem one25 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 25 26 := by
  apply Between.one
  have shape : pieces1[25]! = (⟨8254225113,8880983251,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row25
  norm_num [Piece.Price,point,v25,args25,val,scale] at h ⊢ <;> exact h
theorem one26 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 26 27 := by
  apply Between.one
  have shape : pieces1[26]! = (⟨8880983251,9539044263,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row26
  norm_num [Piece.Price,point,v26,args26,val,scale] at h ⊢ <;> exact h
theorem one27 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 27 28 := by
  apply Between.one
  have shape : pieces1[27]! = (⟨9539044263,10229971539,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row27
  norm_num [Piece.Price,point,v27,args27,val,scale] at h ⊢ <;> exact h
theorem one28 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 28 29 := by
  apply Between.one
  have shape : pieces1[28]! = (⟨10229971539,10955406558,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row28
  norm_num [Piece.Price,point,v28,args28,val,scale] at h ⊢ <;> exact h
theorem one29 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 29 30 := by
  apply Between.one
  have shape : pieces1[29]! = (⟨10955406558,12516779731,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row29
  norm_num [Piece.Price,point,v29,args29,val,scale] at h ⊢ <;> exact h
theorem one30 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 30 31 := by
  apply Between.one
  have shape : pieces1[30]! = (⟨12516779731,14238010374,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row30
  norm_num [Piece.Price,point,v30,args30,val,scale] at h ⊢ <;> exact h
theorem one31 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 31 32 := by
  apply Between.one
  have shape : pieces1[31]! = (⟨14238010374,16135465114,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row31
  norm_num [Piece.Price,point,v31,args31,val,scale] at h ⊢ <;> exact h
end ProfileG1R25N12
