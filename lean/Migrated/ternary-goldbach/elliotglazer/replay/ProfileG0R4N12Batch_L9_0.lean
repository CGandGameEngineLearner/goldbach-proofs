import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R4N12Batch_L0_0
import ProfileG0R4N12Batch_L0_1
import ProfileG0R4N12Batch_L0_2
import ProfileG0R4N12Batch_L0_4
import ProfileG0R4N12Batch_L1_0
import ProfileG0R4N12Batch_L1_1
import ProfileG0R4N12Batch_L1_3
import ProfileG0R4N12Batch_L7_1
import ProfileG0R4N12Batch_L8_0
open ScaledGrid
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R4N12
open ScaledGrid ExpLookup
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R4N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row15 : profilePrice (val (v15 0)) (val (v15 1)) (val (v15 2)) (val (v15 3)) 100000000 1 (val (v15 5)) (val (v15 6)) (val (v15 7)) (val (v15 8)) ≤ 0.315 := by
  have h := scalar15
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v15,args15,val,scale]
#print axioms row4
end ProfileG0R4N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R4N12
set_option maxRecDepth 65536
theorem one4 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 4 5 := by
  apply Between.one
  have shape : pieces0[4]! = (⟨92889141385,139229082483,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row4
  norm_num [Piece.Price,point,v4,args4,val,scale] at h ⊢ <;> exact h
theorem one5 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 5 6 := by
  apply Between.one
  have shape : pieces0[5]! = (⟨139229082483,207665127256,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row5
  norm_num [Piece.Price,point,v5,args5,val,scale] at h ⊢ <;> exact h
theorem one6 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 6 7 := by
  apply Between.one
  have shape : pieces0[6]! = (⟨207665127256,229366156257,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row6
  norm_num [Piece.Price,point,v6,args6,val,scale] at h ⊢ <;> exact h
theorem one7 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 7 8 := by
  apply Between.one
  have shape : pieces0[7]! = (⟨229366156257,253288993382,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row7
  norm_num [Piece.Price,point,v7,args7,val,scale] at h ⊢ <;> exact h
theorem one8 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 8 9 := by
  apply Between.one
  have shape : pieces0[8]! = (⟨253288993382,279661113157,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row8
  norm_num [Piece.Price,point,v8,args8,val,scale] at h ⊢ <;> exact h
theorem one9 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 9 10 := by
  apply Between.one
  have shape : pieces0[9]! = (⟨279661113157,308733279550,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row9
  norm_num [Piece.Price,point,v9,args9,val,scale] at h ⊢ <;> exact h
theorem one10 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 10 11 := by
  apply Between.one
  have shape : pieces0[10]! = (⟨308733279550,340781930394,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row10
  norm_num [Piece.Price,point,v10,args10,val,scale] at h ⊢ <;> exact h
end ProfileG0R4N12
