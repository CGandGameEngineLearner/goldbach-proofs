import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R40N12Batch_L0_0
import ProfileG0R40N12Batch_L0_1
import ProfileG0R40N12Batch_L0_2
import ProfileG0R40N12Batch_L0_4
import ProfileG0R40N12Batch_L1_0
import ProfileG0R40N12Batch_L1_1
import ProfileG0R40N12Batch_L1_3
import ProfileG0R40N12Batch_L7_1
import ProfileG0R40N12Batch_L8_0
open ScaledGrid
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R40N12
open ScaledGrid ExpLookup
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R40N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row51 : profilePrice (val (v51 0)) (val (v51 1)) (val (v51 2)) (val (v51 3)) 100000000 1 (val (v51 5)) (val (v51 6)) (val (v51 7)) (val (v51 8)) ≤ 0.315 := by
  have h := scalar51
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v51,args51,val,scale]
#print axioms row40
end ProfileG0R40N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R40N12
set_option maxRecDepth 65536
theorem one40 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 40 41 := by
  apply Between.one
  have shape : pieces0[40]! = (⟨49754063583642,60464422502902,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row40
  norm_num [Piece.Price,point,v40,args40,val,scale] at h ⊢ <;> exact h
theorem one41 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 41 42 := by
  apply Between.one
  have shape : pieces0[41]! = (⟨60464422502902,73480158679773,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row41
  norm_num [Piece.Price,point,v41,args41,val,scale] at h ⊢ <;> exact h
theorem one42 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 42 43 := by
  apply Between.one
  have shape : pieces0[42]! = (⟨73480158679773,89297498649703,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row42
  norm_num [Piece.Price,point,v42,args42,val,scale] at h ⊢ <;> exact h
theorem one43 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 43 44 := by
  apply Between.one
  have shape : pieces0[43]! = (⟨89297498649703,108519480435792,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row43
  norm_num [Piece.Price,point,v43,args43,val,scale] at h ⊢ <;> exact h
theorem one44 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 44 45 := by
  apply Between.one
  have shape : pieces0[44]! = (⟨108519480435792,131878944447258,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row44
  norm_num [Piece.Price,point,v44,args44,val,scale] at h ⊢ <;> exact h
theorem one45 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 45 46 := by
  apply Between.one
  have shape : pieces0[45]! = (⟨131878944447258,160266473109777,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row45
  norm_num [Piece.Price,point,v45,args45,val,scale] at h ⊢ <;> exact h
theorem one46 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 46 47 := by
  apply Between.one
  have shape : pieces0[46]! = (⟨160266473109777,194764344429502,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row46
  norm_num [Piece.Price,point,v46,args46,val,scale] at h ⊢ <;> exact h
end ProfileG0R40N12
