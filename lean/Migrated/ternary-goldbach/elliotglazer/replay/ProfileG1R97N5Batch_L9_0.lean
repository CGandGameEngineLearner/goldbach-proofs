import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R97N5Batch_L0_0
import ProfileG1R97N5Batch_L0_1
import ProfileG1R97N5Batch_L1_0
import ProfileG1R97N5Batch_L1_1
import ProfileG1R97N5Batch_L7_0
import ProfileG1R97N5Batch_L8_0
open ScaledGrid
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R97N5
open ScaledGrid ExpLookup
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R97N5
open ScaledGrid GoldbachEnergy
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row101 : profilePrice (val (v101 0)) (val (v101 1)) (val (v101 2)) (val (v101 3)) 4047962620 1 (val (v101 5)) (val (v101 6)) (val (v101 7)) (val (v101 8)) ≤ 0.315 := by
  have h := scalar101
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v101,args101,val,scale]
#print axioms row97
end ProfileG1R97N5
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R97N5
set_option maxRecDepth 65536
theorem one97 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 97 98 := by
  apply Between.one
  have shape : pieces1[97]! = (⟨691571300702310,762376619460303,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row97
  norm_num [Piece.Price,point,v97,args97,val,scale] at h ⊢ <;> exact h
theorem one98 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 98 99 := by
  apply Between.one
  have shape : pieces1[98]! = (⟨762376619460303,840431171990875,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row98
  norm_num [Piece.Price,point,v98,args98,val,scale] at h ⊢ <;> exact h
theorem one99 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 99 100 := by
  apply Between.one
  have shape : pieces1[99]! = (⟨840431171990875,926477153812830,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row99
  norm_num [Piece.Price,point,v99,args99,val,scale] at h ⊢ <;> exact h
theorem one100 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 100 101 := by
  apply Between.one
  have shape : pieces1[100]! = (⟨926477153812830,1021332748363888,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row100
  norm_num [Piece.Price,point,v100,args100,val,scale] at h ⊢ <;> exact h
end ProfileG1R97N5
