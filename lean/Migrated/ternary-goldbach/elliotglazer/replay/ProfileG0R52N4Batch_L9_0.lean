import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R52N4Batch_L0_0
import ProfileG0R52N4Batch_L0_1
import ProfileG0R52N4Batch_L1_0
import ProfileG0R52N4Batch_L1_1
import ProfileG0R52N4Batch_L7_0
import ProfileG0R52N4Batch_L8_0
open ScaledGrid
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R52N4
open ScaledGrid ExpLookup
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R52N4
open ScaledGrid GoldbachEnergy
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row55 : profilePrice (val (v55 0)) (val (v55 1)) (val (v55 2)) (val (v55 3)) 100000000 1 (val (v55 5)) (val (v55 6)) (val (v55 7)) (val (v55 8)) ≤ 0.315 := by
  have h := scalar55
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v55,args55,val,scale]
#print axioms row52
end ProfileG0R52N4
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R52N4
set_option maxRecDepth 65536
theorem one52 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 52 53 := by
  apply Between.one
  have shape : pieces0[52]! = (⟨516224934614696,627341950819648,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row52
  norm_num [Piece.Price,point,v52,args52,val,scale] at h ⊢ <;> exact h
theorem one53 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 53 54 := by
  apply Between.one
  have shape : pieces0[53]! = (⟨627341950819648,762376619460303,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row53
  norm_num [Piece.Price,point,v53,args53,val,scale] at h ⊢ <;> exact h
theorem one54 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 54 55 := by
  apply Between.one
  have shape : pieces0[54]! = (⟨762376619460303,926477153812830,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row54
  norm_num [Piece.Price,point,v54,args54,val,scale] at h ⊢ <;> exact h
end ProfileG0R52N4
