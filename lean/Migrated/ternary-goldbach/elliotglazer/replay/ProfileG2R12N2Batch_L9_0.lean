import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG2R12N2Batch_L0_0
import ProfileG2R12N2Batch_L1_0
import ProfileG2R12N2Batch_L7_0
import ProfileG2R12N2Batch_L8_0
open ScaledGrid
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG2R12N2
open ScaledGrid ExpLookup
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG2R12N2
open ScaledGrid GoldbachEnergy
namespace ProfileG2R12N2
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row13 : profilePrice (val (v13 0)) (val (v13 1)) (val (v13 2)) (val (v13 3)) 100000000 1 (val (v13 5)) (val (v13 6)) (val (v13 7)) (val (v13 8)) ≤ 0.315 := by
  have h := scalar13
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v13,args13,val,scale]
#print axioms row12
end ProfileG2R12N2
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG2R12N2
set_option maxRecDepth 65536
theorem one12 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 12 13 := by
  apply Between.one
  have shape : pieces2[12]! = (⟨236687793974573,516224934614696,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row12
  norm_num [Piece.Price,point,v12,args12,val,scale] at h ⊢ <;> exact h
end ProfileG2R12N2
