import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R85N12Batch_L0_0
import ProfileG1R85N12Batch_L0_1
import ProfileG1R85N12Batch_L0_2
import ProfileG1R85N12Batch_L0_4
import ProfileG1R85N12Batch_L1_0
import ProfileG1R85N12Batch_L1_1
import ProfileG1R85N12Batch_L1_3
import ProfileG1R85N12Batch_L7_1
import ProfileG1R85N12Batch_L8_0
open ScaledGrid
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R85N12
open ScaledGrid ExpLookup
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R85N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row96 : profilePrice (val (v96 0)) (val (v96 1)) (val (v96 2)) (val (v96 3)) 4047962620 1 (val (v96 5)) (val (v96 6)) (val (v96 7)) (val (v96 8)) ≤ 0.315 := by
  have h := scalar96
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v96,args96,val,scale]
#print axioms row85
end ProfileG1R85N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R85N12
set_option maxRecDepth 65536
theorem one85 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 85 86 := by
  apply Between.one
  have shape : pieces1[85]! = (⟨214705267277131,236687793974573,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row85
  norm_num [Piece.Price,point,v85,args85,val,scale] at h ⊢ <;> exact h
theorem one86 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 86 87 := by
  apply Between.one
  have shape : pieces1[86]! = (⟨236687793974573,260920949265133,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row86
  norm_num [Piece.Price,point,v86,args86,val,scale] at h ⊢ <;> exact h
theorem one87 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 87 88 := by
  apply Between.one
  have shape : pieces1[87]! = (⟨260920949265133,287635158392186,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row87
  norm_num [Piece.Price,point,v87,args87,val,scale] at h ⊢ <;> exact h
theorem one88 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 88 89 := by
  apply Between.one
  have shape : pieces1[88]! = (⟨287635158392186,317084438138347,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row88
  norm_num [Piece.Price,point,v88,args88,val,scale] at h ⊢ <;> exact h
theorem one89 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 89 90 := by
  apply Between.one
  have shape : pieces1[89]! = (⟨317084438138347,349548812188989,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row89
  norm_num [Piece.Price,point,v89,args89,val,scale] at h ⊢ <;> exact h
theorem one90 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 90 91 := by
  apply Between.one
  have shape : pieces1[90]! = (⟨349548812188989,385336973786974,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row90
  norm_num [Piece.Price,point,v90,args90,val,scale] at h ⊢ <;> exact h
theorem one91 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 91 92 := by
  apply Between.one
  have shape : pieces1[91]! = (⟨385336973786974,424789220996966,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row91
  norm_num [Piece.Price,point,v91,args91,val,scale] at h ⊢ <;> exact h
end ProfileG1R85N12
