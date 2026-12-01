import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R37N12Batch_L0_0
import ProfileG1R37N12Batch_L0_1
import ProfileG1R37N12Batch_L0_2
import ProfileG1R37N12Batch_L0_4
import ProfileG1R37N12Batch_L1_0
import ProfileG1R37N12Batch_L1_1
import ProfileG1R37N12Batch_L1_3
import ProfileG1R37N12Batch_L7_1
import ProfileG1R37N12Batch_L8_0
open ScaledGrid
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R37N12
open ScaledGrid ExpLookup
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R37N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row48 : profilePrice (val (v48 0)) (val (v48 1)) (val (v48 2)) (val (v48 3)) 4047962620 1 (val (v48 5)) (val (v48 6)) (val (v48 7)) (val (v48 8)) ≤ 0.315 := by
  have h := scalar48
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v48,args48,val,scale]
#print axioms row37
end ProfileG1R37N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R37N12
set_option maxRecDepth 65536
theorem one37 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 37 38 := by
  apply Between.one
  have shape : pieces1[37]! = (⟨49855364172,61511083986,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row37
  norm_num [Piece.Price,point,v37,args37,val,scale] at h ⊢ <;> exact h
theorem one38 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 38 39 := by
  apply Between.one
  have shape : pieces1[38]! = (⟨61511083986,75675667562,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row38
  norm_num [Piece.Price,point,v38,args38,val,scale] at h ⊢ <;> exact h
theorem one39 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 39 40 := by
  apply Between.one
  have shape : pieces1[39]! = (⟨75675667562,92889141385,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row39
  norm_num [Piece.Price,point,v39,args39,val,scale] at h ⊢ <;> exact h
theorem one40 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 40 41 := by
  apply Between.one
  have shape : pieces1[40]! = (⟨92889141385,113807771249,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row40
  norm_num [Piece.Price,point,v40,args40,val,scale] at h ⊢ <;> exact h
theorem one41 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 41 42 := by
  apply Between.one
  have shape : pieces1[41]! = (⟨113807771249,139229082483,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row41
  norm_num [Piece.Price,point,v41,args41,val,scale] at h ⊢ <;> exact h
theorem one42 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 42 43 := by
  apply Between.one
  have shape : pieces1[42]! = (⟨139229082483,170122265687,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row42
  norm_num [Piece.Price,point,v42,args42,val,scale] at h ⊢ <;> exact h
theorem one43 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 43 44 := by
  apply Between.one
  have shape : pieces1[43]! = (⟨170122265687,207665127256,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row43
  norm_num [Piece.Price,point,v43,args43,val,scale] at h ⊢ <;> exact h
end ProfileG1R37N12
