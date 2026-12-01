import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R49N12Batch_L0_0
import ProfileG1R49N12Batch_L0_1
import ProfileG1R49N12Batch_L0_2
import ProfileG1R49N12Batch_L0_4
import ProfileG1R49N12Batch_L1_0
import ProfileG1R49N12Batch_L1_1
import ProfileG1R49N12Batch_L1_3
import ProfileG1R49N12Batch_L7_1
import ProfileG1R49N12Batch_L8_0
open ScaledGrid
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R49N12
open ScaledGrid ExpLookup
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R49N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R49N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row60 : profilePrice (val (v60 0)) (val (v60 1)) (val (v60 2)) (val (v60 3)) 4047962620 1 (val (v60 5)) (val (v60 6)) (val (v60 7)) (val (v60 8)) ≤ 0.315 := by
  have h := scalar60
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v60,args60,val,scale]
#print axioms row49
end ProfileG1R49N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R49N12
set_option maxRecDepth 65536
theorem one49 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 49 50 := by
  apply Between.one
  have shape : pieces1[49]! = (⟨557499768508,678424642934,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row49
  norm_num [Piece.Price,point,v49,args49,val,scale] at h ⊢ <;> exact h
theorem one50 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 50 51 := by
  apply Between.one
  have shape : pieces1[50]! = (⟨678424642934,825378286095,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row50
  norm_num [Piece.Price,point,v50,args50,val,scale] at h ⊢ <;> exact h
theorem one51 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 51 52 := by
  apply Between.one
  have shape : pieces1[51]! = (⟨825378286095,1003963323632,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row51
  norm_num [Piece.Price,point,v51,args51,val,scale] at h ⊢ <;> exact h
theorem one52 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 52 53 := by
  apply Between.one
  have shape : pieces1[52]! = (⟨1003963323632,1220988331965,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row52
  norm_num [Piece.Price,point,v52,args52,val,scale] at h ⊢ <;> exact h
theorem one53 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 53 54 := by
  apply Between.one
  have shape : pieces1[53]! = (⟨1220988331965,1484727416112,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row53
  norm_num [Piece.Price,point,v53,args53,val,scale] at h ⊢ <;> exact h
theorem one54 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 54 55 := by
  apply Between.one
  have shape : pieces1[54]! = (⟨1484727416112,1805235660949,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row54
  norm_num [Piece.Price,point,v54,args54,val,scale] at h ⊢ <;> exact h
theorem one55 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 55 56 := by
  apply Between.one
  have shape : pieces1[55]! = (⟨1805235660949,2194732482556,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row55
  norm_num [Piece.Price,point,v55,args55,val,scale] at h ⊢ <;> exact h
end ProfileG1R49N12
