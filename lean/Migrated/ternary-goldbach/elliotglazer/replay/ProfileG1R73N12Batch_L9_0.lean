import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R73N12Batch_L0_0
import ProfileG1R73N12Batch_L0_1
import ProfileG1R73N12Batch_L0_2
import ProfileG1R73N12Batch_L0_4
import ProfileG1R73N12Batch_L1_0
import ProfileG1R73N12Batch_L1_1
import ProfileG1R73N12Batch_L1_3
import ProfileG1R73N12Batch_L7_1
import ProfileG1R73N12Batch_L8_0
open ScaledGrid
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R73N12
open ScaledGrid ExpLookup
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R73N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row84 : profilePrice (val (v84 0)) (val (v84 1)) (val (v84 2)) (val (v84 3)) 4047962620 1 (val (v84 5)) (val (v84 6)) (val (v84 7)) (val (v84 8)) ≤ 0.315 := by
  have h := scalar84
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v84,args84,val,scale]
#print axioms row73
end ProfileG1R73N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R73N12
set_option maxRecDepth 65536
theorem one73 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 73 74 := by
  apply Between.one
  have shape : pieces1[73]! = (⟨60464422502902,73480158679773,8,8,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row73
  norm_num [Piece.Price,point,v73,args73,val,scale] at h ⊢ <;> exact h
theorem one74 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 74 75 := by
  apply Between.one
  have shape : pieces1[74]! = (⟨73480158679773,81003689291346,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row74
  norm_num [Piece.Price,point,v74,args74,val,scale] at h ⊢ <;> exact h
theorem one75 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 75 76 := by
  apply Between.one
  have shape : pieces1[75]! = (⟨81003689291346,89297498649703,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row75
  norm_num [Piece.Price,point,v75,args75,val,scale] at h ⊢ <;> exact h
theorem one76 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 76 77 := by
  apply Between.one
  have shape : pieces1[76]! = (⟨89297498649703,98440449908111,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row76
  norm_num [Piece.Price,point,v76,args76,val,scale] at h ⊢ <;> exact h
theorem one77 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 77 78 := by
  apply Between.one
  have shape : pieces1[77]! = (⟨98440449908111,108519480435792,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row77
  norm_num [Piece.Price,point,v77,args77,val,scale] at h ⊢ <;> exact h
theorem one78 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 78 79 := by
  apply Between.one
  have shape : pieces1[78]! = (⟨108519480435792,119630428477265,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row78
  norm_num [Piece.Price,point,v78,args78,val,scale] at h ⊢ <;> exact h
theorem one79 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 79 80 := by
  apply Between.one
  have shape : pieces1[79]! = (⟨119630428477265,131878944447258,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row79
  norm_num [Piece.Price,point,v79,args79,val,scale] at h ⊢ <;> exact h
end ProfileG1R73N12
