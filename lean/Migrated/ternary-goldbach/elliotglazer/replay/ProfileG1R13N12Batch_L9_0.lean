import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileNumbers
import ProfileG1R13N12Batch_L0_0
import ProfileG1R13N12Batch_L0_1
import ProfileG1R13N12Batch_L0_2
import ProfileG1R13N12Batch_L0_4
import ProfileG1R13N12Batch_L1_0
import ProfileG1R13N12Batch_L1_1
import ProfileG1R13N12Batch_L1_3
import ProfileG1R13N12Batch_L7_1
import ProfileG1R13N12Batch_L8_0
open ScaledGrid
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG1R13N12
open ScaledGrid ExpLookup
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG1R13N12
open ScaledGrid GoldbachEnergy
namespace ProfileG1R13N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row24 : profilePrice (val (v24 0)) (val (v24 1)) (val (v24 2)) (val (v24 3)) 4047962620 1 (val (v24 5)) (val (v24 6)) (val (v24 7)) (val (v24 8)) ≤ 0.315 := by
  have h := scalar24
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v24,args24,val,scale]
#print axioms row13
end ProfileG1R13N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG1R13N12
set_option maxRecDepth 65536
theorem one13 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 13 14 := by
  apply Between.one
  have shape : pieces1[13]! = (⟨4202438405,4626833697,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row13
  norm_num [Piece.Price,point,v13,args13,val,scale] at h ⊢ <;> exact h
theorem one14 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 14 15 := by
  apply Between.one
  have shape : pieces1[14]! = (⟨4626833697,5072425032,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row14
  norm_num [Piece.Price,point,v14,args14,val,scale] at h ⊢ <;> exact h
theorem one15 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 15 16 := by
  apply Between.one
  have shape : pieces1[15]! = (⟨5072425032,5540271024,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row15
  norm_num [Piece.Price,point,v15,args15,val,scale] at h ⊢ <;> exact h
theorem one16 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 16 17 := by
  apply Between.one
  have shape : pieces1[16]! = (⟨5540271024,6031483165,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row16
  norm_num [Piece.Price,point,v16,args16,val,scale] at h ⊢ <;> exact h
theorem one17 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 17 18 := by
  apply Between.one
  have shape : pieces1[17]! = (⟨6031483165,6286213984,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row17
  norm_num [Piece.Price,point,v17,args17,val,scale] at h ⊢ <;> exact h
theorem one18 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 18 19 := by
  apply Between.one
  have shape : pieces1[18]! = (⟨6286213984,6547228454,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row18
  norm_num [Piece.Price,point,v18,args18,val,scale] at h ⊢ <;> exact h
theorem one19 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 19 20 := by
  apply Between.one
  have shape : pieces1[19]! = (⟨6547228454,6814681576,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row19
  norm_num [Piece.Price,point,v19,args19,val,scale] at h ⊢ <;> exact h
end ProfileG1R13N12
