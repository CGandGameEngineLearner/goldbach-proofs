import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R16N12Batch_L0_0
import ProfileG0R16N12Batch_L0_1
import ProfileG0R16N12Batch_L0_2
import ProfileG0R16N12Batch_L0_4
import ProfileG0R16N12Batch_L1_0
import ProfileG0R16N12Batch_L1_1
import ProfileG0R16N12Batch_L1_3
import ProfileG0R16N12Batch_L7_1
import ProfileG0R16N12Batch_L8_0
open ScaledGrid
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

end ProfileG0R16N12
open ScaledGrid ExpLookup
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
end ProfileG0R16N12
open ScaledGrid GoldbachEnergy
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem row27 : profilePrice (val (v27 0)) (val (v27 1)) (val (v27 2)) (val (v27 3)) 100000000 1 (val (v27 5)) (val (v27 6)) (val (v27 7)) (val (v27 8)) ≤ 0.315 := by
  have h := scalar27
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v27,args27,val,scale]
#print axioms row16
end ProfileG0R16N12
open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid
namespace ProfileG0R16N12
set_option maxRecDepth 65536
theorem one16 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 16 17 := by
  apply Between.one
  have shape : pieces0[16]! = (⟨557499768508,615017783305,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row16
  norm_num [Piece.Price,point,v16,args16,val,scale] at h ⊢ <;> exact h
theorem one17 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 17 18 := by
  apply Between.one
  have shape : pieces0[17]! = (⟨615017783305,678424642934,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row17
  norm_num [Piece.Price,point,v17,args17,val,scale] at h ⊢ <;> exact h
theorem one18 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 18 19 := by
  apply Between.one
  have shape : pieces0[18]! = (⟨678424642934,825378286095,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row18
  norm_num [Piece.Price,point,v18,args18,val,scale] at h ⊢ <;> exact h
theorem one19 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 19 20 := by
  apply Between.one
  have shape : pieces0[19]! = (⟨825378286095,1003963323632,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row19
  norm_num [Piece.Price,point,v19,args19,val,scale] at h ⊢ <;> exact h
theorem one20 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 20 21 := by
  apply Between.one
  have shape : pieces0[20]! = (⟨1003963323632,1220988331965,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row20
  norm_num [Piece.Price,point,v20,args20,val,scale] at h ⊢ <;> exact h
theorem one21 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 21 22 := by
  apply Between.one
  have shape : pieces0[21]! = (⟨1220988331965,1484727416112,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row21
  norm_num [Piece.Price,point,v21,args21,val,scale] at h ⊢ <;> exact h
theorem one22 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 22 23 := by
  apply Between.one
  have shape : pieces0[22]! = (⟨1484727416112,1805235660949,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row22
  norm_num [Piece.Price,point,v22,args22,val,scale] at h ⊢ <;> exact h
end ProfileG0R16N12
