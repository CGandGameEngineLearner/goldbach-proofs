import Conjectures.TriangleLogSaving.Ov01.Sorted
import Conjectures.TriangleLogSaving.Ov01.Suff
import Conjectures.TriangleLogSaving.Ov01.Exclude

namespace OV01
open PairErasure Finset

/- The integer lists count supports, not choices of signals. We prove
   both inclusions before using the injective ordered parametrizations. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem counts [DecidablePred Exact]
    (c₂ : doublets.length = 187)
    (c₃ : triplets.length = 495 ∧ ∀ t ∈ triplets, certified t.1 t.2.1 t.2.2) :
    ((M.powersetCard 2).filter Exact).card = 187 ∧
    ((M.powersetCard 3).filter Exact).card = 495 := by
  have p : (M.powersetCard 2).filter Exact = doublets.toFinset.image two := by
    ext F
    rw [mem_filter,mem_powersetCard,mem_image]
    constructor
    · rintro ⟨⟨sub,c⟩,h⟩
      obtain ⟨i,hi,j,hj,ij,rfl⟩ := split2 sub c
      exact ⟨(i,j),List.mem_toFinset.mpr (only2 hi hj ij h),rfl⟩
    · rintro ⟨⟨i,j⟩,m,rfl⟩
      obtain ⟨sub,c,h⟩ := gives2 (List.mem_toFinset.mp m)
      exact ⟨⟨sub,c⟩,h⟩
  have t : (M.powersetCard 3).filter Exact = triplets.toFinset.image three := by
    ext F
    rw [mem_filter,mem_powersetCard,mem_image]
    constructor
    · rintro ⟨⟨sub,c⟩,h⟩
      obtain ⟨i,hi,j,hj,k,hk,ij,jk,rfl⟩ := split3 sub c
      exact ⟨(i,j,k),List.mem_toFinset.mpr (only3 hi hj hk ij jk h),rfl⟩
    · rintro ⟨⟨i,j,k⟩,m,rfl⟩
      have mt := List.mem_toFinset.mp m
      obtain ⟨sub,c,h⟩ := gives3 mt (c₃.2 _ mt)
      exact ⟨⟨sub,c⟩,h⟩
  rw [p,t,card_image_of_injOn faithful2,card_image_of_injOn faithful3,
      List.toFinset_card_of_nodup distinct2,List.toFinset_card_of_nodup distinct3]
  exact ⟨c₂,c₃.1⟩

end OV01
