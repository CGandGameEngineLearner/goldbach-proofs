import Conjectures.TriangleLogSaving.Pa05.Dim.Support

/- SPDX-License-Identifier: Apache-2.0
   Each step finds an exact old support with a fresh pivot. -/
namespace CollisionSpan
open Finset XFour

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
lemma ladder : oldLadder.length = 119 ∧ triangular S oldLadder ∧
    ∀ t ∈ oldLadder, t.1 < 682 := by decide +kernel

theorem base_lower : 119 ≤ Module.finrank ℝ (space M) := by
  rw [← ladder.1]
  refine tri_lower _ S _ ladder.2.1 ?_
  intro t ht
  obtain ⟨w,v,hw,hv,sq,_,hf⟩ := fromTable t.1 (ladder.2.2 t ht)
  have h : equalOn M w v := by
    intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact sq i hi
  have hd : dir M (obs w v) := ⟨w,v,hw,hv,h,rfl⟩
  refine ⟨obs w v, Submodule.subset_span hd,?_⟩
  intro i
  have hi : i.val ∈ I := mem_range.mpr i.isLt
  rw [← hf,mem_filter,and_iff_right hi,obs,sub_ne_zero]

end CollisionSpan
