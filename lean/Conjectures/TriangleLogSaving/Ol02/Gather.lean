import Conjectures.TriangleLogSaving.Ol02.Lists

namespace Paired

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma batchA : ∀ z ∈ [0,1,2,5], scan3 plans z = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma batchB : ∀ z ∈ [3,4,6], scan3 plans z = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma batchC : scan3 plans 7 = true := by decide +kernel

lemma gathered : scanned := by
  intro z hz
  have h : z ∈ [0,1,2,5] ∨ z ∈ [3,4,6] ∨ z = 7 := by simp;omega
  rcases h with a|b|rfl
  · exact batchA z a
  · exact batchB z b
  exact batchC

end Paired
