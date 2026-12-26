import Conjectures.TriangleLogSaving.Ol02.Left

namespace Slice
open Finset
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f8 : rect true 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f9 : rect true 1 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f10 : rect true 2 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f11 : rect true 3 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f12 : rect true 4 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f13 : rect true 5 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f14 : rect true 6 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
lemma f15 : rect true 7 := by decide +kernel

lemma rects (b : Bool) (z : ℕ) (h : z < 8) : rect b z := by
  cases b <;> interval_cases z
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5
  · exact f6
  · exact f7
  · exact f8
  · exact f9
  · exact f10
  · exact f11
  · exact f12
  · exact f13
  · exact f14
  · exact f15

lemma side {i : ℕ} (hi : i < 171) (b : Bool) :
    lo b (key b i) ≤ i ∧ i < top b (key b i) := by
  exact (show ∀ b : Bool, ∀ i ∈ range 171, lo b (key b i) ≤ i ∧ i < top b (key b i)
    by decide +kernel) b i (mem_range.mpr hi)

end Slice
