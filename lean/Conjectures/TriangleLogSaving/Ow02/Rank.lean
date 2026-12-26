import Conjectures.TriangleLogSaving.Ow02.RowsA
import Conjectures.TriangleLogSaving.Ow02.RowsB
import Conjectures.TriangleLogSaving.Ow02.RowsC
import Conjectures.TriangleLogSaving.Ow02.RowsD

namespace OW02
open PairErasure Finset

private theorem checked (b : ℕ) (hb : b < 42) : checkRow b := by
  interval_cases b
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7
  · exact test8
  · exact test9
  · exact test10
  · exact test11
  · exact test12
  · exact test13
  · exact test14
  · exact test15
  · exact test16
  · exact test17
  · exact test18
  · exact test19
  · exact test20
  · exact test21
  · exact test22
  · exact test23
  · exact test24
  · exact test25
  · exact test26
  · exact test27
  · exact test28
  · exact test29
  · exact test30
  · exact test31
  · exact test32
  · exact test33
  · exact test34
  · exact test35
  · exact test36
  · exact test37
  · exact test38
  · exact test39
  · exact test40
  · exact test41

theorem verified_rank {b c : ℕ} (hc : c < 42) (hlt : b < c) :
    rankBit b c = true ↔ Sing (w b) (w c) := by
  rw [checked b (hlt.trans hc) c (mem_Ico.mpr ⟨hlt,hc⟩),flat_iff]

end OW02
