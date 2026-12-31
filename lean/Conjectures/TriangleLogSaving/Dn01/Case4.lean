import Conjectures.TriangleLogSaving.Dn01.Case4Part0
import Conjectures.TriangleLogSaving.Dn01.Case4Part1
import Conjectures.TriangleLogSaving.Dn01.Case4Part2

namespace Pack47

lemma all4 : R4.all (checkRow B4 M4) = true := by
  simp only [R4,List.all_append,good4_0,good4_5,good4_10,good4_15,good4_20,good4_25,good4_30,good4_35,good4_40,Bool.and_self]
set_option maxHeartbeats 1000000000 in
lemma cov4 : cover (holeList B4) R4 = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma valid4 : valid (mark B4) M4 F4 := by
  unfold valid
  decide +kernel
lemma free4 : ∀ i ∈ Finset.range 17, F4 i < 47 := by decide +kernel

end Pack47
