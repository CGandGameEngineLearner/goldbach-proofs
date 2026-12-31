import Conjectures.TriangleLogSaving.Dn01.Case3Part0
import Conjectures.TriangleLogSaving.Dn01.Case3Part1
import Conjectures.TriangleLogSaving.Dn01.Case3Part2

namespace Pack47

lemma all3 : R3.all (checkRow B3 M3) = true := by
  simp only [R3,List.all_append,good3_0,good3_5,good3_10,good3_15,good3_20,good3_25,good3_30,good3_35,good3_40,Bool.and_self]
set_option maxHeartbeats 1000000000 in
lemma cov3 : cover (holeList B3) R3 = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma valid3 : valid (mark B3) M3 F3 := by
  unfold valid
  decide +kernel
lemma free3 : ∀ i ∈ Finset.range 17, F3 i < 47 := by decide +kernel

end Pack47
