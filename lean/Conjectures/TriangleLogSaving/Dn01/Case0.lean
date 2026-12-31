import Conjectures.TriangleLogSaving.Dn01.Case0Part0
import Conjectures.TriangleLogSaving.Dn01.Case0Part1
import Conjectures.TriangleLogSaving.Dn01.Case0Part2

namespace Pack47

lemma all0 : R0.all (checkRow B0 M0) = true := by
  simp only [R0,List.all_append,good0_0,good0_5,good0_10,good0_15,good0_20,good0_25,good0_30,good0_35,good0_40,Bool.and_self]
set_option maxHeartbeats 1000000000 in
lemma cov0 : cover (holeList B0) R0 = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma valid0 : valid (mark B0) M0 F0 := by
  unfold valid
  decide +kernel
lemma free0 : ∀ i ∈ Finset.range 17, F0 i < 47 := by decide +kernel

end Pack47
