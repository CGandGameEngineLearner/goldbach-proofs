import Conjectures.TriangleLogSaving.Dn01.Case1Part0
import Conjectures.TriangleLogSaving.Dn01.Case1Part1
import Conjectures.TriangleLogSaving.Dn01.Case1Part2

namespace Pack47

lemma all1 : R1.all (checkRow B1 M1) = true := by
  simp only [R1,List.all_append,good1_0,good1_5,good1_10,good1_15,good1_20,good1_25,good1_30,good1_35,good1_40,Bool.and_self]
set_option maxHeartbeats 1000000000 in
lemma cov1 : cover (holeList B1) R1 = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma valid1 : valid (mark B1) M1 F1 := by
  unfold valid
  decide +kernel
lemma free1 : ∀ i ∈ Finset.range 17, F1 i < 47 := by decide +kernel

end Pack47
