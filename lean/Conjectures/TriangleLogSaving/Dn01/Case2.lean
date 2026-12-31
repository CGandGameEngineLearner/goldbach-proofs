import Conjectures.TriangleLogSaving.Dn01.Case2Part0
import Conjectures.TriangleLogSaving.Dn01.Case2Part1
import Conjectures.TriangleLogSaving.Dn01.Case2Part2

namespace Pack47

lemma all2 : R2.all (checkRow B2 M2) = true := by
  simp only [R2,List.all_append,good2_0,good2_5,good2_10,good2_15,good2_20,good2_25,good2_30,good2_35,good2_40,Bool.and_self]
set_option maxHeartbeats 1000000000 in
lemma cov2 : cover (holeList B2) R2 = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma valid2 : valid (mark B2) M2 F2 := by
  unfold valid
  decide +kernel
lemma free2 : ∀ i ∈ Finset.range 17, F2 i < 47 := by decide +kernel

end Pack47
