import Conjectures.TriangleLogSaving.Dn01.Case2Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good2_0 : R2_0.all (checkRow B2 M2) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good2_5 : R2_5.all (checkRow B2 M2) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good2_10 : R2_10.all (checkRow B2 M2) = true := by decide +kernel

end Pack47
