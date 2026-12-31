import Conjectures.TriangleLogSaving.Dn01.Case2Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good2_15 : R2_15.all (checkRow B2 M2) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good2_20 : R2_20.all (checkRow B2 M2) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good2_25 : R2_25.all (checkRow B2 M2) = true := by decide +kernel

end Pack47
