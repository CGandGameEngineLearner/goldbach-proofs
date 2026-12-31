import Conjectures.TriangleLogSaving.Dn01.Case2Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good2_30 : R2_30.all (checkRow B2 M2) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good2_35 : R2_35.all (checkRow B2 M2) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good2_40 : R2_40.all (checkRow B2 M2) = true := by decide +kernel

end Pack47
