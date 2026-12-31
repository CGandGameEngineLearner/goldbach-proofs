import Conjectures.TriangleLogSaving.Dn01.Case4Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good4_30 : R4_30.all (checkRow B4 M4) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good4_35 : R4_35.all (checkRow B4 M4) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good4_40 : R4_40.all (checkRow B4 M4) = true := by decide +kernel

end Pack47
