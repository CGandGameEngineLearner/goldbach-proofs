import Conjectures.TriangleLogSaving.Dn01.Case4Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good4_15 : R4_15.all (checkRow B4 M4) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good4_20 : R4_20.all (checkRow B4 M4) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good4_25 : R4_25.all (checkRow B4 M4) = true := by decide +kernel

end Pack47
