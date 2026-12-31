import Conjectures.TriangleLogSaving.Dn01.Case4Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good4_0 : R4_0.all (checkRow B4 M4) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good4_5 : R4_5.all (checkRow B4 M4) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good4_10 : R4_10.all (checkRow B4 M4) = true := by decide +kernel

end Pack47
