import Conjectures.TriangleLogSaving.Dn01.Case0Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good0_15 : R0_15.all (checkRow B0 M0) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good0_20 : R0_20.all (checkRow B0 M0) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good0_25 : R0_25.all (checkRow B0 M0) = true := by decide +kernel

end Pack47
