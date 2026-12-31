import Conjectures.TriangleLogSaving.Dn01.Case0Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good0_30 : R0_30.all (checkRow B0 M0) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good0_35 : R0_35.all (checkRow B0 M0) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good0_40 : R0_40.all (checkRow B0 M0) = true := by decide +kernel

end Pack47
