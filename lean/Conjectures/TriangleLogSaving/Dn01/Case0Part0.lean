import Conjectures.TriangleLogSaving.Dn01.Case0Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good0_0 : R0_0.all (checkRow B0 M0) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good0_5 : R0_5.all (checkRow B0 M0) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good0_10 : R0_10.all (checkRow B0 M0) = true := by decide +kernel

end Pack47
