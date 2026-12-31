import Conjectures.TriangleLogSaving.Dn01.Case3Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good3_0 : R3_0.all (checkRow B3 M3) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good3_5 : R3_5.all (checkRow B3 M3) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good3_10 : R3_10.all (checkRow B3 M3) = true := by decide +kernel

end Pack47
