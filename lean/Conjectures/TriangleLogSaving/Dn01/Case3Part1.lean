import Conjectures.TriangleLogSaving.Dn01.Case3Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good3_15 : R3_15.all (checkRow B3 M3) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good3_20 : R3_20.all (checkRow B3 M3) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good3_25 : R3_25.all (checkRow B3 M3) = true := by decide +kernel

end Pack47
