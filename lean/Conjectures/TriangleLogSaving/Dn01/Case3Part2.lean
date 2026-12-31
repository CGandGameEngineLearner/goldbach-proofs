import Conjectures.TriangleLogSaving.Dn01.Case3Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good3_30 : R3_30.all (checkRow B3 M3) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good3_35 : R3_35.all (checkRow B3 M3) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good3_40 : R3_40.all (checkRow B3 M3) = true := by decide +kernel

end Pack47
