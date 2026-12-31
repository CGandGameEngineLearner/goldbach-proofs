import Conjectures.TriangleLogSaving.Dn01.Case1Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good1_30 : R1_30.all (checkRow B1 M1) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good1_35 : R1_35.all (checkRow B1 M1) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good1_40 : R1_40.all (checkRow B1 M1) = true := by decide +kernel

end Pack47
