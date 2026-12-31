import Conjectures.TriangleLogSaving.Dn01.Case1Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good1_15 : R1_15.all (checkRow B1 M1) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good1_20 : R1_20.all (checkRow B1 M1) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good1_25 : R1_25.all (checkRow B1 M1) = true := by decide +kernel

end Pack47
