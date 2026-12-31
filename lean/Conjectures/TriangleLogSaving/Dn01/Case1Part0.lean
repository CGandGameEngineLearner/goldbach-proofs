import Conjectures.TriangleLogSaving.Dn01.Case1Data

namespace Pack47

set_option maxHeartbeats 1000000000 in
lemma good1_0 : R1_0.all (checkRow B1 M1) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good1_5 : R1_5.all (checkRow B1 M1) = true := by decide +kernel
set_option maxHeartbeats 1000000000 in
lemma good1_10 : R1_10.all (checkRow B1 M1) = true := by decide +kernel

end Pack47
