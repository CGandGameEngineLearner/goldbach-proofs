import Conjectures.TriangleLogSaving.Ks05.SweepData

namespace KAO.SweepCert

-- Check a few first rows per kernel call to keep each reduction small.

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma block2 : ([8, 9, 10, 11] : List ℕ).all safeRow = true := by decide +kernel

end KAO.SweepCert
