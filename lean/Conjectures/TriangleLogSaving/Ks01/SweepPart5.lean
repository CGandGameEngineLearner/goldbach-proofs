import Conjectures.TriangleLogSaving.Ks01.SweepData

namespace KAO.SweepCert

-- Check a few first rows per kernel call to keep each reduction small.

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma block6 : ([24, 25, 26, 27] : List ℕ).all safeRow = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma block7 : ([28, 29, 30, 31] : List ℕ).all safeRow = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma block8 : ([33, 35, 52, 75] : List ℕ).all safeRow = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
lemma block9 : ([78] : List ℕ).all safeRow = true := by decide +kernel

end KAO.SweepCert
