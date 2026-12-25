import Conjectures.TriangleLogSaving.Oa06.FixedScreen

namespace OA06Proof

set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe0 : safeRow 0 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe1 : safeRow 1 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe2 : safeRow 2 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe3 : safeRow 3 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe4 : safeRow 4 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe5 : safeRow 5 = true := by decide +kernel
set_option maxHeartbeats 245000000 in
set_option maxRecDepth 16384 in
lemma safe6 : safeRow 6 = true := by decide +kernel

end OA06Proof
