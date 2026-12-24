import Conjectures.TriangleLogSaving.Nc03.RawData

namespace NC03Core

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_rowMasks0 : allRowMasks0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_rowMasks1 : allRowMasks1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_rowMasks2 : allRowMasks2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_rowLists : allRowLists = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_pts175 : allPts175 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_pts171 : allPts171 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_qPts : allQPts = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_adjG0 : allAdjG0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_adjG1 : allAdjG1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_ndG0 : allNdG0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_ndG1 : allNdG1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_parents : allParents = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_primes_len : primes169_len = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_primes_asc : primes169_asc = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_primes_all : primes169_allPrime = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_primes_complete : primes169_complete = true := by decide +kernel

end NC03Core
