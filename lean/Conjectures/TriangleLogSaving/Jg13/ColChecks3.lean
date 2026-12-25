import Conjectures.TriangleLogSaving.Jg13.PrimeConst

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13KPrime
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_colMask3 : rangeSliceAll 127 40 checkColMask = true := by decide +kernel
end JG13KPrime
