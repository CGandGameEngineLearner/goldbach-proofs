import Conjectures.TriangleLogSaving.Lp08.Prime

namespace LP08

set_option maxHeartbeats 0 in
theorem bigPrimes : Covered := by
  intro i
  fin_cases i <;> decide +kernel

end LP08
