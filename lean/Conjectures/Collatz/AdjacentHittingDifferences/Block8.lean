import Conjectures.Collatz.AdjacentHittingDifferences.Tiling
import Conjectures.Collatz.AdjacentHittingDifferences.Row75
import Conjectures.Collatz.AdjacentHittingDifferences.Row76
import Conjectures.Collatz.AdjacentHittingDifferences.Row77
import Conjectures.Collatz.AdjacentHittingDifferences.Row78
import Conjectures.Collatz.AdjacentHittingDifferences.Row79

-- BudgetBlock8
section
namespace FirstStops.High
open FirstStops.High.Vector
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay75 : checkPair sky book 75 amount75 amount76=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay76 : checkPair sky book 76 amount76 amount77=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay77 : checkPair sky book 77 amount77 amount78=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay78 : checkPair sky book 78 amount78 amount79=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay79 : checkPair sky book 79 amount79 amount79=true := by decide +kernel
end FirstStops.High
end
