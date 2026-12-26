import Conjectures.Collatz.AdjacentHittingDifferences.Tiling
import Conjectures.Collatz.AdjacentHittingDifferences.Row11
import Conjectures.Collatz.AdjacentHittingDifferences.Row12
import Conjectures.Collatz.AdjacentHittingDifferences.Row13
import Conjectures.Collatz.AdjacentHittingDifferences.Row14
import Conjectures.Collatz.AdjacentHittingDifferences.Row15
import Conjectures.Collatz.AdjacentHittingDifferences.Row16
import Conjectures.Collatz.AdjacentHittingDifferences.Row17
import Conjectures.Collatz.AdjacentHittingDifferences.Row18
import Conjectures.Collatz.AdjacentHittingDifferences.Row19

-- BudgetBlock0
section
namespace FirstStops.High
open FirstStops.High.Vector
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay11 : checkPair sky book 11 amount11 amount12=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay12 : checkPair sky book 12 amount12 amount13=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay13 : checkPair sky book 13 amount13 amount14=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay14 : checkPair sky book 14 amount14 amount15=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay15 : checkPair sky book 15 amount15 amount16=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay16 : checkPair sky book 16 amount16 amount17=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay17 : checkPair sky book 17 amount17 amount18=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay18 : checkPair sky book 18 amount18 amount19=true := by decide +kernel
end FirstStops.High
end
