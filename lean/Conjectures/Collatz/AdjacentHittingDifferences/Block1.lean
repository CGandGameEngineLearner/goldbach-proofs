import Conjectures.Collatz.AdjacentHittingDifferences.Tiling
import Conjectures.Collatz.AdjacentHittingDifferences.Row19
import Conjectures.Collatz.AdjacentHittingDifferences.Row20
import Conjectures.Collatz.AdjacentHittingDifferences.Row21
import Conjectures.Collatz.AdjacentHittingDifferences.Row22
import Conjectures.Collatz.AdjacentHittingDifferences.Row23
import Conjectures.Collatz.AdjacentHittingDifferences.Row24
import Conjectures.Collatz.AdjacentHittingDifferences.Row25
import Conjectures.Collatz.AdjacentHittingDifferences.Row26
import Conjectures.Collatz.AdjacentHittingDifferences.Row27

-- BudgetBlock1
section
namespace FirstStops.High
open FirstStops.High.Vector
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay19 : checkPair sky book 19 amount19 amount20=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay20 : checkPair sky book 20 amount20 amount21=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay21 : checkPair sky book 21 amount21 amount22=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay22 : checkPair sky book 22 amount22 amount23=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay23 : checkPair sky book 23 amount23 amount24=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay24 : checkPair sky book 24 amount24 amount25=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay25 : checkPair sky book 25 amount25 amount26=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem pay26 : checkPair sky book 26 amount26 amount27=true := by decide +kernel
end FirstStops.High
end
