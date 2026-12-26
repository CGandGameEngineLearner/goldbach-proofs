import Mathlib
import Conjectures.TriangleLogSaving.Od01.Tables

/- IndexM -/

namespace Reed.Fence

set_option maxRecDepth 65536 in
set_option maxHeartbeats 350000000 in
theorem lookupM : plans.map (fun p => (p.i,p.j)) = indexPairs := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem partM0 : (plans.take 175).all Plan.review = true := by
  decide +kernel

end Reed.Fence

/- CasesM1 -/

namespace Reed.Fence
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem partM1 : ((plans.drop 175).take 88).all Plan.review = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem partM2 : (((plans.drop 175).drop 88).take 13).all Plan.review = true := by
  decide +kernel
end Reed.Fence
