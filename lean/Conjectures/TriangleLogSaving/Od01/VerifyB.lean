import Mathlib
import Conjectures.TriangleLogSaving.Od01.Tables

/- CasesM2 -/

namespace Reed.Fence
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem partM3 : ((((plans.drop 175).drop 88).drop 13).take 12).all Plan.review = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem partM4 : (((((plans.drop 175).drop 88).drop 13).drop 12).take 8).all Plan.review = true := by
  decide +kernel
end Reed.Fence

/- CasesM3 -/

namespace Reed.Fence
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem partM5 : ((((((plans.drop 175).drop 88).drop 13).drop 12).drop 8).take 17).all Plan.review = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem partM6 : ((((((plans.drop 175).drop 88).drop 13).drop 12).drop 8).drop 17).all Plan.review = true := by
  decide +kernel
end Reed.Fence
