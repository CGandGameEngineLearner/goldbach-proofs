import Conjectures.Cuts.Refuteb3dc1f2d1d50e4e33dfb776c.Geometry

open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem osLaterProof : ((List.range 13).all fun i => otInsideCheck osJudge (i+13) (otCells (i+13))) = true := by
  decide +kernel
