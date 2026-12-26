import Conjectures.Cuts.Refuteb3dc1f2d1d50e4e33dfb776c.Geometry

open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem osSmallProof : otLittleCheck osJudge = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem osOuterProof : otOuterCheck osJudge = true := by
  decide +kernel
