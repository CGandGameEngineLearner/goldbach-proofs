import Conjectures.TriangleLogSaving.Oz04.Zp2Frames

/- Adapted for OZ04 from rrnadesuwa's Ou04,
   goldbach-proofs ff81ac94af31a1074557311bac1b6604cc735c2a, Apache-2.0.
   We use new incidence and linear certificates for each surviving table. -/
namespace RowZ2.Gale

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked0 : Cover.check eval 0 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked150 : Cover.check eval 150 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked300 : Cover.check eval 300 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked450 : Cover.check eval 450 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked600 : Cover.check eval 600 150 = true := by decide +kernel

end RowZ2.Gale
