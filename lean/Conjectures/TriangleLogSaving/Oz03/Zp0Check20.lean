import Conjectures.TriangleLogSaving.Oz03.Zp0Frames

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

/- Adapted for OZ04 from rrnadesuwa's Ou04,
   goldbach-proofs ff81ac94af31a1074557311bac1b6604cc735c2a, Apache-2.0.
   We use new incidence and linear certificates for each surviving table. -/
namespace OZ03Rows0.Gale

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked3000 : Cover.check eval 3000 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked3150 : Cover.check eval 3150 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked3300 : Cover.check eval 3300 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked3450 : Cover.check eval 3450 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked3600 : Cover.check eval 3600 150 = true := by decide +kernel

end OZ03Rows0.Gale
