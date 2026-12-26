import Conjectures.TriangleLogSaving.Oz03.Zp2Frames

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

/- Adapted for OZ04 from rrnadesuwa's Ou04,
   goldbach-proofs ff81ac94af31a1074557311bac1b6604cc735c2a, Apache-2.0.
   We use new incidence and linear certificates for each surviving table. -/
namespace OZ03Rows2.Gale

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked2250 : Cover.check eval 2250 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked2400 : Cover.check eval 2400 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked2550 : Cover.check eval 2550 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked2700 : Cover.check eval 2700 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked2850 : Cover.check eval 2850 150 = true := by decide +kernel

end OZ03Rows2.Gale
