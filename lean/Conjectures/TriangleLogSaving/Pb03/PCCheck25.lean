import Conjectures.TriangleLogSaving.Pb03.PCFrames

/- Adapted for PB03 from rrnadesuwa's Ou04,
   goldbach-proofs ff81ac94af31a1074557311bac1b6604cc735c2a, Apache-2.0.
   We use new incidence and linear certificates and handle four-row cliques. -/
namespace PCFixed.Gale

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked3750 : Cover.check eval 3750 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked3900 : Cover.check eval 3900 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked4050 : Cover.check eval 4050 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked4200 : Cover.check eval 4200 30 = true := by decide +kernel

end PCFixed.Gale
