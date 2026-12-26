import Conjectures.TriangleLogSaving.Pb03.PCFrames

/- Adapted for PB03 from rrnadesuwa's Ou04,
   goldbach-proofs ff81ac94af31a1074557311bac1b6604cc735c2a, Apache-2.0.
   We use new incidence and linear certificates and handle four-row cliques. -/
namespace PCFixed.Gale

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked1500 : Cover.check eval 1500 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked1650 : Cover.check eval 1650 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked1800 : Cover.check eval 1800 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked1950 : Cover.check eval 1950 150 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 50000000 in
theorem checked2100 : Cover.check eval 2100 150 = true := by decide +kernel

end PCFixed.Gale
