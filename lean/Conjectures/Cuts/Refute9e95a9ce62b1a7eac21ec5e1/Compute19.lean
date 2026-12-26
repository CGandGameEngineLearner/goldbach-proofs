import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify114 : CheckedRange 9919 10013 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify115 : CheckedRange 10013 10091 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify116 : CheckedRange 10091 10161 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify117 : CheckedRange 10161 10236 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify118 : CheckedRange 10236 10332 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify119 : CheckedRange 10332 10411 := by decide +kernel

theorem span19 : CheckedRange 9919 10411 :=
  (CheckedRange.merge (CheckedRange.merge verify114 (CheckedRange.merge verify115 verify116)) (CheckedRange.merge verify117 (CheckedRange.merge verify118 verify119)))
end TapeRigidity.JD04.Scan
end
