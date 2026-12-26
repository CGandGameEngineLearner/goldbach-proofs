import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify108 : CheckedRange 9605 9644 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify109 : CheckedRange 9644 9699 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify110 : CheckedRange 9699 9740 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify111 : CheckedRange 9740 9801 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify112 : CheckedRange 9801 9859 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify113 : CheckedRange 9859 9919 := by decide +kernel

theorem span18 : CheckedRange 9605 9919 :=
  (CheckedRange.merge (CheckedRange.merge verify108 (CheckedRange.merge verify109 verify110)) (CheckedRange.merge verify111 (CheckedRange.merge verify112 verify113)))
end TapeRigidity.JD04.Scan
end
