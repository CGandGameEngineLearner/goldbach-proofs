import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify000 : CheckedRange 3654 3686 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify001 : CheckedRange 3686 3723 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify002 : CheckedRange 3723 3744 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify003 : CheckedRange 3744 3770 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify004 : CheckedRange 3770 3801 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify005 : CheckedRange 3801 3835 := by decide +kernel

theorem span00 : CheckedRange 3654 3835 :=
  (CheckedRange.merge (CheckedRange.merge verify000 (CheckedRange.merge verify001 verify002)) (CheckedRange.merge verify003 (CheckedRange.merge verify004 verify005)))
end TapeRigidity.JD04.Scan
end
