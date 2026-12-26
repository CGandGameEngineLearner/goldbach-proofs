import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify102 : CheckedRange 9352 9405 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify103 : CheckedRange 9405 9478 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify104 : CheckedRange 9478 9507 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify105 : CheckedRange 9507 9537 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify106 : CheckedRange 9537 9576 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify107 : CheckedRange 9576 9605 := by decide +kernel

theorem span17 : CheckedRange 9352 9605 :=
  (CheckedRange.merge (CheckedRange.merge verify102 (CheckedRange.merge verify103 verify104)) (CheckedRange.merge verify105 (CheckedRange.merge verify106 verify107)))
end TapeRigidity.JD04.Scan
end
