import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify120 : CheckedRange 10411 10487 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify121 : CheckedRange 10487 10563 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify122 : CheckedRange 10563 10634 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify123 : CheckedRange 10634 10723 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify124 : CheckedRange 10723 10810 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify125 : CheckedRange 10810 10862 := by decide +kernel

theorem span20 : CheckedRange 10411 10862 :=
  (CheckedRange.merge (CheckedRange.merge verify120 (CheckedRange.merge verify121 verify122)) (CheckedRange.merge verify123 (CheckedRange.merge verify124 verify125)))
end TapeRigidity.JD04.Scan
end
