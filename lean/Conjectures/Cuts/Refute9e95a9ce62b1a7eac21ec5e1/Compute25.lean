import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify150 : CheckedRange 12493 12530 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify151 : CheckedRange 12530 12578 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify152 : CheckedRange 12578 12654 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify153 : CheckedRange 12654 12695 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify154 : CheckedRange 12695 12760 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify155 : CheckedRange 12760 12822 := by decide +kernel

theorem span25 : CheckedRange 12493 12822 :=
  (CheckedRange.merge (CheckedRange.merge verify150 (CheckedRange.merge verify151 verify152)) (CheckedRange.merge verify153 (CheckedRange.merge verify154 verify155)))
end TapeRigidity.JD04.Scan
end
