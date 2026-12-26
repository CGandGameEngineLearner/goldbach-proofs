import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify198 : CheckedRange 15604 15689 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify199 : CheckedRange 15689 15787 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify200 : CheckedRange 15787 15868 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify201 : CheckedRange 15868 15955 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify202 : CheckedRange 15955 16040 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify203 : CheckedRange 16040 16086 := by decide +kernel

theorem span33 : CheckedRange 15604 16086 :=
  (CheckedRange.merge (CheckedRange.merge verify198 (CheckedRange.merge verify199 verify200)) (CheckedRange.merge verify201 (CheckedRange.merge verify202 verify203)))
end TapeRigidity.JD04.Scan
end
