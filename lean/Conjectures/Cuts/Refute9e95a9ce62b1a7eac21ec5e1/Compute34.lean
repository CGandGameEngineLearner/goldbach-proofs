import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify204 : CheckedRange 16086 16129 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify205 : CheckedRange 16129 16165 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify206 : CheckedRange 16165 16218 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify207 : CheckedRange 16218 16269 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify208 : CheckedRange 16269 16319 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify209 : CheckedRange 16319 16385 := by decide +kernel

theorem span34 : CheckedRange 16086 16385 :=
  (CheckedRange.merge (CheckedRange.merge verify204 (CheckedRange.merge verify205 verify206)) (CheckedRange.merge verify207 (CheckedRange.merge verify208 verify209)))
end TapeRigidity.JD04.Scan
end
