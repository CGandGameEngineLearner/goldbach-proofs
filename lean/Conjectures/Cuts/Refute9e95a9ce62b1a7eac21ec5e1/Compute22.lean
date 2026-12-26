import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify132 : CheckedRange 11192 11266 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify133 : CheckedRange 11266 11328 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify134 : CheckedRange 11328 11402 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify135 : CheckedRange 11402 11481 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify136 : CheckedRange 11481 11579 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify137 : CheckedRange 11579 11660 := by decide +kernel

theorem span22 : CheckedRange 11192 11660 :=
  (CheckedRange.merge (CheckedRange.merge verify132 (CheckedRange.merge verify133 verify134)) (CheckedRange.merge verify135 (CheckedRange.merge verify136 verify137)))
end TapeRigidity.JD04.Scan
end
