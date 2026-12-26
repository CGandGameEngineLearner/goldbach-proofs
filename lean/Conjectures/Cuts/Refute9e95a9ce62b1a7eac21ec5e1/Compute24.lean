import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify144 : CheckedRange 12179 12258 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify145 : CheckedRange 12258 12314 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify146 : CheckedRange 12314 12344 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify147 : CheckedRange 12344 12381 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify148 : CheckedRange 12381 12441 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify149 : CheckedRange 12441 12493 := by decide +kernel

theorem span24 : CheckedRange 12179 12493 :=
  (CheckedRange.merge (CheckedRange.merge verify144 (CheckedRange.merge verify145 verify146)) (CheckedRange.merge verify147 (CheckedRange.merge verify148 verify149)))
end TapeRigidity.JD04.Scan
end
