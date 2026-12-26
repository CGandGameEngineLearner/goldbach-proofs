import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify246 : CheckedRange 19113 19206 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify247 : CheckedRange 19206 19295 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify248 : CheckedRange 19295 19382 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify249 : CheckedRange 19382 19465 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify250 : CheckedRange 19465 19556 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify251 : CheckedRange 19556 19643 := by decide +kernel

theorem span41 : CheckedRange 19113 19643 :=
  (CheckedRange.merge (CheckedRange.merge verify246 (CheckedRange.merge verify247 verify248)) (CheckedRange.merge verify249 (CheckedRange.merge verify250 verify251)))
end TapeRigidity.JD04.Scan
end
