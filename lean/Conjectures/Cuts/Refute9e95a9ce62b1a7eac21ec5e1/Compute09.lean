import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify054 : CheckedRange 6415 6483 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify055 : CheckedRange 6483 6533 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify056 : CheckedRange 6533 6595 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify057 : CheckedRange 6595 6673 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify058 : CheckedRange 6673 6727 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify059 : CheckedRange 6727 6781 := by decide +kernel

theorem span09 : CheckedRange 6415 6781 :=
  (CheckedRange.merge (CheckedRange.merge verify054 (CheckedRange.merge verify055 verify056)) (CheckedRange.merge verify057 (CheckedRange.merge verify058 verify059)))
end TapeRigidity.JD04.Scan
end
