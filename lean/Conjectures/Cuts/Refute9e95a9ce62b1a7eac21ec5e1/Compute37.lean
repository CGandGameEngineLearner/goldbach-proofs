import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify222 : CheckedRange 17327 17411 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify223 : CheckedRange 17411 17492 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify224 : CheckedRange 17492 17569 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify225 : CheckedRange 17569 17649 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify226 : CheckedRange 17649 17726 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify227 : CheckedRange 17726 17827 := by decide +kernel

theorem span37 : CheckedRange 17327 17827 :=
  (CheckedRange.merge (CheckedRange.merge verify222 (CheckedRange.merge verify223 verify224)) (CheckedRange.merge verify225 (CheckedRange.merge verify226 verify227)))
end TapeRigidity.JD04.Scan
end
