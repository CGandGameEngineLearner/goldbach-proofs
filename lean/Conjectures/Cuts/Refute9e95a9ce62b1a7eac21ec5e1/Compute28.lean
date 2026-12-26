import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify168 : CheckedRange 13728 13790 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify169 : CheckedRange 13790 13848 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify170 : CheckedRange 13848 13929 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify171 : CheckedRange 13929 14034 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify172 : CheckedRange 14034 14083 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify173 : CheckedRange 14083 14115 := by decide +kernel

theorem span28 : CheckedRange 13728 14115 :=
  (CheckedRange.merge (CheckedRange.merge verify168 (CheckedRange.merge verify169 verify170)) (CheckedRange.merge verify171 (CheckedRange.merge verify172 verify173)))
end TapeRigidity.JD04.Scan
end
