import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify156 : CheckedRange 12822 12889 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify157 : CheckedRange 12889 12963 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify158 : CheckedRange 12963 13037 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify159 : CheckedRange 13037 13121 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify160 : CheckedRange 13121 13202 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify161 : CheckedRange 13202 13273 := by decide +kernel

theorem span26 : CheckedRange 12822 13273 :=
  (CheckedRange.merge (CheckedRange.merge verify156 (CheckedRange.merge verify157 verify158)) (CheckedRange.merge verify159 (CheckedRange.merge verify160 verify161)))
end TapeRigidity.JD04.Scan
end
