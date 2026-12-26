import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify060 : CheckedRange 6781 6825 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify061 : CheckedRange 6825 6877 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify062 : CheckedRange 6877 6971 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify063 : CheckedRange 6971 7032 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify064 : CheckedRange 7032 7093 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify065 : CheckedRange 7093 7160 := by decide +kernel

theorem span10 : CheckedRange 6781 7160 :=
  (CheckedRange.merge (CheckedRange.merge verify060 (CheckedRange.merge verify061 verify062)) (CheckedRange.merge verify063 (CheckedRange.merge verify064 verify065)))
end TapeRigidity.JD04.Scan
end
