import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify186 : CheckedRange 14821 14892 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify187 : CheckedRange 14892 14961 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify188 : CheckedRange 14961 15047 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify189 : CheckedRange 15047 15119 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify190 : CheckedRange 15119 15170 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify191 : CheckedRange 15170 15209 := by decide +kernel

theorem span31 : CheckedRange 14821 15209 :=
  (CheckedRange.merge (CheckedRange.merge verify186 (CheckedRange.merge verify187 verify188)) (CheckedRange.merge verify189 (CheckedRange.merge verify190 verify191)))
end TapeRigidity.JD04.Scan
end
