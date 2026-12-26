import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify240 : CheckedRange 18654 18688 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify241 : CheckedRange 18688 18737 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify242 : CheckedRange 18737 18833 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify243 : CheckedRange 18833 18924 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify244 : CheckedRange 18924 19022 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify245 : CheckedRange 19022 19113 := by decide +kernel

theorem span40 : CheckedRange 18654 19113 :=
  (CheckedRange.merge (CheckedRange.merge verify240 (CheckedRange.merge verify241 verify242)) (CheckedRange.merge verify243 (CheckedRange.merge verify244 verify245)))
end TapeRigidity.JD04.Scan
end
