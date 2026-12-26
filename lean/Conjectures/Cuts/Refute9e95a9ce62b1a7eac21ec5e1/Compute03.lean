import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify018 : CheckedRange 4330 4374 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify019 : CheckedRange 4374 4413 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify020 : CheckedRange 4413 4440 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify021 : CheckedRange 4440 4490 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify022 : CheckedRange 4490 4544 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify023 : CheckedRange 4544 4593 := by decide +kernel

theorem span03 : CheckedRange 4330 4593 :=
  (CheckedRange.merge (CheckedRange.merge verify018 (CheckedRange.merge verify019 verify020)) (CheckedRange.merge verify021 (CheckedRange.merge verify022 verify023)))
end TapeRigidity.JD04.Scan
end
