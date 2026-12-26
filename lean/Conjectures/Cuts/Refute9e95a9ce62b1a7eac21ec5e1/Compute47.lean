import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify282 : CheckedRange 22020 22082 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify283 : CheckedRange 22082 22156 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify284 : CheckedRange 22156 22232 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify285 : CheckedRange 22232 22314 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify286 : CheckedRange 22314 22396 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify287 : CheckedRange 22396 22484 := by decide +kernel

theorem span47 : CheckedRange 22020 22484 :=
  (CheckedRange.merge (CheckedRange.merge verify282 (CheckedRange.merge verify283 verify284)) (CheckedRange.merge verify285 (CheckedRange.merge verify286 verify287)))
end TapeRigidity.JD04.Scan
end
