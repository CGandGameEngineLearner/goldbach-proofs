import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify288 : CheckedRange 22484 22562 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify289 : CheckedRange 22562 22592 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify290 : CheckedRange 22592 22652 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify291 : CheckedRange 22652 22694 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify292 : CheckedRange 22694 22724 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify293 : CheckedRange 22724 22822 := by decide +kernel

theorem span48 : CheckedRange 22484 22822 :=
  (CheckedRange.merge (CheckedRange.merge verify288 (CheckedRange.merge verify289 verify290)) (CheckedRange.merge verify291 (CheckedRange.merge verify292 verify293)))
end TapeRigidity.JD04.Scan
end
