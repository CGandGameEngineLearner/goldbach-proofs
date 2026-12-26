import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify210 : CheckedRange 16385 16447 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify211 : CheckedRange 16447 16535 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify212 : CheckedRange 16535 16601 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify213 : CheckedRange 16601 16648 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify214 : CheckedRange 16648 16741 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify215 : CheckedRange 16741 16809 := by decide +kernel

theorem span35 : CheckedRange 16385 16809 :=
  (CheckedRange.merge (CheckedRange.merge verify210 (CheckedRange.merge verify211 verify212)) (CheckedRange.merge verify213 (CheckedRange.merge verify214 verify215)))
end TapeRigidity.JD04.Scan
end
