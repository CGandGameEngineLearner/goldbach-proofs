import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify216 : CheckedRange 16809 16892 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify217 : CheckedRange 16892 16969 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify218 : CheckedRange 16969 17046 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify219 : CheckedRange 17046 17126 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify220 : CheckedRange 17126 17237 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify221 : CheckedRange 17237 17327 := by decide +kernel

theorem span36 : CheckedRange 16809 17327 :=
  (CheckedRange.merge (CheckedRange.merge verify216 (CheckedRange.merge verify217 verify218)) (CheckedRange.merge verify219 (CheckedRange.merge verify220 verify221)))
end TapeRigidity.JD04.Scan
end
