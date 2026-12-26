import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify252 : CheckedRange 19643 19746 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify253 : CheckedRange 19746 19825 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify254 : CheckedRange 19825 19901 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify255 : CheckedRange 19901 19959 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify256 : CheckedRange 19959 20064 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify257 : CheckedRange 20064 20165 := by decide +kernel

theorem span42 : CheckedRange 19643 20165 :=
  (CheckedRange.merge (CheckedRange.merge verify252 (CheckedRange.merge verify253 verify254)) (CheckedRange.merge verify255 (CheckedRange.merge verify256 verify257)))
end TapeRigidity.JD04.Scan
end
