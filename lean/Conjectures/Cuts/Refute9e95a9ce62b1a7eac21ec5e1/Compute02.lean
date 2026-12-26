import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify012 : CheckedRange 4063 4110 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify013 : CheckedRange 4110 4159 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify014 : CheckedRange 4159 4200 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify015 : CheckedRange 4200 4245 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify016 : CheckedRange 4245 4288 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify017 : CheckedRange 4288 4330 := by decide +kernel

theorem span02 : CheckedRange 4063 4330 :=
  (CheckedRange.merge (CheckedRange.merge verify012 (CheckedRange.merge verify013 verify014)) (CheckedRange.merge verify015 (CheckedRange.merge verify016 verify017)))
end TapeRigidity.JD04.Scan
end
