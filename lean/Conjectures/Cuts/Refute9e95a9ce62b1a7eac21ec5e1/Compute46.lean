import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify276 : CheckedRange 21540 21624 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify277 : CheckedRange 21624 21699 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify278 : CheckedRange 21699 21793 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify279 : CheckedRange 21793 21878 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify280 : CheckedRange 21878 21953 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify281 : CheckedRange 21953 22020 := by decide +kernel

theorem span46 : CheckedRange 21540 22020 :=
  (CheckedRange.merge (CheckedRange.merge verify276 (CheckedRange.merge verify277 verify278)) (CheckedRange.merge verify279 (CheckedRange.merge verify280 verify281)))
end TapeRigidity.JD04.Scan
end
