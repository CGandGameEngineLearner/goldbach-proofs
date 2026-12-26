import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Ranges

noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open Wide

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify264 : CheckedRange 20759 20883 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify265 : CheckedRange 20883 20932 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify266 : CheckedRange 20932 20986 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify267 : CheckedRange 20986 21016 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify268 : CheckedRange 21016 21067 := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 700000000 in
theorem verify269 : CheckedRange 21067 21134 := by decide +kernel

theorem span44 : CheckedRange 20759 21134 :=
  (CheckedRange.merge (CheckedRange.merge verify264 (CheckedRange.merge verify265 verify266)) (CheckedRange.merge verify267 (CheckedRange.merge verify268 verify269)))
end TapeRigidity.JD04.Scan
end
