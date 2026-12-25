import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.RidgeStripe82
-- SPDX-License-Identifier: Apache-2.0

namespace Linnik2.Finch.Melia.Pyrus.BirchTurn
noncomputable section
open Finset
open Linnik2.Finch.Ore
open Linnik2.Finch.Azalea.Daphne






set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem fineVerified :
(((dueAt entry 10000000000000000 4000000000000000 .m mBins 0 = 38562050762) ∧
((dueAt entry 10000000000000000 4000000000000000 .m mBins 1 = 41958816516) ∧
(dueAt entry 10000000000000000 4000000000000000 .m mBins 2 = 50292754518))) ∧
((dueAt entry 10000000000000000 4000000000000000 .m mBins 3 = 23554654608) ∧
((dueAt entry 10000000000000000 4000000000000000 .m mBins 4 = 26447851910) ∧
(dueLast entry 10000000000000000 4000000000000000 .m mBins = 17420611792)))) :=
⟨⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩,
⟨(by decide +kernel),
⟨(by decide +kernel),
(by decide +kernel)⟩⟩⟩

theorem m0 : dueAt entry 10000000000000000 4000000000000000 .m mBins 0 = 38562050762 := fineVerified.1.1
theorem m1 : dueAt entry 10000000000000000 4000000000000000 .m mBins 1 = 41958816516 := fineVerified.1.2.1
theorem m2 : dueAt entry 10000000000000000 4000000000000000 .m mBins 2 = 50292754518 := fineVerified.1.2.2
theorem m3 : dueAt entry 10000000000000000 4000000000000000 .m mBins 3 = 23554654608 := fineVerified.2.1
theorem m4 : dueAt entry 10000000000000000 4000000000000000 .m mBins 4 = 26447851910 := fineVerified.2.2.1
theorem m5 : dueLast entry 10000000000000000 4000000000000000 .m mBins = 17420611792 := fineVerified.2.2.2

end
end Linnik2.Finch.Melia.Pyrus.BirchTurn
