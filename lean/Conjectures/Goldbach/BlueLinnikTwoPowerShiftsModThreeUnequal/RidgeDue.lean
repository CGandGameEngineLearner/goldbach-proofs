import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.RidgeFine
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger072
-- SPDX-License-Identifier: Apache-2.0

namespace Linnik2.Finch.Melia.Pyrus.BirchTurn
noncomputable section
open Finset
open Linnik2.Finch.Ore
open Linnik2.Finch.Azalea.Daphne

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem dueVerified :
(((dueAt entry 10000000000000000 4000000000000000 .f fBins 0 = 16702599868875249) ∧
(dueAt entry 10000000000000000 4000000000000000 .f fBins 1 = 85564594794)) ∧
((dueAt entry 10000000000000000 4000000000000000 .f fBins 2 = 23988735752) ∧
(dueLast entry 10000000000000000 4000000000000000 .f fBins = 62349856374))) :=
⟨⟨(by decide +kernel),
(by decide +kernel)⟩,
⟨(by decide +kernel),
(by decide +kernel)⟩⟩

theorem f0 : dueAt entry 10000000000000000 4000000000000000 .f fBins 0 = 16702599868875249 := dueVerified.1.1
theorem f1 : dueAt entry 10000000000000000 4000000000000000 .f fBins 1 = 85564594794 := dueVerified.1.2
theorem f2 : dueAt entry 10000000000000000 4000000000000000 .f fBins 2 = 23988735752 := dueVerified.2.1
theorem f3 : dueLast entry 10000000000000000 4000000000000000 .f fBins = 62349856374 := dueVerified.2.2

end
end Linnik2.Finch.Melia.Pyrus.BirchTurn
