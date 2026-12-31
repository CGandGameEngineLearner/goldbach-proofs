import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part015
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part087
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part091
-- SPDX-License-Identifier: Apache-2.0

-- Assembly
section
open scoped OAI.NumberTheory.RFS.BsdFiniteBc
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.
Modifications for the finite number-field reduction and verified scalar theory.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
open Conjectures.Bsd.ShaAvCoarseV1.SAV (ParamV)
open Conjectures.Bsd.ShaAvArenaV2 (GridV Xtor gridV mem_gridV ArenaV)
open Conjectures.Bsd.ShaAvArenaV2 (SwitchV)
open OAI.NumberTheory.RankCircuits.NSA.Pin21

namespace OAI.NumberTheory.RFS

set_option maxRecDepth 26000 in
set_option maxHeartbeats 4200000 in
theorem arenaTheoryBc : ArenaTheoryBc :=
  have _ := cabinetPortalTheory
  have _ := zor
  Assembly.impossibleVBc inferInstance zaX edgeCollisionVBc inferInstance

end OAI.NumberTheory.RFS
end
