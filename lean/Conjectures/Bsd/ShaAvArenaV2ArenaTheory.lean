import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P16Conclusion
-- SPDX-License-Identifier: Apache-2.0

-- Assembly
section
open scoped OAI.NumberTheory.RFS.BsdFinite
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
theorem transferredArena : Conjectures.Bsd.ShaAvArenaV2.ArenaTheory :=
  have _ := cabinetPortalTheory
  have _ := zor
  Assembly.impossible9 inferInstance zaX edgeCollisionV

end OAI.NumberTheory.RFS
end

theorem Conjectures.Bsd.ShaAvArenaV2ArenaTheory :
    Conjectures.Bsd.ShaAvArenaV2.BlockArenaTheory :=
  OAI.NumberTheory.RFS.transferredArena
