import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part003
import Conjectures.Bsd.PatchShaAvAfterBaseChange.Part004
import Conjectures.Bsd.ClosurePatchShaFaithful
import Conjectures.Bsd.ClosureShaAvProjectivizeV1
import Conjectures.Bsd.ShaAvCoarsePoincareReduction
import Conjectures.Bsd.ShaAvCoarseReembedKit
import Conjectures.Bsd.ShaAvCoarsePoincareDescent
-- SPDX-License-Identifier: Apache-2.0

-- Reduction
section
/- SPDX-License-Identifier: Apache-2.0
Modified for the faithful base-change Sha statement.
Based on openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
and CGandGameEngineLearner/goldbach-proofs (Apache 2.0).
See https://www.apache.org/licenses/LICENSE-2.0
-/

/- Adapted from bsd-sha-transport, FiniteViaArena and ViaArenaAll.
   The input is the impossibility theorem with finite interpolation data. -/
namespace Conjectures.Bsd.ViaFiniteArenaBc

theorem simple (arena : ShaAvArenaV2.FiniteArenaBc) : ShaAvCoarseV1.SAV.NoSimpleBad :=
  @ShaAvBridgeV1.Bridge.bridge_no_simple_bad_finiteBc
    ShaAvCoarseShiftLaw.MetricBuild.metricKit_uncond
    ShaAvTorusV1.torusKit_uncond
    ShaAvTorusV1.archTorusKit_uncond
    ShaAvCoarseApproximation
    (@finiteDrawBc ShaAvTorusV1.archTorusKit_uncond)
    arena

theorem general (arena : ShaAvArenaV2.FiniteArenaBc) : ShaAvCoarseV1.SAV.NoBad :=
  @ShaAvCoarsePoincareReduction
    ShaAvTorusV1.torusKit_uncond ShaAvCoarseReembedKit (simple arena)

theorem abelian (arena : ShaAvArenaV2.FiniteArenaBc) : PatchShaFaithful.SAV.ShaFinite :=
  @ShaAvCoarsePoincareDescent
    ShaAvProjectivizeV1.hasProjectiveModel (general arena)
    ShaAvTorusV1.torusKit_uncond ShaAvCoarseShiftLaw.MetricBuild.metricKit_uncond
    ShaAvCoarseReembedKit

end Conjectures.Bsd.ViaFiniteArenaBc
end
