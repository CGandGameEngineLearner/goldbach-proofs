import Mathlib
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ClTop
import Conjectures.Bsd.ShaStarGrowStepV1.ScTop
import Conjectures.Bsd.ShaStarGrowStepV1.P01c4CrossingAssembly
import Conjectures.Bsd.ShaStarGrowStepV1.P04GrowthRigid
import Conjectures.Bsd.ShaStarGrowStepV1.P06GrowStepStitch

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

End-to-end proof of `L-bsd-sha-star-grow-step-v1`
(`Conjectures.Bsd.ShaStarEuclidGoalV1.StarGrowStepProp`), stitching:
- Pillar #1: `PriceGeoAssembly.prove_sgPriceGeometry` (`SgPriceGeometryProp`)
- Pillar #3: `Conjectures.Bsd.SgCapacityScreenV1` (`SgCapacityScreenProp`)
- Pillar #4: `GrowthRigid.prove_sgGrowthRigid` (`SgGrowthRigidProp`)
- Pillar #5: `Conjectures.Bsd.SgCloneCompactV1` (`SgCloneCompactProp`)
- Pillar #6: `GrowStepStitch.prove_sgGrowStepStitch` (`SgGrowStepStitchProp`)

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

theorem Conjectures.Bsd.ShaStarGrowStepV1 :
    Conjectures.Bsd.ShaStarEuclidGoalV1.StarGrowStepProp :=
  Conjectures.Bsd.ShaStarGrowStepV1.GrowStepStitch.prove_sgGrowStepStitch
    Conjectures.Bsd.ShaStarGrowStepV1.PriceGeoAssembly.prove_sgPriceGeometry
    Conjectures.Bsd.SgCapacityScreenV1
    Conjectures.Bsd.ShaStarGrowStepV1.GrowthRigid.prove_sgGrowthRigid
    Conjectures.Bsd.SgCloneCompactV1
