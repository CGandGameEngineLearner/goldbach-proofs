import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1
import Conjectures.Bsd.UpperFlatsHwAssembledV1
import Conjectures.Bsd.UpperFlatsEucFrameApiV1
import Conjectures.Bsd.UpperFlatsEucMeshApiV1
import Conjectures.Bsd.UpperFlatsEucInductionV1
import Conjectures.Bsd.FlatsIndstepSpeedPairV1
import Conjectures.Bsd.FlatsIndstepDeployApiV1
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1
import Conjectures.Bsd.FlatsIndstepDiagCloseV1
import Conjectures.Bsd.ShaAvHwFlatsApiOfP443V1
import Conjectures.Bsd.ShaStarEuclideanOfFlatsV1
import Conjectures.Bsd.ShaStarFlatsInnerTripodV1
import Conjectures.Bsd.ShaStarGrowStepV1
import Conjectures.Bsd.ShaStarGoalOfRichStepV1
import Conjectures.Bsd.ShaAvInitP269StarGoal.StampResult
import Conjectures.Bsd.ShaAvInitP269StarGoal.Feedback

/-!
# ShaAv Initial Base: Star Goal (`BlockStarGoal`)

Source attribution:
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
(`OAI/NumberTheory/EllipticRank/Star/{Spec,Main}.lean`, `HeckeWeil/Flats/*`)
and verified `goldbach-proofs` modules (Apache-2.0).
-/

theorem Conjectures.Bsd.ShaAvInitP269StarGoal : (Conjectures.Bsd.ShaAvInitialBaseV1.BlockStarGoal) := by
  have hInd : Conjectures.Bsd.ShaApproxS4FlatsBridgeV1.P443FlatsIndStepProp :=
    Conjectures.Bsd.ShaFlatsIndstepV1.from_components
      Conjectures.Bsd.UpperFlatsHwAssembledV1
      Conjectures.Bsd.UpperFlatsEucMeshApiV1
      Conjectures.Bsd.UpperFlatsEucFrameApiV1
      Conjectures.Bsd.UpperFlatsBarrierOfEucV1
      Conjectures.Bsd.FlatsIndstepSpeedPairV1
      Conjectures.Bsd.ShaAvInitP269StarGoal.StampResult
      Conjectures.Bsd.FlatsIndstepDeployApiV1
      Conjectures.Bsd.FlatsIndstepSpeedBoxV1
      Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1
      Conjectures.Bsd.FlatsIndstepDiagCloseV1
      Conjectures.Bsd.ShaFlatsIndstepV1.PressStarGoal.feedbackBuilder
  have hFlats : Conjectures.Bsd.ShaAvInitialBaseV1.BlockHwFlatsApi :=
    Conjectures.Bsd.ShaAvHwFlatsApiOfP443V1
      Conjectures.Bsd.UpperFlatsHwAssembledV1
      Conjectures.Bsd.UpperFlatsEucInductionV1
      hInd
  exact Conjectures.Bsd.ShaStarGoalOfRichStepV1
    (Conjectures.Bsd.ShaStarEuclideanOfFlatsV1 hFlats)
    Conjectures.Bsd.ShaStarFlatsInnerTripodV1
    Conjectures.Bsd.ShaStarGrowStepV1
