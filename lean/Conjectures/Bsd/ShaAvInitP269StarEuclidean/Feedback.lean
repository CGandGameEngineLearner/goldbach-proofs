import Mathlib
import Conjectures.Bsd.ShaAvInitP269StarEuclidean.Geometry
import Conjectures.Bsd.ShaAvInitP269StarEuclidean.Cycles
import Conjectures.Bsd.ShaAvInitP269StarEuclidean.Finale
import Conjectures.Bsd.ShaAvInitP269StarEuclidean.Encoding

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
HeckeWeil/Flats/Press/Result. The hypotheses are supplied at the call site. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 2048 in
theorem feedbackBuilder : PressFeedbackProp := by
  intro laws mesh stamps deploy
  letI : Technique := Geo.technique laws mesh
  have build : LayerRule := by
    intro c f t cfg s n room
    exact t.layer cfg s n room
  constructor
  intro k _ fail
  have a := Tune.compressed build k fail
  exact Scale.Large.mono (Scale.Large.and a (deploy.large k))
    (fun _ _ h => feedback h.1 h.2)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end

section
namespace Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.UpperFlatsV1

theorem from_components
    (laws : TensorPriceLawsProp) (mesh : EucMeshAPIProp) (frame : EucFrameAPIProp)
    (obstruction : NoTripOfEucFlatOAIProp) (pair : Speed.PairAPI)
    (stamp : StampAPIProp) (deploy : DeployAPIProp)
    (boxes : SpeedBoxProp) (fromBox : Speed.BoxAPI → SpeedAPI)
    (diag : DiagonalAPIProp) (press : PressFeedbackProp) :
    ∀ k : ℕ, 2 ≤ k → EucFlatOAI k → EucFlatOAI (k+1) := by
  have stamps := stamp laws
  have speed := fromBox (boxes pair stamps (frame laws))
  have feedback := press laws (mesh laws) stamps deploy
  exact Scale.inductiveClosure obstruction feedback speed diag

end Conjectures.Bsd.ShaFlatsIndstepV1
end
