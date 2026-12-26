import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Assembly
import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Hardware

/- The construction uses the two-stage market and circuit argument of OpenAI,
   https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/HeckeWeil/Flats/Speed/Box
   and its Box.lean assembly, Apache-2.0. We use the verified Goldbach
   interfaces and prove the numerical and circuit bounds explicitly. -/

open Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 5000000 in
theorem Conjectures.Bsd.FlatsIndstepSpeedBoxV1 : (Conjectures.Bsd.ShaFlatsIndstepV1.SpeedBoxProp) := by
  apply boxes_of_data
  intro c g
  exact boxed g (g.small) (g.gates)
