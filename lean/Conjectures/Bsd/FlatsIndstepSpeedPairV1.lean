import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.PairCore

theorem Conjectures.Bsd.FlatsIndstepSpeedPairV1 : (Conjectures.Bsd.ShaFlatsIndstepV1.Speed.PairAPI) :=
  Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix.pairAPI_inst
