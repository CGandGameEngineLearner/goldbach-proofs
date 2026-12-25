import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux
import Conjectures.Bsd.ShaAvCoarseApproximation.M01BgBridge

theorem Conjectures.Bsd.ShaAvCoarseApproximation :
    (Conjectures.Bsd.ShaAvCoarseV1.Block5Approximation) :=
  Conjectures.Bsd.ShaAvCoarseApproximation.BgBridge.coarseApproximation_of_s4
    Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux
