import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd.LowerWaveBV1

theorem Conjectures.Bsd.WavebC15RestorationGlue :
    (Conjectures.Bsd.LowerWaveBV1.GlueRestorationThm) := by
  intro _
  constructor
  intro T W a _ _ gs M _ _ _ hC
  exact RestorationCore.restoration_from_core gs M hC
