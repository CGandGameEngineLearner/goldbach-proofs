import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.SkyCounterexample
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectTiltCompat

open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.SkyCounterexample
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectFree
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.VectTiltCompat

theorem Conjectures.Cuts.Refute641a0624e4220f5805fad4f3 :
    ¬ (Conjectures.Bsd.LowerWaveFV1.SkyLawService) :=
  not_skyLawService_of_coh vectCoh
