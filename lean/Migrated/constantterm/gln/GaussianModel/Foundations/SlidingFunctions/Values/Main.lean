-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.SlidingFunctions.Values.Models.Norm
import GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.Main
import GaussianModel.Foundations.SlidingFunctions.Values.Crossing.Main
import GaussianModel.Foundations.SlidingFunctions.Values.ReducedFlags.Main
import GaussianModel.Foundations.SlidingFunctions.Values.Invariance.Main

namespace GaussianFoundations.SlidingFunctions.Cells
variable {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) [HasCurves T]

instance hasValues : Values T where
  norm := norm_eq T
  limit := norm_limit T
  responses := Alike.responses T
  crossing := Crossing.crossing T
  thin := Crossing.thin T
  pairing := Alike.pairing T
  midpoint := Alike.midpoint T

instance hasThick : Thick T := ⟨Crossing.thin_steady T, Value.thick T⟩

end GaussianFoundations.SlidingFunctions.Cells
