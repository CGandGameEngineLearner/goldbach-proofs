-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.Diffusion.SteepMarginals
import GaussianModel.FiniteCovers.InfinitePlace.Plane

namespace FiniteCoverTheory.Plane
open GaussianFoundations GaussianFoundations.Rules Diffusion MeasureTheory Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] (P : Plane L Z)

theorem explicit {S : Zeros.Spectrum Z} (g : S.Gives P.c.square.energy) : Explicit S P.c.κTotal :=
  have ⟨_, H⟩ := Crossings.Arith.solved (c := P.c)
  (steep H).explicit H.crosses g

end FiniteCoverTheory.Plane
