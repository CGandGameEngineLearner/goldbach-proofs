-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Moduli.Crossings.LongOrbits
import GaussianModel.Foundations.Motives.Crossings.LocalBounds
import GaussianModel.Foundations.RiemannHypothesisAndCodes

namespace GaussianFoundations.Moduli
variable [PrimePowers]

instance infinitelyMany : InfinitelyMany := ⟨fun c => Crossings.infinite c⟩

end GaussianFoundations.Moduli
