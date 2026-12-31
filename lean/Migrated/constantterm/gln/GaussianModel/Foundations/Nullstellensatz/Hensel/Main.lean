-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Nullstellensatz.Hensel.Newton
import GaussianModel.Foundations.Nullstellensatz.Hensel.GaloisGroupOfLimit
import GaussianModel.Foundations.Nullstellensatz.RoughLabels.Cocycle
import GaussianModel.Foundations.Nullstellensatz.Symmetry.CompactLieGroups
import GaussianModel.Foundations.Galois.CompactGaloisGroups.Main
import GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Main

namespace GaussianFoundations.Nullstellensatz

theorem theoremB : TheoremB := Hensel.theoremB_of prop86

theorem theorem89 : GaloisGroupOfUltraproduct := Hensel.theorem89_of theoremB

theorem theorem89Closed : UltraproductSeparablyClosed := Hensel.theorem89Closed_of theoremB

end GaussianFoundations.Nullstellensatz
