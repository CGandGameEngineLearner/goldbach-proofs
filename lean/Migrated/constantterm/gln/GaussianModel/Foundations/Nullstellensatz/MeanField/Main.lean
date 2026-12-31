-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Nullstellensatz.MeanField.Equations
import GaussianModel.Foundations.Nullstellensatz.MeanField.ClosedSystems
import GaussianModel.Foundations.Nullstellensatz.MeanField.FlatSpecialisation
import GaussianModel.Foundations.Nullstellensatz.DeFinetti.Main
import GaussianModel.Foundations.Nullstellensatz.Flat.Main

namespace GaussianFoundations.Nullstellensatz

theorem theorem62 : FlatVariationalPrinciple := theorem62_of theorem61

theorem theorem63 : ExistsFlatSpecialisation := theorem63_of theorem61

theorem theoremA : MaximalRankOfSolutions := theoremA_of theorem62 theorem63

end GaussianFoundations.Nullstellensatz
