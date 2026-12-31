-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Assembly.RiemannHypothesis
import GaussianModel.Foundations.CodesAndCurves.CodesAnyClasses
import GaussianModel.Foundations.Hecke.Main
import GaussianModel.Foundations.Assembly.CriticalLine
import GaussianModel.Foundations.Assembly.GatesAndCharges
import GaussianModel.Foundations.Categories.LimitCategory.Main
import GaussianModel.Foundations.Categories.FirstLimit.Main
import GaussianModel.Foundations.Categories.RescaledCodes.Main
import GaussianModel.Foundations.Categories.Completion.Main
import GaussianModel.Foundations.Categories.Frames.Existence
import GaussianModel.Foundations.Categories.Frames.Kernels
import GaussianModel.Foundations.Categories.StrictConstants.Main

namespace GaussianFoundations.Main

theorem riemann : _root_.RiemannHypothesis := (Join.weilBound ℚ).zeta

theorem hecke : Statement.RiemannHypothesis := WeilBound.riemannHypothesis Join.weilBound

theorem limits : HasLimits := inferInstance

end GaussianFoundations.Main
