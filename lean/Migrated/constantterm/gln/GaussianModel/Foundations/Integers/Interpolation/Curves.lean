import GaussianModel.Foundations.Integers.Interpolation.Main
import GaussianModel.Foundations.MovingDivisors.Main
import GaussianModel.Foundations.Fibres.Main
import GaussianModel.Foundations.Graphs.Main
import GaussianModel.Foundations.CurveSquare.Main

namespace GaussianFoundations.Integers

instance curveGraphs : CurveGraphs := ⟨fun c => ⟨c.reg_le_alg, inferInstance, inferInstance, inferInstance⟩⟩

end GaussianFoundations.Integers
