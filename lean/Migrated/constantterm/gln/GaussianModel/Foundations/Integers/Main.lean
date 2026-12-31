-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Integers.Theorems
import GaussianModel.Foundations.Integers.ThetaCodeExistence
import GaussianModel.Foundations.Integers.AbsoluteGalois.Main
import GaussianModel.Foundations.Integers.FaithfulCodes
import GaussianModel.Foundations.CodesAndCurves.Symmetry.Group
import GaussianModel.Foundations.Integers.BoxFunction.Main
import GaussianModel.Foundations.Integers.FinitenessCriterion.Main
import GaussianModel.Foundations.Integers.Interpolation.Curves
import GaussianModel.Foundations.Integers.Minimality.Main
import GaussianModel.Foundations.Integers.Rigidity.Main
import GaussianModel.Foundations.Integers.GaloisExtensions.Main
import GaussianModel.Foundations.Integers.GaloisExtensions.ExactCovers
import GaussianModel.Foundations.Integers.ConstantCocycles
import GaussianModel.Foundations.LargeExtensions.Roots.Main
import GaussianModel.Foundations.Galois.Main
import GaussianModel.Foundations.MovingDivisors.Main
import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Main
import GaussianModel.Foundations.Fibres.Main
import GaussianModel.Foundations.Graphs.Main
import GaussianModel.Foundations.Graphs.Boxes.Main
import GaussianModel.Foundations.Graphs.Heights.Main
import GaussianModel.Foundations.CurveSquare.Main
import GaussianModel.Foundations.CodesAndCurves.Symmetry.Main
import GaussianModel.Foundations.CodesAndCurves.Rigidity.Main
import GaussianModel.Foundations.CodesAndCurves.CurveInExtension
import GaussianModel.Foundations.Assembly.RiemannHypothesis
import GaussianModel.Foundations.Zeros.Main

namespace GaussianFoundations.Integers

instance : CurveDivisors := ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩⟩

instance : CurveTheory :=
  ⟨fun c => ⟨inferInstance, inferInstance, inferInstance, inferInstance, c.hasZeros (Join.weilBound ℚ).zeta, inferInstance, inferInstance⟩⟩

theorem largeExtensions : Statement.LargeExtensions where
  exists_large _ _ _ _ π s := let ⟨L', _, φ, k, h⟩ := GaussianFoundations.Large.exists_large π s; ⟨L', _, φ, k.slopes, h⟩
  solves L _ _ := (Galois.isClosure_self (rich le_rfl)).1 (isClosure_constants L)
  closed L _ _ := isClosure_constants L

theorem fieldOfIntegers : Statement.FieldOfIntegers :=
  let ⟨L, _, h, Θ, _⟩ := exists_level one_ne_zero
  ⟨⟨L, _, inferInstance, inferInstance, h, ⟨Θ⟩⟩, fun _ _ _ _ _ Θ => ⟨theorem2 Θ, theorem3 Θ, theorem4 Θ, theorem6 Θ⟩⟩

end GaussianFoundations.Integers
