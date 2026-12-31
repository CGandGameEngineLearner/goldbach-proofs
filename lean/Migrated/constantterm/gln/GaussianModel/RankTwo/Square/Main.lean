-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Square.Kernels.Main
import GaussianModel.RankTwo.Square.Kernels.Existence
import GaussianModel.RankTwo.Square.Crossings.Orbit
import GaussianModel.RankTwo.Square.Division.Main
import GaussianModel.RankTwo.Square.Margins.Main
import GaussianModel.RankTwo.Square.FunctionField.Basic
import GaussianModel.RankTwo.Square.Kernels.Energy
import GaussianModel.MaassForms.RichFields.AmbientField
import GaussianModel.RankTwo.Square.FunctionField.Field
import GaussianModel.RankTwo.Square.FarImages.Main
import GaussianModel.RankTwo.Square.Interpolation.Main
import GaussianModel.RankTwo.Square.Reciprocity.Main
import GaussianModel.RankTwo.Square.FixedPointFunctions.Main
import GaussianModel.RankTwo.Square.ModerateSize.Main

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers

variable {L : Lin} [World L] [HasCopies L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ)

theorem rules : Q.Kernels ∧ Q.OneOrbit ∧ Q.Division ∧ Q.Margins ∧ Q.Functions ∧ Q.Interpolation ∧ Q.FarImages ∧ Q.Taylor ∧ Q.Reciprocity ∧
    Q.Moderate ∧ Q.Rationals ∧ Q.Smoothing := by
  and_intros <;> infer_instance

end RankTwoForms.Square
