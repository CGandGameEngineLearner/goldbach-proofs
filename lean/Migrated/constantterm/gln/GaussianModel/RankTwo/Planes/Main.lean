-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Planes.Markings.Main
import GaussianModel.RankTwo.Planes.Codes.Alphabet
import GaussianModel.RankTwo.Planes.PascalLattice.Basic
import GaussianModel.RankTwo.Planes.PascalLattice.Heights
import GaussianModel.RankTwo.Planes.PascalLattice.Congruences
import GaussianModel.RankTwo.Planes.BoundedLines.Main
import GaussianModel.RankTwo.Planes.Words.Main
import GaussianModel.RankTwo.Planes.States.FaithfulCoordinate
import GaussianModel.RankTwo.Planes.Degree.Main
import GaussianModel.RankTwo.Points.Separation.RescalingStability
import GaussianModel.MaassForms.HardSubspace.Existence
import GaussianModel.MaassForms.HardSubspace.Main

namespace RankTwoForms.Planes
open GaussianFoundations GaussianFoundations.Galois Maass
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

theorem exists_coordinate [HasCopies L] (h : HasMarks L) (t : Site) : ∃ Y : Coordinate W, Y.Faithful ∧ Y.HasDegree ∧ Y.sites = {t} :=
  let ⟨Y, f, s⟩ := States.exists_faithful W h t
  ⟨Y.coordinate, f, Y.coordinate.hasDegree f.moves, s⟩

end RankTwoForms.Planes
