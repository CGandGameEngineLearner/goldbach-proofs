import GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.Main
import GaussianModel.RankTwo.Arithmetic.Stepanov.IncreasingFamilies
import GaussianModel.RankTwo.Square.Division.Main
import GaussianModel.RankTwo.Square.Interpolation.Main
import GaussianModel.RankTwo.Square.Kernels.Main
import GaussianModel.RankTwo.Square.ModerateSize.RationalFunctions

namespace RankTwoForms.Arithmetic
open GaussianFoundations

instance residues {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Taylor] :
    Legs.Residues Q := Legs.residues fun Λ _ => Stepanov.exists_stacks Q Λ

end RankTwoForms.Arithmetic
