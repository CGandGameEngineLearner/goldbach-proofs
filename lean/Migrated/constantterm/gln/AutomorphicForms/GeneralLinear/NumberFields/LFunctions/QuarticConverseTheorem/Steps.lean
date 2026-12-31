-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SliceStatements
import GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.Main
import GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.ShiftsDetermineCharacter
import GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension

noncomputable section
namespace GeneralLinearForms.Converse
def Kills {Z : Type} [Group Z] (f : Z → ℂ) (H : Subgroup Z) : Prop := ∀ x ∈ H, f x = f 1
end GeneralLinearForms.Converse
