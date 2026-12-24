import Conjectures.CenterManuscripts.MazurCompositeExclusions.FullFourTorsion
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ThreeTorsion
import Conjectures.CenterManuscripts.MazurCompositeExclusions.TwoTorsion
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ClassificationCardinality
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ForbiddenEmbeddings

open scoped WeierstrassCurve.Affine

namespace MazurTorsion

variable {F : Type*} [Field F]

noncomputable section

private local instance instDecidableEqMazurTorsion : DecidableEq F :=
  Classical.decEq F

theorem forbidsEmbedding_zmod_two_cube (E : WeierstrassCurve F) [NeZero (2 : F)] :
    ForbidsEmbedding (ZMod 2 × ZMod 2 × ZMod 2) (E⁄F).Point :=
  not_injective_zmod_two_cube E

end

theorem forbidsEmbedding_zmod_two_cube_rat (E : WeierstrassCurve ℚ) :
    ForbidsEmbedding (ZMod 2 × ZMod 2 × ZMod 2) (E⁄ℚ).Point :=
  not_injective_zmod_two_cube E

theorem forbidsEmbedding_zmod_three_square (E : WeierstrassCurve ℚ) :
    ForbidsEmbedding (ZMod 3 × ZMod 3) (E⁄ℚ).Point :=
  ThreeTorsion.not_injective_zmod_three_square E

theorem forbidsEmbedding_zmod_four_square (E : WeierstrassCurve ℚ) :
    ForbidsEmbedding (ZMod 4 × ZMod 4) (E⁄ℚ).Point :=
  FullFour.not_injective_zmod_four_square E

variable (E : WeierstrassCurve ℚ)

theorem rationalTorsion_forbids_zmod_two_cube :
    ForbidsEmbedding (ZMod 2 × ZMod 2 × ZMod 2) (RationalTorsion E) :=
  (forbidsEmbedding_zmod_two_cube_rat E).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

theorem rationalTorsion_forbids_zmod_three_square :
    ForbidsEmbedding (ZMod 3 × ZMod 3) (RationalTorsion E) :=
  (forbidsEmbedding_zmod_three_square E).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

theorem rationalTorsion_forbids_zmod_four_square :
    ForbidsEmbedding (ZMod 4 × ZMod 4) (RationalTorsion E) :=
  (forbidsEmbedding_zmod_four_square E).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

end MazurTorsion
