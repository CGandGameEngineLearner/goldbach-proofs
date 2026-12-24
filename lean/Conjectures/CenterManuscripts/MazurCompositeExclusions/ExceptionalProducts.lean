import Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalTwoTen
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalTwoTwelve
import Conjectures.CenterManuscripts.MazurCompositeExclusions.LowTorsionObstructions
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalCubicReduction
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalQuarticDescent

open scoped WeierstrassCurve.Affine

namespace MazurTorsion

variable (E : WeierstrassCurve ℚ)

theorem rationalTorsion_forbids_zmod_two_prod_ten_of_quartic
    [E.IsElliptic]
    (hquartic : ExceptionalTwoTen.NoExceptionalQuartic) :
    ForbidsEmbedding (ZMod 2 × ZMod 10) (RationalTorsion E) :=
  (ExceptionalTwoTen.forbidsEmbedding_zmod_two_prod_ten_of_quartic hquartic E).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

theorem forbidsEmbedding_zmod_two_prod_ten
    [E.IsElliptic] :
    ForbidsEmbedding (ZMod 2 × ZMod 10) (E⁄ℚ).Point :=
  ExceptionalTwoTen.forbidsEmbedding_zmod_two_prod_ten_of_quartic
    ExceptionalTwoTen.noExceptionalQuartic E

theorem rationalTorsion_forbids_zmod_two_prod_ten
    [E.IsElliptic] :
    ForbidsEmbedding (ZMod 2 × ZMod 10) (RationalTorsion E) :=
  (forbidsEmbedding_zmod_two_prod_ten E).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

theorem forbidsEmbedding_zmod_two_prod_twelve_of_quartic
    (hquartic : ExceptionalQuarticIsTrivial) :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (E⁄ℚ).Point :=
  fun φ => not_injective_zmod_two_twelve_of_quartic hquartic E φ

theorem rationalTorsion_forbids_zmod_two_prod_twelve_of_quartic
    (hquartic : ExceptionalQuarticIsTrivial) :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (RationalTorsion E) :=
  (forbidsEmbedding_zmod_two_prod_twelve_of_quartic E hquartic).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

theorem forbidsEmbedding_zmod_two_prod_twelve_of_cubic
    (hcubic : ExceptionalCubicIsTrivial) :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (E⁄ℚ).Point :=
  fun φ => not_injective_zmod_two_twelve_of_cubic hcubic E φ

theorem rationalTorsion_forbids_zmod_two_prod_twelve_of_cubic
    (hcubic : ExceptionalCubicIsTrivial) :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (RationalTorsion E) :=
  (forbidsEmbedding_zmod_two_prod_twelve_of_cubic E hcubic).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

theorem forbidsEmbedding_zmod_two_prod_twelve :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (E⁄ℚ).Point :=
  forbidsEmbedding_zmod_two_prod_twelve_of_cubic E
    ExceptionalCubic.exceptionalCubicIsTrivial

theorem rationalTorsion_forbids_zmod_two_prod_twelve :
    ForbidsEmbedding (ZMod 2 × ZMod 12) (RationalTorsion E) :=
  (forbidsEmbedding_zmod_two_prod_twelve E).subgroup_target
    (AddCommGroup.torsion (E⁄ℚ).Point)

end MazurTorsion
