import Conjectures.CenterManuscripts.MazurCompositeExclusions.IntegralReduction
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalCubicDescent

open WeierstrassCurve

namespace MazurTorsion.ExceptionalCubic

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private def curveModFive : WeierstrassCurve (ZMod 5) :=
  ⟨0, ((2 : ℤ) : ZMod 5), 0, ((-3 : ℤ) : ZMod 5), 0⟩

private instance : curveModFive.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  decide

private lemma card_curveModFive :
    Fintype.card curveModFive.toAffine.Point = 8 := by
  decide

theorem point_card_le_eight :
    Nat.card curve.toAffine.Point ≤ 8 := by
  have heq :
      (⟨0, ((2 : ℤ) : ℚ), 0, ((-3 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ) = curve := by
    ext <;> norm_num [curve]
  have hEll :
      (⟨0, ((2 : ℤ) : ℚ), 0, ((-3 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
    rw [heq]
    infer_instance
  have hFin :
      Finite (⟨0, ((2 : ℤ) : ℚ), 0, ((-3 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point := by
    rw [heq]
    exact point_finite
  have hle :
      Nat.card (⟨0, ((2 : ℤ) : ℚ), 0, ((-3 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point ≤
        Fintype.card curveModFive.toAffine.Point :=
    @Conjectures.CenterManuscripts.MazurCompositeExclusions.card_le_of_good_reduction
      2 (-3) 5 _ (by decide) hEll (inferInstance : curveModFive.IsElliptic) hFin
  rw [card_curveModFive, heq] at hle
  exact hle

theorem exceptionalCubicIsTrivial :
    MazurTorsion.ExceptionalCubicIsTrivial := by
  have : Finite curve.toAffine.Point := point_finite
  exact exceptionalCubicIsTrivial_of_point_card_le_eight point_card_le_eight

end MazurTorsion.ExceptionalCubic
