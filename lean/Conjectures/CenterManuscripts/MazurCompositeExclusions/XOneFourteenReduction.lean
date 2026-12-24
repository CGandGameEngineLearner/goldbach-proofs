import Conjectures.CenterManuscripts.MazurCompositeExclusions.IntegralReduction
import Conjectures.CenterManuscripts.MazurCompositeExclusions.XOneFourteenDescent

open WeierstrassCurve

namespace MazurTorsion.XOneFourteen

open WeierstrassCurve.Affine

private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

instance : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [curve, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private def curveModThree : WeierstrassCurve (ZMod 3) :=
  ⟨0, ((-11 : ℤ) : ZMod 3), 0, ((32 : ℤ) : ZMod 3), 0⟩

private instance : curveModThree.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  decide

private lemma card_curveModThree :
    Fintype.card curveModThree.toAffine.Point = 6 := by
  decide

theorem point_card_le_six :
    Nat.card curve.toAffine.Point ≤ 6 := by
  have heq :
      (⟨0, ((-11 : ℤ) : ℚ), 0, ((32 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ) = curve := by
    ext <;> norm_num [curve]
  have hEll :
      (⟨0, ((-11 : ℤ) : ℚ), 0, ((32 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
    rw [heq]
    infer_instance
  have hFin :
      Finite (⟨0, ((-11 : ℤ) : ℚ), 0, ((32 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point := by
    rw [heq]
    exact point_finite
  have hle :
      Nat.card (⟨0, ((-11 : ℤ) : ℚ), 0, ((32 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point ≤
        Fintype.card curveModThree.toAffine.Point :=
    @Conjectures.CenterManuscripts.MazurCompositeExclusions.card_le_of_good_reduction
      (-11) 32 3 _ (by decide) hEll (inferInstance : curveModThree.IsElliptic) hFin
  rw [card_curveModThree, heq] at hle
  exact hle

theorem sixVisiblePoints_bijective :
    Function.Bijective sixVisiblePoints := by
  letI : Finite curve.toAffine.Point := point_finite
  exact
    sixVisiblePoints_injective.bijective_of_nat_card_le
      (by simpa using point_card_le_six)

theorem point_abscissa_eq_zero_four_or_eight
    {U V : ℚ}
    (hP : curve.toAffine.Nonsingular U V) :
    U = 0 ∨ U = 4 ∨ U = 8 := by
  let P : curve.toAffine.Point := .some U V hP
  obtain ⟨i, hi⟩ :=
    sixVisiblePoints_bijective.2 P
  fin_cases i
  · have hzero : P ≠ 0 :=
      WeierstrassCurve.Affine.Point.some_ne_zero hP
    exact (hzero (by simpa only [sixVisiblePoints] using hi.symm)).elim
  · left
    have hcoords : (0 : ℚ) = U ∧ (0 : ℚ) = V := by
      simpa only [sixVisiblePoints, T, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact hcoords.1.symm
  · right; right
    have hcoords : (8 : ℚ) = U ∧ (8 : ℚ) = V := by
      simpa only [sixVisiblePoints, G, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact hcoords.1.symm
  · right; right
    have hcoords : (8 : ℚ) = U ∧ (-8 : ℚ) = V := by
      simpa only [sixVisiblePoints, Gneg, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact hcoords.1.symm
  · right; left
    have hcoords : (4 : ℚ) = U ∧ (4 : ℚ) = V := by
      simpa only [sixVisiblePoints, H, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact hcoords.1.symm
  · right; left
    have hcoords : (4 : ℚ) = U ∧ (-4 : ℚ) = V := by
      simpa only [sixVisiblePoints, Hneg, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact hcoords.1.symm

end MazurTorsion.XOneFourteen
