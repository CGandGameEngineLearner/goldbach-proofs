import Conjectures.CenterManuscripts.MazurCompositeExclusions.IntegralReduction
import Conjectures.CenterManuscripts.MazurCompositeExclusions.XZeroTwentyOneRankZero

open WeierstrassCurve

namespace MazurTorsion.XZeroTwentyOne

open WeierstrassCurve.Affine

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private def curveModFive : WeierstrassCurve (ZMod 5) :=
  ⟨0, ((-2 : ℤ) : ZMod 5), 0, ((-63 : ℤ) : ZMod 5), 0⟩

private instance : curveModFive.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  decide

private lemma card_curveModFive :
    Fintype.card curveModFive.toAffine.Point = 8 := by
  decide

theorem point_card_le_eight :
    Nat.card fullTwoCurve.toAffine.Point ≤ 8 := by
  have heq :
      (⟨0, ((-2 : ℤ) : ℚ), 0, ((-63 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ) = fullTwoCurve := by
    ext <;> norm_num [fullTwoCurve]
  have hEll :
      (⟨0, ((-2 : ℤ) : ℚ), 0, ((-63 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
    rw [heq]
    infer_instance
  have hFin :
      Finite (⟨0, ((-2 : ℤ) : ℚ), 0, ((-63 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point := by
    rw [heq]
    exact point_finite
  have hle :
      Nat.card (⟨0, ((-2 : ℤ) : ℚ), 0, ((-63 : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point ≤
        Fintype.card curveModFive.toAffine.Point :=
    @Conjectures.CenterManuscripts.MazurCompositeExclusions.card_le_of_good_reduction
      (-2) (-63) 5 _ (by decide) hEll (inferInstance : curveModFive.IsElliptic) hFin
  rw [card_curveModFive, heq] at hle
  exact hle

theorem eightVisiblePoints_bijective :
    Function.Bijective eightVisiblePoints := by
  letI : Finite fullTwoCurve.toAffine.Point := point_finite
  exact
    eightVisiblePoints_injective.bijective_of_nat_card_le
      (by simpa using point_card_le_eight)

theorem fullTwo_point_classification
    {U V : ℚ}
    (hP : fullTwoCurve.toAffine.Nonsingular U V) :
    (U = 0 ∧ V = 0) ∨
    (U = 9 ∧ V = 0) ∨
    (U = -7 ∧ V = 0) ∨
    (U = -3 ∧ V = 12) ∨
    (U = -3 ∧ V = -12) ∨
    (U = 21 ∧ V = 84) ∨
    (U = 21 ∧ V = -84) := by
  let P : fullTwoCurve.toAffine.Point := .some U V hP
  obtain ⟨i, hi⟩ :=
    eightVisiblePoints_bijective.2 P
  fin_cases i
  · exfalso
    have hzero : P ≠ 0 :=
      WeierstrassCurve.Affine.Point.some_ne_zero hP
    exact hzero
      (by simpa only [eightVisiblePoints] using hi.symm)
  · left
    have hcoords : (0 : ℚ) = U ∧ (0 : ℚ) = V := by
      simpa only [eightVisiblePoints, T, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact ⟨hcoords.1.symm, hcoords.2.symm⟩
  · right; left
    have hcoords : (9 : ℚ) = U ∧ (0 : ℚ) = V := by
      simpa only [eightVisiblePoints, T₉, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact ⟨hcoords.1.symm, hcoords.2.symm⟩
  · right; right; left
    have hcoords : (-7 : ℚ) = U ∧ (0 : ℚ) = V := by
      simpa only [eightVisiblePoints, T₇, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact ⟨hcoords.1.symm, hcoords.2.symm⟩
  · right; right; right; left
    have hcoords : (-3 : ℚ) = U ∧ (12 : ℚ) = V := by
      simpa only [eightVisiblePoints, P₃, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact ⟨hcoords.1.symm, hcoords.2.symm⟩
  · right; right; right; right; left
    have hcoords : (-3 : ℚ) = U ∧ (-12 : ℚ) = V := by
      simpa only [eightVisiblePoints, P₃neg, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact ⟨hcoords.1.symm, hcoords.2.symm⟩
  · right; right; right; right; right; left
    have hcoords : (21 : ℚ) = U ∧ (84 : ℚ) = V := by
      simpa only [eightVisiblePoints, P₂₁, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact ⟨hcoords.1.symm, hcoords.2.symm⟩
  · right; right; right; right; right; right
    have hcoords : (21 : ℚ) = U ∧ (-84 : ℚ) = V := by
      simpa only [eightVisiblePoints, P₂₁neg, P,
        WeierstrassCurve.Affine.Point.some.injEq] using hi
    exact ⟨hcoords.1.symm, hcoords.2.symm⟩

theorem abscissa_eq_of_onFullTwoCurve
    {V W : ℚ} (h : OnFullTwoCurve V W) :
    V = 0 ∨ V = 9 ∨ V = -7 ∨ V = -3 ∨ V = 21 := by
  rcases fullTwo_point_classification
      (nonsingular_of_onFullTwoCurve h) with
      ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ |
        ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

private lemma not_sq_eq_twentyOne_mul_sq
    {m n : ℤ} (hmn : IsCoprime m n)
    (h : m ^ 2 = 21 * n ^ 2) : False := by
  have h3 : (3 : ℤ) ∣ m := by
    have h3sq : (3 : ℤ) ∣ m ^ 2 := ⟨7 * n ^ 2, by linear_combination h⟩
    exact (Int.Prime.dvd_pow' (by norm_num) h3sq)
  obtain ⟨k, hk⟩ := h3
  have h9 : 9 * k ^ 2 = 21 * n ^ 2 := by
    rw [hk] at h
    linear_combination h
  have h3n : (3 : ℤ) ∣ n := by
    have h3sq : (3 : ℤ) ∣ n ^ 2 := by
      have h7 : 3 * k ^ 2 = 7 * n ^ 2 := by linarith
      have hdvd : (3 : ℤ) ∣ 7 * n ^ 2 := ⟨k ^ 2, by linarith⟩
      rcases (Int.Prime.dvd_mul' (by norm_num) hdvd) with h' | h'
      · norm_num at h'
      · exact h'
    exact (Int.Prime.dvd_pow' (by norm_num) h3sq)
  have : IsUnit (3 : ℤ) := hmn.isUnit_of_dvd' ⟨k, hk⟩ h3n
  norm_num [Int.isUnit_iff] at this

private lemma not_three_mul_sq_eq_seven_mul_sq
    {m n : ℤ} (hmn : IsCoprime m n)
    (h : 3 * m ^ 2 = 7 * n ^ 2) : False := by
  have h7 : (7 : ℤ) ∣ m := by
    have h7sq : (7 : ℤ) ∣ m ^ 2 := by
      have hdvd : (7 : ℤ) ∣ 3 * m ^ 2 := ⟨n ^ 2, by linear_combination h⟩
      rcases (Int.Prime.dvd_mul' (by norm_num) hdvd) with h' | h'
      · norm_num at h'
      · exact h'
    exact (Int.Prime.dvd_pow' (by norm_num) h7sq)
  obtain ⟨k, hk⟩ := h7
  have h49 : 3 * (49 * k ^ 2) = 7 * n ^ 2 := by
    rw [hk] at h
    linear_combination h
  have h7n : (7 : ℤ) ∣ n := by
    have h7sq : (7 : ℤ) ∣ n ^ 2 := by
      have h21 : 21 * k ^ 2 = n ^ 2 := by linarith
      exact ⟨3 * k ^ 2, by linarith⟩
    exact (Int.Prime.dvd_pow' (by norm_num) h7sq)
  have : IsUnit (7 : ℤ) := hmn.isUnit_of_dvd' ⟨k, hk⟩ h7n
  norm_num [Int.isUnit_iff] at this

theorem principalQuarticClassified : PrincipalQuarticClassified := by
  intro m n c hmn hc
  by_cases hm : m = 0
  · exact Or.inl hm
  by_cases hn : n = 0
  · exact Or.inr (Or.inl hn)
  right; right
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  set V : ℚ := ((m : ℚ) / n) ^ 2 with hVdef
  set W : ℚ := (m : ℚ) * c / n ^ 3 with hWdef
  have hOn : OnFullTwoCurve V W := by
    unfold OnFullTwoCurve
    rw [hVdef, hWdef]
    have hcQ : (c : ℚ) ^ 2 =
        (m : ℚ) ^ 4 - 2 * m ^ 2 * n ^ 2 - 63 * n ^ 4 := by
      exact_mod_cast congrArg (fun z : ℤ ↦ (z : ℚ)) hc
    field_simp
    linear_combination hcQ
  have hVpos : 0 < V := by
    rw [hVdef]
    positivity
  rcases abscissa_eq_of_onFullTwoCurve hOn with
      h | h | h | h | h
  · exact absurd h (by positivity)
  · rw [hVdef] at h
    have : (m : ℚ) ^ 2 = 9 * n ^ 2 := by
      field_simp at h
      linear_combination h
    exact_mod_cast this
  · exact absurd h (by intro h'; rw [h'] at hVpos; norm_num at hVpos)
  · exact absurd h (by intro h'; rw [h'] at hVpos; norm_num at hVpos)
  · exfalso
    rw [hVdef] at h
    have h21 : (m : ℚ) ^ 2 = 21 * n ^ 2 := by
      field_simp at h
      linear_combination h
    exact not_sq_eq_twentyOne_mul_sq hmn (by exact_mod_cast h21)

theorem negativeThreeQuarticClassified :
    NegativeThreeQuarticClassified := by
  intro m n c hmn hc
  by_cases hm : m = 0
  · exact Or.inl hm
  by_cases hn : n = 0
  · exact Or.inr (Or.inl hn)
  right; right
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  set V : ℚ := -(3 * ((m : ℚ) / n) ^ 2) with hVdef
  set W : ℚ := 3 * (m : ℚ) * c / n ^ 3 with hWdef
  have hOn : OnFullTwoCurve V W := by
    unfold OnFullTwoCurve
    rw [hVdef, hWdef]
    have hcQ : (c : ℚ) ^ 2 =
        -3 * (m : ℚ) ^ 4 - 2 * m ^ 2 * n ^ 2 + 21 * n ^ 4 := by
      exact_mod_cast congrArg (fun z : ℤ ↦ (z : ℚ)) hc
    field_simp
    linear_combination 3 * hcQ
  have hVneg : V < 0 := by
    rw [hVdef]
    have : 0 < 3 * ((m : ℚ) / n) ^ 2 := by positivity
    linarith
  rcases abscissa_eq_of_onFullTwoCurve hOn with
      h | h | h | h | h
  · exact absurd h (by intro h'; rw [h'] at hVneg; norm_num at hVneg)
  · exact absurd h (by intro h'; rw [h'] at hVneg; norm_num at hVneg)
  · exfalso
    rw [hVdef] at h
    have h37 : 3 * (m : ℚ) ^ 2 = 7 * n ^ 2 := by
      field_simp at h
      linear_combination -h
    exact not_three_mul_sq_eq_seven_mul_sq hmn (by exact_mod_cast h37)
  · rw [hVdef] at h
    have : (m : ℚ) ^ 2 = n ^ 2 := by
      field_simp at h
      linear_combination -h
    exact_mod_cast this
  · exact absurd h (by intro h'; rw [h'] at hVneg; norm_num at hVneg)

theorem curve_affine_classification_unconditional
    {x y : ℚ} (hcurve : OnCurve x y) :
    (x = -1 / 4 ∧ y = 1 / 8) ∨
    (x = 2 ∧ y = -1) ∨
    (x = -2 ∧ y = 1) ∨
    (x = -1 ∧ y = 2) ∨
    (x = -1 ∧ y = -1) ∨
    (x = 5 ∧ y = 8) ∨
    (x = 5 ∧ y = -13) :=
  curve_affine_classification
    principalQuarticClassified negativeThreeQuarticClassified hcurve

theorem fullTwo_affine_classification_unconditional
    {V W : ℚ} (hcurve : OnFullTwoCurve V W) :
    (V = 0 ∧ W = 0) ∨
    (V = 9 ∧ W = 0) ∨
    (V = -7 ∧ W = 0) ∨
    (V = -3 ∧ W = 12) ∨
    (V = -3 ∧ W = -12) ∨
    (V = 21 ∧ W = 84) ∨
    (V = 21 ∧ W = -84) :=
  fullTwo_affine_classification
    principalQuarticClassified negativeThreeQuarticClassified hcurve

end MazurTorsion.XZeroTwentyOne
