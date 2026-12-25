import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalTwoTwelve
import Conjectures.CenterManuscripts.MazurCompositeExclusions.NaiveHeightDescent
import Conjectures.CenterManuscripts.MazurCompositeExclusions.QuarticDifferenceDescent
import Conjectures.CenterManuscripts.MazurCompositeExclusions.RatNorthcott
import Conjectures.CenterManuscripts.MazurCompositeExclusions.TwoTorsion
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloBase
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U18
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U60
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzVC

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB02.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalCubicDescent === -/
section
namespace MazurTorsion.ExceptionalCubic

open scoped WeierstrassCurve.Affine

def curve : WeierstrassCurve ℚ :=
  ⟨0, 2, 0, -3, 0⟩

def dualCurve : WeierstrassCurve ℚ :=
  ⟨0, -4, 0, 16, 0⟩

private instance curve_isElliptic : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private instance dualCurve_isElliptic : dualCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [dualCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private lemma nonsingular_zero_zero :
    curve.toAffine.Nonsingular 0 0 := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

private lemma nonsingular_neg_one_two :
    curve.toAffine.Nonsingular (-1) 2 := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

private lemma nonsingular_neg_one_neg_two :
    curve.toAffine.Nonsingular (-1) (-2) := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

private lemma nonsingular_three_six :
    curve.toAffine.Nonsingular 3 6 := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

private lemma nonsingular_three_neg_six :
    curve.toAffine.Nonsingular 3 (-6) := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

private lemma nonsingular_one_zero :
    curve.toAffine.Nonsingular 1 0 := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

private lemma nonsingular_neg_three_zero :
    curve.toAffine.Nonsingular (-3) 0 := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

def T : curve.toAffine.Point :=
  .some 0 0 nonsingular_zero_zero

def D : curve.toAffine.Point :=
  .some (-1) 2 nonsingular_neg_one_two

private def Dneg : curve.toAffine.Point :=
  .some (-1) (-2) nonsingular_neg_one_neg_two

def F : curve.toAffine.Point :=
  .some 3 6 nonsingular_three_six

private def Fneg : curve.toAffine.Point :=
  .some 3 (-6) nonsingular_three_neg_six

private def A : curve.toAffine.Point :=
  .some 1 0 nonsingular_one_zero

private def B : curve.toAffine.Point :=
  .some (-3) 0 nonsingular_neg_three_zero

private abbrev redTwo : ZMod 16 →+* ZMod 2 :=
  ZMod.castHom (by norm_num : 2 ∣ 16) (ZMod 2)

private lemma zmod_sixteen_obstruction :
    ∀ u w v : ZMod 16,
      (redTwo u ≠ 0 ∨ redTwo w ≠ 0) →
        v ^ 2 ≠ 2 * (u ^ 4 - 2 * u ^ 2 * w ^ 2 + 4 * w ^ 4) := by
  decide

lemma no_dual_two_class
    (U W V : ℤ) (hcoprime : IsCoprime U W) :
    V ^ 2 ≠ 2 * (U ^ 4 - 2 * U ^ 2 * W ^ 2 + 4 * W ^ 4) := by
  intro h
  have hparity :
      redTwo (U : ZMod 16) ≠ 0 ∨ redTwo (W : ZMod 16) ≠ 0 := by
    by_contra hboth
    simp only [not_or, not_not] at hboth
    have hUeven : Even U := by
      rw [← ZMod.intCast_eq_zero_iff_even]
      simpa [redTwo] using hboth.1
    have hWeven : Even W := by
      rw [← ZMod.intCast_eq_zero_iff_even]
      simpa [redTwo] using hboth.2
    have hunit : IsUnit (2 : ℤ) :=
      hcoprime.isUnit_of_dvd' (even_iff_two_dvd.mp hUeven) (even_iff_two_dvd.mp hWeven)
    exact (by norm_num [Int.isUnit_iff] at hunit)
  apply zmod_sixteen_obstruction (U : ZMod 16) (W : ZMod 16) (V : ZMod 16) hparity
  simpa using congrArg (fun z : ℤ ↦ (z : ZMod 16)) h

lemma no_dual_two_class_rat (z q : ℚ) :
    q ^ 2 ≠ 2 * (z ^ 4 - 2 * z ^ 2 + 4) := by
  intro h
  let U : ℤ := z.num
  let W : ℤ := z.den
  have hW : (W : ℚ) ≠ 0 := by
    dsimp [W]
    exact_mod_cast z.den_ne_zero
  have hz : z = (U : ℚ) / W := by
    exact z.num_div_den.symm
  have hscaled :
      (q * W ^ 2) ^ 2 =
        ((2 * (U ^ 4 - 2 * U ^ 2 * W ^ 2 + 4 * W ^ 4) : ℤ) : ℚ) := by
    rw [hz] at h
    field_simp [hW] at h
    calc
      (q * W ^ 2) ^ 2 = q ^ 2 * W ^ 4 := by ring
      _ = 2 * ((U : ℚ) ^ 2 * ((U : ℚ) ^ 2 - 2 * (W : ℚ) ^ 2) +
          (W : ℚ) ^ 4 * 4) := h
      _ = ((2 * (U ^ 4 - 2 * U ^ 2 * W ^ 2 + 4 * W ^ 4) : ℤ) : ℚ) := by
        push_cast
        ring
  have hsquareRat :
      IsSquare (((2 * (U ^ 4 - 2 * U ^ 2 * W ^ 2 + 4 * W ^ 4) : ℤ) : ℚ)) :=
    ⟨q * W ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨V, hV⟩ := Rat.isSquare_intCast_iff.mp hsquareRat
  apply no_dual_two_class U W V
  · simpa [U, W] using Rat.isCoprime_num_den z
  · simpa [pow_two] using hV.symm

private lemma common_divisor_dual_dvd_sixteen
    {m n d : ℤ} (hcoprime : IsCoprime m n)
    (hA : d ∣ m * n)
    (hB : d ∣ m ^ 2 - 4 * m * n + 16 * n ^ 2) :
    d ∣ 16 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hm3 : d ∣ m ^ 3 := by
    refine ⟨m * b + (4 * m - 16 * n) * a, ?_⟩
    linear_combination m * hb + (4 * m - 16 * n) * ha
  have h16n3 : d ∣ 16 * n ^ 3 := by
    refine ⟨n * b - (m - 4 * n) * a, ?_⟩
    linear_combination n * hb - (m - 4 * n) * ha
  have hcoprimePowers : IsCoprime (m ^ 3) (n ^ 3) :=
    hcoprime.pow
  have hcoprimeDN : IsCoprime d (n ^ 3) :=
    hcoprimePowers.of_isCoprime_of_dvd_left hm3
  exact hcoprimeDN.dvd_of_dvd_mul_right (by simpa [mul_comm] using h16n3)

private lemma positive_squareclass_of_gcd_dvd_sixteen
    {A B C : ℤ} (hApos : 0 < A) (hprod : A * B = C ^ 2)
    (hgcd : GCDMonoid.gcd A B ∣ (16 : ℤ)) :
    ∃ z : ℤ, A = z ^ 2 ∨ A = 2 * z ^ 2 := by
  let g : ℤ := GCDMonoid.gcd A B
  have hgA : g ∣ A := GCDMonoid.gcd_dvd_left A B
  have hgB : g ∣ B := GCDMonoid.gcd_dvd_right A B
  have hg0 : g ≠ 0 := by
    intro hg
    rw [hg] at hgA
    exact hApos.ne' (zero_dvd_iff.mp hgA)
  have hgpos : 0 < g :=
    lt_of_le_of_ne (Int.gcd_nonneg A B) (Ne.symm hg0)
  have hgC : g ∣ C := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (R := ℤ) (n := 2) (by norm_num)).mp
    simpa [pow_two, hprod] using mul_dvd_mul hgA hgB
  let a : ℤ := A / g
  let b : ℤ := B / g
  let c : ℤ := C / g
  have hga : g * a = A :=
    EuclideanDomain.mul_div_cancel' hg0 hgA
  have hgb : g * b = B :=
    EuclideanDomain.mul_div_cancel' hg0 hgB
  have hgc : g * c = C :=
    EuclideanDomain.mul_div_cancel' hg0 hgC
  have hab : a * b = c ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg0)
    calc
      g ^ 2 * (a * b) = A * B := by rw [← hga, ← hgb]; ring
      _ = C ^ 2 := hprod
      _ = g ^ 2 * c ^ 2 := by rw [← hgc]; ring
  have habcoprime : IsCoprime a b := by
    exact isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg0
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime habcoprime hab
  · have hAz : A = g * z ^ 2 := by rw [← hga, hz]
    have hgabs : g.natAbs ∣ 16 := by
      simpa using Int.natAbs_dvd_natAbs.mpr hgcd
    have hgleNat : g.natAbs ≤ 16 :=
      Nat.le_of_dvd (by norm_num) hgabs
    have hgle : g ≤ 16 := by
      have hgleCast : (g.natAbs : ℤ) ≤ 16 := by
        exact_mod_cast hgleNat
      simpa [Int.natCast_natAbs, abs_of_pos hgpos] using hgleCast
    have hgvals : g = 1 ∨ g = 2 ∨ g = 4 ∨ g = 8 ∨ g = 16 := by
      interval_cases g <;> norm_num at hgabs
      all_goals simp
    rcases hgvals with hg | hg | hg | hg | hg
    · rw [hg] at hAz
      exact ⟨z, Or.inl (by simpa using hAz)⟩
    · rw [hg] at hAz
      exact ⟨z, Or.inr (by simpa using hAz)⟩
    · rw [hg] at hAz
      exact ⟨2 * z, Or.inl (by nlinarith [hAz])⟩
    · rw [hg] at hAz
      exact ⟨2 * z, Or.inr (by nlinarith [hAz])⟩
    · rw [hg] at hAz
      exact ⟨4 * z, Or.inl (by nlinarith [hAz])⟩
  · have haNeg : a ≤ 0 := by nlinarith [sq_nonneg z]
    have : A ≤ 0 := by rw [← hga]; exact mul_nonpos_of_nonneg_of_nonpos hgpos.le haNeg
    exact (not_lt_of_ge this hApos).elim

theorem dual_abscissa_isSquare
    {X Y : ℚ} (hcurve : Y ^ 2 = X * (X ^ 2 - 4 * X + 16)) :
    IsSquare X := by
  rcases eq_or_ne X 0 with rfl | hX0
  · exact IsSquare.zero
  have hquadratic : 0 < X ^ 2 - 4 * X + 16 := by
    nlinarith [sq_nonneg (X - 2)]
  have hXpos : 0 < X := by
    by_contra! hXnonpos
    have hXneg : X < 0 := lt_of_le_of_ne hXnonpos hX0
    have hnegative : X * (X ^ 2 - 4 * X + 16) < 0 :=
      mul_neg_of_neg_of_pos hXneg hquadratic
    rw [← hcurve] at hnegative
    exact (not_lt_of_ge (sq_nonneg Y)) hnegative
  let m : ℤ := X.num
  let n : ℤ := X.den
  let A : ℤ := m * n
  let B : ℤ := m ^ 2 - 4 * m * n + 16 * n ^ 2
  have hnpos : 0 < n := by
    dsimp [n]
    exact_mod_cast X.den_pos
  have hn0q : (n : ℚ) ≠ 0 := by positivity
  have hX : X = (m : ℚ) / n := X.num_div_den.symm
  have hscaled :
      (Y * n ^ 2) ^ 2 = (((A * B : ℤ) : ℚ)) := by
    rw [hX] at hcurve
    field_simp [hn0q] at hcurve
    calc
      (Y * n ^ 2) ^ 2 = Y ^ 2 * n ^ 4 := by ring
      _ = (m : ℚ) * n *
          ((m : ℚ) ^ 2 - 4 * m * n + 16 * n ^ 2) := by
        linear_combination n * hcurve
      _ = (((A * B : ℤ) : ℚ)) := by
        dsimp [A, B]
        push_cast
        ring
  have hsquareRat : IsSquare (((A * B : ℤ) : ℚ)) :=
    ⟨Y * n ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨C, hC⟩ := Rat.isSquare_intCast_iff.mp hsquareRat
  have hprod : A * B = C ^ 2 := by
    simpa [pow_two] using hC
  have hApos : 0 < A := by
    have hmpos : 0 < m := by
      dsimp [m]
      exact Rat.num_pos.mpr hXpos
    exact mul_pos hmpos hnpos
  have hmnCoprime : IsCoprime m n := by
    simpa [m, n] using Rat.isCoprime_num_den X
  have hgcd : GCDMonoid.gcd A B ∣ (16 : ℤ) :=
    common_divisor_dual_dvd_sixteen hmnCoprime
      (GCDMonoid.gcd_dvd_left A B) (GCDMonoid.gcd_dvd_right A B)
  obtain ⟨z, hA | hA⟩ :=
    positive_squareclass_of_gcd_dvd_sixteen hApos hprod hgcd
  · refine ⟨(z : ℚ) / n, ?_⟩
    rw [hX]
    simp only [A] at hA
    field_simp [hn0q]
    exact_mod_cast hA
  · exfalso
    let r : ℚ := (z : ℚ) / n
    have hr : X = 2 * r ^ 2 := by
      rw [hX]
      simp only [A] at hA
      dsimp [r]
      field_simp [hn0q]
      exact_mod_cast hA
    have hr0 : r ≠ 0 := by
      intro hrzero
      rw [hrzero] at hr
      norm_num at hr
      exact hX0 hr
    apply no_dual_two_class_rat r (Y / (2 * r))
    rw [div_pow]
    field_simp [hr0]
    rw [hr] at hcurve
    nlinarith [hcurve]

private lemma common_divisor_curve_dvd_three
    {m n d : ℤ} (hcoprime : IsCoprime m n)
    (hA : d ∣ m * n)
    (hB : d ∣ m ^ 2 + 2 * m * n - 3 * n ^ 2) :
    d ∣ 3 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hm3 : d ∣ m ^ 3 := by
    refine ⟨m * b - (2 * m - 3 * n) * a, ?_⟩
    linear_combination m * hb - (2 * m - 3 * n) * ha
  have h3n3 : d ∣ 3 * n ^ 3 := by
    refine ⟨(m + 2 * n) * a - n * b, ?_⟩
    linear_combination (m + 2 * n) * ha - n * hb
  have hcoprimePowers : IsCoprime (m ^ 3) (n ^ 3) :=
    hcoprime.pow
  have hcoprimeDN : IsCoprime d (n ^ 3) :=
    hcoprimePowers.of_isCoprime_of_dvd_left hm3
  exact hcoprimeDN.dvd_of_dvd_mul_right (by simpa [mul_comm] using h3n3)

private lemma squareclass_of_gcd_dvd_three
    {A B C : ℤ} (hA0 : A ≠ 0) (hprod : A * B = C ^ 2)
    (hgcd : GCDMonoid.gcd A B ∣ (3 : ℤ)) :
    ∃ z : ℤ, A = z ^ 2 ∨ A = -z ^ 2 ∨ A = 3 * z ^ 2 ∨ A = -3 * z ^ 2 := by
  let g : ℤ := GCDMonoid.gcd A B
  have hgA : g ∣ A := GCDMonoid.gcd_dvd_left A B
  have hgB : g ∣ B := GCDMonoid.gcd_dvd_right A B
  have hg0 : g ≠ 0 := by
    intro hg
    rw [hg] at hgA
    exact hA0 (zero_dvd_iff.mp hgA)
  have hgpos : 0 < g :=
    lt_of_le_of_ne (Int.gcd_nonneg A B) (Ne.symm hg0)
  have hgC : g ∣ C := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (R := ℤ) (n := 2) (by norm_num)).mp
    simpa [pow_two, hprod] using mul_dvd_mul hgA hgB
  let a : ℤ := A / g
  let b : ℤ := B / g
  let c : ℤ := C / g
  have hga : g * a = A :=
    EuclideanDomain.mul_div_cancel' hg0 hgA
  have hgb : g * b = B :=
    EuclideanDomain.mul_div_cancel' hg0 hgB
  have hgc : g * c = C :=
    EuclideanDomain.mul_div_cancel' hg0 hgC
  have hab : a * b = c ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg0)
    calc
      g ^ 2 * (a * b) = A * B := by rw [← hga, ← hgb]; ring
      _ = C ^ 2 := hprod
      _ = g ^ 2 * c ^ 2 := by rw [← hgc]; ring
  have habcoprime : IsCoprime a b :=
    isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg0
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime habcoprime hab
  · have hAz : A = g * z ^ 2 := by rw [← hga, hz]
    have hgabs : g.natAbs ∣ 3 := by
      simpa using Int.natAbs_dvd_natAbs.mpr hgcd
    have hgleNat : g.natAbs ≤ 3 :=
      Nat.le_of_dvd (by norm_num) hgabs
    have hgle : g ≤ 3 := by
      have hgleCast : (g.natAbs : ℤ) ≤ 3 := by exact_mod_cast hgleNat
      simpa [Int.natCast_natAbs, abs_of_pos hgpos] using hgleCast
    have hgvals : g = 1 ∨ g = 3 := by
      interval_cases g <;> norm_num at hgabs
      all_goals simp
    rcases hgvals with hg | hg
    · rw [hg] at hAz
      exact ⟨z, Or.inl (by simpa using hAz)⟩
    · rw [hg] at hAz
      exact ⟨z, Or.inr (Or.inr (Or.inl (by simpa using hAz)))⟩
  · have hAz : A = -(g * z ^ 2) := by rw [← hga, hz]; ring
    have hgabs : g.natAbs ∣ 3 := by
      simpa using Int.natAbs_dvd_natAbs.mpr hgcd
    have hgleNat : g.natAbs ≤ 3 :=
      Nat.le_of_dvd (by norm_num) hgabs
    have hgle : g ≤ 3 := by
      have hgleCast : (g.natAbs : ℤ) ≤ 3 := by exact_mod_cast hgleNat
      simpa [Int.natCast_natAbs, abs_of_pos hgpos] using hgleCast
    have hgvals : g = 1 ∨ g = 3 := by
      interval_cases g <;> norm_num at hgabs
      all_goals simp
    rcases hgvals with hg | hg
    · rw [hg] at hAz
      exact ⟨z, Or.inr (Or.inl (by simpa using hAz))⟩
    · rw [hg] at hAz
      exact ⟨z, Or.inr (Or.inr (Or.inr (by nlinarith [hAz])))⟩

theorem curve_abscissa_squareclass
    {u y : ℚ} (hu : u ≠ 0)
    (hcurve : y ^ 2 = u * (u ^ 2 + 2 * u - 3)) :
    (∃ z : ℚ, u = z ^ 2) ∨
      (∃ z : ℚ, u = -z ^ 2) ∨
      (∃ z : ℚ, u = 3 * z ^ 2) ∨
      (∃ z : ℚ, u = -3 * z ^ 2) := by
  let m : ℤ := u.num
  let n : ℤ := u.den
  let A : ℤ := m * n
  let B : ℤ := m ^ 2 + 2 * m * n - 3 * n ^ 2
  have hn0q : (n : ℚ) ≠ 0 := by
    dsimp [n]
    positivity
  have hU : u = (m : ℚ) / n := u.num_div_den.symm
  have hscaled :
      (y * n ^ 2) ^ 2 = (((A * B : ℤ) : ℚ)) := by
    rw [hU] at hcurve
    field_simp [hn0q] at hcurve
    calc
      (y * n ^ 2) ^ 2 = y ^ 2 * n ^ 4 := by ring
      _ = (m : ℚ) * n *
          ((m : ℚ) ^ 2 + 2 * m * n - 3 * n ^ 2) := by
        linear_combination n * hcurve
      _ = (((A * B : ℤ) : ℚ)) := by
        dsimp [A, B]
        push_cast
        ring
  have hsquareRat : IsSquare (((A * B : ℤ) : ℚ)) :=
    ⟨y * n ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨C, hC⟩ := Rat.isSquare_intCast_iff.mp hsquareRat
  have hprod : A * B = C ^ 2 := by
    simpa [pow_two] using hC
  have hA0 : A ≠ 0 := by
    apply mul_ne_zero
    · dsimp [m]
      exact Rat.num_ne_zero.mpr hu
    · dsimp [n]
      exact_mod_cast u.den_ne_zero
  have hmnCoprime : IsCoprime m n := by
    simpa [m, n] using Rat.isCoprime_num_den u
  have hgcd : GCDMonoid.gcd A B ∣ (3 : ℤ) :=
    common_divisor_curve_dvd_three hmnCoprime
      (GCDMonoid.gcd_dvd_left A B) (GCDMonoid.gcd_dvd_right A B)
  obtain ⟨z, hA | hA | hA | hA⟩ :=
    squareclass_of_gcd_dvd_three hA0 hprod hgcd
  · left
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hU]
    simp only [A] at hA
    field_simp [hn0q]
    exact_mod_cast hA
  · right; left
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hU]
    simp only [A] at hA
    field_simp [hn0q]
    exact_mod_cast hA
  · right; right; left
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hU]
    simp only [A] at hA
    field_simp [hn0q]
    exact_mod_cast hA
  · right; right; right
    have hA' : A = -(3 * z ^ 2) := by nlinarith [hA]
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hU]
    simp only [A] at hA'
    field_simp [hn0q]
    exact_mod_cast hA'

private lemma y_linear_of_v_definition
    {X Y q v : ℚ} (hq0 : q ≠ 0)
    (hv : v = -1 + X / 2 - Y / (2 * q)) :
    Y = q * (X - 2 - 2 * v) := by
  field_simp [hq0] at hv
  linear_combination hv

private lemma y_formula_of_linear
    {X Y q v : ℚ} (hv0 : v ≠ 0)
    (hlinear : Y = q * (X - 2 - 2 * v))
    (hXv : X * v = v ^ 2 + 2 * v - 3) :
    Y = -q * (v ^ 2 + 3) / v := by
  rw [hlinear]
  field_simp [hv0]
  linear_combination q * hXv

private lemma y_formula_squared
    {Y q v : ℚ} (hv0 : v ≠ 0)
    (hY : Y = -q * (v ^ 2 + 3) / v) :
    Y ^ 2 * v ^ 2 = q ^ 2 * (v ^ 2 + 3) ^ 2 := by
  rw [hY]
  field_simp [hv0]

theorem double_of_square_abscissa
    {u y : ℚ} (hu0 : u ≠ 0) (hP : curve.toAffine.Nonsingular u y)
    (huSquare : IsSquare u) :
    ∃ Q : curve.toAffine.Point,
      (2 : ℕ) • Q = WeierstrassCurve.Affine.Point.some u y hP := by
  obtain ⟨s, hs⟩ := huSquare
  have hu : u = s ^ 2 := by simpa [pow_two] using hs
  have hs0 : s ≠ 0 := by
    intro hszero
    rw [hszero] at hu
    norm_num at hu
    exact hu0 hu
  have hcurve : y ^ 2 = u * (u ^ 2 + 2 * u - 3) := by
    have heq := hP.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    norm_num [curve] at heq
    nlinarith
  let t : ℚ := y / s
  have ht : t ^ 2 = u ^ 2 + 2 * u - 3 := by
    dsimp [t]
    rw [div_pow]
    field_simp [hs0]
    nlinarith [hcurve, hu]
  let X : ℚ := 2 + 2 * u - 2 * t
  let Y : ℚ := 2 * s * X
  have hXprod : X * (2 + 2 * u + 2 * t) = 16 := by
    dsimp [X]
    nlinarith [ht]
  have hX0 : X ≠ 0 := by
    intro hX
    rw [hX] at hXprod
    norm_num at hXprod
  have hdualFactor : X ^ 2 - 4 * X + 16 = 4 * u * X := by
    dsimp [X]
    nlinarith [ht]
  have hdual : Y ^ 2 = X * (X ^ 2 - 4 * X + 16) := by
    rw [hdualFactor]
    dsimp [Y]
    rw [hu]
    ring
  obtain ⟨q, hq⟩ := dual_abscissa_isSquare hdual
  have hXq : X = q ^ 2 := by simpa [pow_two] using hq
  have hq0 : q ≠ 0 := by
    intro hqzero
    rw [hqzero] at hXq
    norm_num at hXq
    exact hX0 hXq
  have hYq :
      (Y / q) ^ 2 = X ^ 2 - 4 * X + 16 := by
    rw [div_pow]
    field_simp [hq0]
    nlinarith [hdual, hXq]
  let v : ℚ := -1 + X / 2 - Y / (2 * q)
  let w : ℚ := q * v
  have hvdef : v = -1 + X / 2 - Y / (2 * q) := rfl
  have hwdef : w = q * v := rfl
  have hXv : X * v = v ^ 2 + 2 * v - 3 := by
    dsimp [v]
    field_simp [hq0] at hYq ⊢
    nlinarith [hYq, hXq]
  have hv0 : v ≠ 0 := by
    intro hvzero
    rw [hvzero] at hXv
    norm_num at hXv
  have hw0 : w ≠ 0 :=
    mul_ne_zero hq0 hv0
  have hcurveQ : w ^ 2 = v * (v ^ 2 + 2 * v - 3) := by
    rw [hwdef]
    rw [← hXv, hXq]
    ring
  have hQ : curve.toAffine.Nonsingular v w := by
    apply curve.toAffine.equation_iff_nonsingular.mp
    rw [WeierstrassCurve.Affine.equation_iff]
    norm_num [curve]
    nlinarith [hcurveQ]
  have hwneneg : w ≠ -w := by
    intro h
    apply hw0
    linarith
  have hneg : w ≠ curve.toAffine.negY v w := by
    simp only [WeierstrassCurve.Affine.negY]
    norm_num [curve]
    exact hwneneg
  let Q : curve.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some v w hQ
  have hdouble :=
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hQ) hneg
  have hslope :
      curve.toAffine.slope v v w w =
        (3 * v ^ 2 + 4 * v - 3) / (2 * w) := by
    simp [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY,
      curve, hwneneg]
    ring
  have haddX :
      curve.toAffine.addX v v (curve.toAffine.slope v v w w) =
        (v ^ 2 + 3) ^ 2 / (4 * w ^ 2) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX]
    norm_num [curve]
    field_simp [hw0]
    rw [hcurveQ]
    ring
  have hYformula : Y = -q * (v ^ 2 + 3) / v := by
    exact y_formula_of_linear hv0
      (y_linear_of_v_definition hq0 hvdef) hXv
  have haddXeq :
      curve.toAffine.addX v v (curve.toAffine.slope v v w w) = u := by
    rw [haddX]
    have hYsq : Y ^ 2 = 4 * u * X ^ 2 := by
      dsimp [Y]
      rw [hu]
      ring
    have hYformulaCleared :
        Y ^ 2 * v ^ 2 = q ^ 2 * (v ^ 2 + 3) ^ 2 :=
      y_formula_squared hv0 hYformula
    have hcancel :
        q ^ 2 * (v ^ 2 + 3) ^ 2 =
          q ^ 2 * (4 * u * q ^ 2 * v ^ 2) := by
      calc
        q ^ 2 * (v ^ 2 + 3) ^ 2 = Y ^ 2 * v ^ 2 := hYformulaCleared.symm
        _ = q ^ 2 * (4 * u * q ^ 2 * v ^ 2) := by rw [hYsq, hXq]; ring
    have htarget : (v ^ 2 + 3) ^ 2 = 4 * w ^ 2 * u := by
      have hcancelled :=
        mul_left_cancel₀ (pow_ne_zero 2 hq0) hcancel
      calc
        (v ^ 2 + 3) ^ 2 = 4 * u * q ^ 2 * v ^ 2 := hcancelled
        _ = 4 * w ^ 2 * u := by rw [hwdef]; ring
    rw [htarget]
    field_simp [hw0]
  have hXcoord :
      (Q + Q) =
          WeierstrassCurve.Affine.Point.some u y hP ∨
        (Q + Q) =
          -WeierstrassCurve.Affine.Point.some u y hP := by
    rw [hdouble]
    apply WeierstrassCurve.Affine.Point.X_eq_iff.mp
    exact haddXeq
  rcases hXcoord with hQQ | hQQ
  · exact ⟨Q, by simpa [two_nsmul] using hQQ⟩
  · refine ⟨-Q, ?_⟩
    simp only [two_nsmul]
    calc
      -Q + -Q = -(Q + Q) := by rw [neg_add]
      _ = -(-WeierstrassCurve.Affine.Point.some u y hP) := by rw [hQQ]
      _ = WeierstrassCurve.Affine.Point.some u y hP := neg_neg _

private lemma curve_equation_of_nonsingular
    {u y : ℚ} (hP : curve.toAffine.Nonsingular u y) :
    y ^ 2 = u * (u ^ 2 + 2 * u - 3) := by
  have heq := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  norm_num [curve] at heq
  nlinarith

private lemma decompose_of_sub_eq_some
    {P R : curve.toAffine.Point} {x y : ℚ}
    {hxy : curve.toAffine.Nonsingular x y}
    (hsub : P - R = .some x y hxy)
    (hx0 : x ≠ 0) (hxSquare : IsSquare x) :
    ∃ Q : curve.toAffine.Point, P = R + (2 : ℕ) • Q := by
  obtain ⟨Q, hQ⟩ := double_of_square_abscissa hx0 hxy hxSquare
  refine ⟨Q, ?_⟩
  calc
    P = R + (P - R) := by abel
    _ = R + (2 : ℕ) • Q := by rw [hsub, hQ]

private lemma decompose_neg_three_class
    {u y z : ℚ} (hu0 : u ≠ 0)
    (hP : curve.toAffine.Nonsingular u y)
    (hu : u = -3 * z ^ 2) :
    ∃ Q : curve.toAffine.Point,
      .some u y hP = T + (2 : ℕ) • Q := by
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz] at hu
    norm_num at hu
    exact hu0 hu
  have hcurve := curve_equation_of_nonsingular hP
  have hslope :
      curve.toAffine.slope u 0 y 0 = y / u := by
    simp [WeierstrassCurve.Affine.slope, hu0]
  have haddX :
      curve.toAffine.addX u 0 (curve.toAffine.slope u 0 y 0) = -3 / u := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX]
    norm_num [curve]
    field_simp [hu0]
    nlinarith [hcurve]
  let hsum : curve.toAffine.Nonsingular
      (curve.toAffine.addX u 0 (curve.toAffine.slope u 0 y 0))
      (curve.toAffine.addY u 0 y (curve.toAffine.slope u 0 y 0)) :=
    WeierstrassCurve.Affine.nonsingular_add hP nonsingular_zero_zero
      (fun h ↦ hu0 h.1)
  have hsub :
      (.some u y hP : curve.toAffine.Point) - T =
        .some
          (curve.toAffine.addX u 0 (curve.toAffine.slope u 0 y 0))
          (curve.toAffine.addY u 0 y (curve.toAffine.slope u 0 y 0)) hsum := by
    have hnegT : -T = T := by
      rw [T, WeierstrassCurve.Affine.Point.neg_some]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      norm_num [WeierstrassCurve.Affine.negY, curve]
    rw [sub_eq_add_neg, hnegT]
    change (.some u y hP : curve.toAffine.Point) +
        .some 0 0 nonsingular_zero_zero = _
    exact WeierstrassCurve.Affine.Point.add_of_X_ne hu0
  apply decompose_of_sub_eq_some hsub
  · rw [haddX, hu]
    exact div_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0))
  · refine ⟨1 / z, ?_⟩
    rw [haddX, hu]
    field_simp [hz0]

private lemma decompose_neg_one_class
    {u y z : ℚ} (hu0 : u ≠ 0)
    (hP : curve.toAffine.Nonsingular u y)
    (hu : u = -z ^ 2) :
    ∃ Q : curve.toAffine.Point,
      .some u y hP = D + (2 : ℕ) • Q := by
  have hcurve := curve_equation_of_nonsingular hP
  rcases eq_or_ne u (-1) with huD | huD
  · clear hu
    subst u
    have hySq : y ^ 2 = (2 : ℚ) ^ 2 := by
      norm_num at hcurve ⊢
      exact hcurve
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hySq with hy | hy
    · subst y
      refine ⟨0, ?_⟩
      simp [D]
    · have hy' : y = -2 := by simpa using hy
      subst y
      have hpoint :
          (.some (-1) (-2) hP : curve.toAffine.Point) = -D := by
        rw [D, WeierstrassCurve.Affine.Point.neg_some]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        norm_num [WeierstrassCurve.Affine.negY, curve]
      refine ⟨-D, ?_⟩
      rw [hpoint]
      simp only [two_nsmul]
      abel
  · have hz0 : z ≠ 0 := by
      intro hz
      rw [hz] at hu
      norm_num at hu
      exact hu0 hu
    have huplus : u + 1 ≠ 0 := by
      intro h
      apply huD
      linarith
    have hslope :
        curve.toAffine.slope u (-1) y (-2) = (y + 2) / (u + 1) := by
      simp [WeierstrassCurve.Affine.slope, huD]
    have haddX :
        curve.toAffine.addX u (-1)
            (curve.toAffine.slope u (-1) y (-2)) =
          ((y + 2) / (u + 1)) ^ 2 - u - 1 := by
      rw [hslope]
      simp only [WeierstrassCurve.Affine.addX]
      norm_num [curve]
      ring
    have hnumerator : y - 2 * u ≠ 0 := by
      intro hzero
      have hy : y = 2 * u := by linarith
      have hfactor : u * ((u + 1) * (u - 3)) = 0 := by
        rw [hy] at hcurve
        nlinarith [hcurve]
      rcases mul_eq_zero.mp hfactor with hu' | hfactor
      · exact hu0 hu'
      rcases mul_eq_zero.mp hfactor with hleft | hright
      · apply huD
        linarith
      · have hu3 : u = 3 := by linarith
        rw [hu3] at hu
        nlinarith [sq_nonneg z]
    let w : ℚ := (y - 2 * u) / ((u + 1) * z)
    have haddXsq :
        curve.toAffine.addX u (-1)
            (curve.toAffine.slope u (-1) y (-2)) = w ^ 2 := by
      rw [haddX]
      dsimp [w]
      field_simp [huplus, hz0]
      nlinarith [hcurve, hu]
    let hsum : curve.toAffine.Nonsingular
        (curve.toAffine.addX u (-1)
          (curve.toAffine.slope u (-1) y (-2)))
        (curve.toAffine.addY u (-1) y
          (curve.toAffine.slope u (-1) y (-2))) :=
      WeierstrassCurve.Affine.nonsingular_add hP nonsingular_neg_one_neg_two
        (fun h ↦ huD h.1)
    have hnegD :
        -D = .some (-1) (-2) nonsingular_neg_one_neg_two := by
      rw [D, WeierstrassCurve.Affine.Point.neg_some]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      norm_num [WeierstrassCurve.Affine.negY, curve]
    have hsub :
        (.some u y hP : curve.toAffine.Point) - D =
          .some
            (curve.toAffine.addX u (-1)
              (curve.toAffine.slope u (-1) y (-2)))
            (curve.toAffine.addY u (-1) y
              (curve.toAffine.slope u (-1) y (-2))) hsum := by
      rw [sub_eq_add_neg, hnegD]
      exact WeierstrassCurve.Affine.Point.add_of_X_ne huD
    apply decompose_of_sub_eq_some hsub
    · rw [haddXsq]
      exact pow_ne_zero 2
        (div_ne_zero hnumerator (mul_ne_zero huplus hz0))
    · refine ⟨w, ?_⟩
      simpa [pow_two] using haddXsq

private lemma decompose_three_class
    {u y z : ℚ} (hu0 : u ≠ 0)
    (hP : curve.toAffine.Nonsingular u y)
    (hu : u = 3 * z ^ 2) :
    ∃ Q : curve.toAffine.Point,
      .some u y hP = F + (2 : ℕ) • Q := by
  have hcurve := curve_equation_of_nonsingular hP
  rcases eq_or_ne u 3 with huF | huF
  · clear hu
    subst u
    have hySq : y ^ 2 = (6 : ℚ) ^ 2 := by
      norm_num at hcurve ⊢
      exact hcurve
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hySq with hy | hy
    · subst y
      refine ⟨0, ?_⟩
      simp [F]
    · have hy' : y = -6 := by simpa using hy
      subst y
      have hpoint :
          (.some 3 (-6) hP : curve.toAffine.Point) = -F := by
        rw [F, WeierstrassCurve.Affine.Point.neg_some]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        norm_num [WeierstrassCurve.Affine.negY, curve]
      refine ⟨-F, ?_⟩
      rw [hpoint]
      simp only [two_nsmul]
      abel
  · have hz0 : z ≠ 0 := by
      intro hz
      rw [hz] at hu
      norm_num at hu
      exact hu0 hu
    have huminus : u - 3 ≠ 0 := by
      intro h
      apply huF
      linarith
    have hslope :
        curve.toAffine.slope u 3 y (-6) = (y + 6) / (u - 3) := by
      simp [WeierstrassCurve.Affine.slope, huF]
    have haddX :
        curve.toAffine.addX u 3
            (curve.toAffine.slope u 3 y (-6)) =
          ((y + 6) / (u - 3)) ^ 2 - u - 5 := by
      rw [hslope]
      simp only [WeierstrassCurve.Affine.addX]
      norm_num [curve]
      ring
    have hnumerator : -6 * u - 3 * y ≠ 0 := by
      intro hzero
      have hy : y = -2 * u := by linarith
      have hfactor : u * ((u + 1) * (u - 3)) = 0 := by
        rw [hy] at hcurve
        nlinarith [hcurve]
      rcases mul_eq_zero.mp hfactor with hu' | hfactor
      · exact hu0 hu'
      rcases mul_eq_zero.mp hfactor with hleft | hright
      · have huminusone : u = -1 := by linarith
        rw [huminusone] at hu
        nlinarith [sq_nonneg z]
      · apply huF
        linarith
    let w : ℚ := (-6 * u - 3 * y) / ((u - 3) * (3 * z))
    have haddXsq :
        curve.toAffine.addX u 3
            (curve.toAffine.slope u 3 y (-6)) = w ^ 2 := by
      rw [haddX]
      dsimp [w]
      field_simp [huminus, hz0]
      nlinarith [hcurve, hu]
    let hsum : curve.toAffine.Nonsingular
        (curve.toAffine.addX u 3
          (curve.toAffine.slope u 3 y (-6)))
        (curve.toAffine.addY u 3 y
          (curve.toAffine.slope u 3 y (-6))) :=
      WeierstrassCurve.Affine.nonsingular_add hP nonsingular_three_neg_six
        (fun h ↦ huF h.1)
    have hnegF :
        -F = .some 3 (-6) nonsingular_three_neg_six := by
      rw [F, WeierstrassCurve.Affine.Point.neg_some]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      norm_num [WeierstrassCurve.Affine.negY, curve]
    have hsub :
        (.some u y hP : curve.toAffine.Point) - F =
          .some
            (curve.toAffine.addX u 3
              (curve.toAffine.slope u 3 y (-6)))
            (curve.toAffine.addY u 3 y
              (curve.toAffine.slope u 3 y (-6))) hsum := by
      rw [sub_eq_add_neg, hnegF]
      exact WeierstrassCurve.Affine.Point.add_of_X_ne huF
    apply decompose_of_sub_eq_some hsub
    · rw [haddXsq]
      exact pow_ne_zero 2
        (div_ne_zero hnumerator
          (mul_ne_zero huminus (mul_ne_zero (by norm_num) hz0)))
    · refine ⟨w, ?_⟩
      simpa [pow_two] using haddXsq

theorem four_doubling_cosets (P : curve.toAffine.Point) :
    (∃ Q : curve.toAffine.Point, P = (2 : ℕ) • Q) ∨
      (∃ Q : curve.toAffine.Point, P = D + (2 : ℕ) • Q) ∨
      (∃ Q : curve.toAffine.Point, P = F + (2 : ℕ) • Q) ∨
      (∃ Q : curve.toAffine.Point, P = T + (2 : ℕ) • Q) := by
  cases P with
  | zero =>
    left
    exact ⟨0, rfl⟩
  | some u y hP =>
    have hcurve := curve_equation_of_nonsingular hP
    rcases eq_or_ne u 0 with rfl | hu0
    · have hy : y = 0 := by
        norm_num at hcurve
        nlinarith [sq_nonneg y]
      subst y
      right; right; right
      refine ⟨0, ?_⟩
      simp [T]
    · rcases curve_abscissa_squareclass hu0 hcurve with
        ⟨z, hu⟩ | ⟨z, hu⟩ | ⟨z, hu⟩ | ⟨z, hu⟩
      · left
        obtain ⟨Q, hQ⟩ :=
          double_of_square_abscissa hu0 hP ⟨z, by simpa [pow_two] using hu⟩
        exact ⟨Q, hQ.symm⟩
      · right; left
        exact decompose_neg_one_class hu0 hP hu
      · right; right; left
        exact decompose_three_class hu0 hP hu
      · right; right; right
        exact decompose_neg_three_class hu0 hP hu

abbrev doublingRange : AddSubgroup curve.toAffine.Point :=
  (nsmulAddMonoidHom (α := curve.toAffine.Point) 2).range

private def doublingRepresentative : Fin 4 → curve.toAffine.Point
  | 0 => 0
  | 1 => D
  | 2 => F
  | 3 => T

private lemma doubling_quotient_surjective :
    Function.Surjective
      (fun i : Fin 4 ↦
        QuotientAddGroup.mk' doublingRange (doublingRepresentative i)) := by
  intro c
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective doublingRange c
  rcases four_doubling_cosets P with
      ⟨Q, hQ⟩ | ⟨Q, hQ⟩ | ⟨Q, hQ⟩ | ⟨Q, hQ⟩
  · refine ⟨0, (QuotientAddGroup.mk'_eq_mk' doublingRange).mpr ?_⟩
    refine ⟨(2 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
    simpa [doublingRepresentative] using hQ.symm
  · refine ⟨1, (QuotientAddGroup.mk'_eq_mk' doublingRange).mpr ?_⟩
    refine ⟨(2 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
    simpa [doublingRepresentative] using hQ.symm
  · refine ⟨2, (QuotientAddGroup.mk'_eq_mk' doublingRange).mpr ?_⟩
    refine ⟨(2 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
    simpa [doublingRepresentative] using hQ.symm
  · refine ⟨3, (QuotientAddGroup.mk'_eq_mk' doublingRange).mpr ?_⟩
    refine ⟨(2 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
    simpa [doublingRepresentative] using hQ.symm

theorem doubling_finiteIndex : doublingRange.FiniteIndex := by
  letI : Finite (curve.toAffine.Point ⧸ doublingRange) :=
    Finite.of_surjective _ doubling_quotient_surjective
  exact AddSubgroup.finiteIndex_of_finite_quotient

theorem point_fg : AddGroup.FG curve.toAffine.Point :=
  WeierstrassCurve.Affine.fg_point_of_finiteIndex_two curve
    doubling_finiteIndex

theorem doubling_index_le_four : doublingRange.index ≤ 4 := by
  rw [AddSubgroup.index_eq_card]
  exact (Nat.card_le_card_of_surjective _
    doubling_quotient_surjective).trans_eq (by simp)

private lemma double_T : (2 : ℕ) • T = 0 := by
  simp only [two_nsmul]
  rw [T]
  apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
  norm_num [WeierstrassCurve.Affine.negY, curve]

private lemma double_A : (2 : ℕ) • A = 0 := by
  simp only [two_nsmul]
  rw [A]
  apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
  norm_num [WeierstrassCurve.Affine.negY, curve]

private lemma double_B : (2 : ℕ) • B = 0 := by
  simp only [two_nsmul]
  rw [B]
  apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
  norm_num [WeierstrassCurve.Affine.negY, curve]

private def fourToTwoTorsion :
    Fin 4 → {P : curve.toAffine.Point // (2 : ℕ) • P = 0}
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨T, double_T⟩
  | 2 => ⟨A, double_A⟩
  | 3 => ⟨B, double_B⟩

private lemma fourToTwoTorsion_injective :
    Function.Injective fourToTwoTorsion := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [fourToTwoTorsion, T, A, B] at hij ⊢
  all_goals norm_num at hij

theorem two_torsion_card_eq_four :
    Nat.card {P : curve.toAffine.Point // (2 : ℕ) • P = 0} = 4 := by
  letI : Finite {P : curve.toAffine.Point // (2 : ℕ) • P = 0} :=
    MazurTorsion.finite_two_torsion curve
  apply le_antisymm
  · change Set.ncard {P : curve.toAffine.Point | (2 : ℕ) • P = 0} ≤ 4
    exact MazurTorsion.ncard_two_torsion_le_four curve
  · simpa using
      (Nat.card_le_card_of_injective fourToTwoTorsion
        fourToTwoTorsion_injective)

theorem point_rank_zero :
    Module.finrank ℤ curve.toAffine.Point = 0 := by
  letI : AddGroup.FG curve.toAffine.Point := point_fg
  have hker :
      Nat.card
          (nsmulAddMonoidHom (α := curve.toAffine.Point) 2).ker =
        4 := by
    change Nat.card
      {P : curve.toAffine.Point // (2 : ℕ) • P = 0} = 4
    exact two_torsion_card_eq_four
  have hformula :=
    AddSubgroup.index_range_nsmul_of_fg curve.toAffine.Point
      (by norm_num : (2 : ℕ) ≠ 0)
  rw [hker] at hformula
  have hpow : 2 ^ Module.finrank ℤ curve.toAffine.Point ≤ 1 := by
    have := doubling_index_le_four
    change
      (nsmulAddMonoidHom (α := curve.toAffine.Point) 2).range.index ≤ 4 at this
    omega
  have hpowequal : 2 ^ Module.finrank ℤ curve.toAffine.Point = 1 :=
    le_antisymm hpow
      (Nat.one_le_pow _ _ (by norm_num))
  simpa using hpowequal

theorem point_finite : Finite curve.toAffine.Point := by
  letI : AddGroup.FG curve.toAffine.Point := point_fg
  letI : Module.Finite ℤ curve.toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr point_fg
  have hmoduleTorsion : Module.IsTorsion ℤ curve.toAffine.Point :=
    (Module.finrank_eq_zero_iff_isTorsion (R := ℤ)).mp point_rank_zero
  exact AddCommGroup.finite_of_fg_torsion curve.toAffine.Point
    (AddMonoid.isTorsion_iff_isTorsion_int.mpr hmoduleTorsion)

private def eightPoints : Fin 8 → curve.toAffine.Point
  | 0 => 0
  | 1 => T
  | 2 => A
  | 3 => B
  | 4 => D
  | 5 => Dneg
  | 6 => F
  | 7 => Fneg

private lemma eightPoints_injective :
    Function.Injective eightPoints := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [eightPoints, T, A, B, D, Dneg, F, Fneg] at hij ⊢
  all_goals norm_num at hij

private theorem point_eq_one_of_eight [Finite curve.toAffine.Point]
    (hcard : Nat.card curve.toAffine.Point ≤ 8)
    (P : curve.toAffine.Point) :
    P = 0 ∨ P = T ∨ P = A ∨ P = B ∨
      P = D ∨ P = Dneg ∨ P = F ∨ P = Fneg := by
  have hbijective : Function.Bijective eightPoints :=
    eightPoints_injective.bijective_of_nat_card_le (by simpa using hcard)
  obtain ⟨i, hi⟩ := hbijective.2 P
  fin_cases i
  · left
    simpa [eightPoints] using hi.symm
  · right; left
    simpa [eightPoints] using hi.symm
  · right; right; left
    simpa [eightPoints] using hi.symm
  · right; right; right; left
    simpa [eightPoints] using hi.symm
  · right; right; right; right; left
    simpa [eightPoints] using hi.symm
  · right; right; right; right; right; left
    simpa [eightPoints] using hi.symm
  · right; right; right; right; right; right; left
    simpa [eightPoints] using hi.symm
  · right; right; right; right; right; right; right
    simpa [eightPoints] using hi.symm

theorem exceptionalCubicIsTrivial_of_point_card_le_eight
    [Finite curve.toAffine.Point]
    (hcard : Nat.card curve.toAffine.Point ≤ 8) :
    MazurTorsion.ExceptionalCubicIsTrivial := by
  intro X Y hXY
  let u : ℚ := (X - 6) / 4
  let y : ℚ := Y / 8
  have hcurve : y ^ 2 = u * (u ^ 2 + 2 * u - 3) := by
    dsimp [u, y]
    nlinarith [hXY]
  have hP : curve.toAffine.Nonsingular u y := by
    apply curve.toAffine.equation_iff_nonsingular.mp
    rw [WeierstrassCurve.Affine.equation_iff]
    norm_num [curve]
    nlinarith [hcurve]
  rcases point_eq_one_of_eight hcard (.some u y hP) with
      h | h | h | h | h | h | h | h
  · exact (WeierstrassCurve.Affine.Point.some_ne_zero hP h).elim
  · right; right; left
    simp only [T, WeierstrassCurve.Affine.Point.some.injEq] at h
    dsimp [u] at h
    linarith [h.1]
  · right; right; right; left
    simp only [A, WeierstrassCurve.Affine.Point.some.injEq] at h
    dsimp [u] at h
    linarith [h.1]
  · left
    simp only [B, WeierstrassCurve.Affine.Point.some.injEq] at h
    dsimp [u] at h
    linarith [h.1]
  · right; left
    simp only [D, WeierstrassCurve.Affine.Point.some.injEq] at h
    dsimp [u] at h
    linarith [h.1]
  · right; left
    simp only [Dneg, WeierstrassCurve.Affine.Point.some.injEq] at h
    dsimp [u] at h
    linarith [h.1]
  · right; right; right; right
    simp only [F, WeierstrassCurve.Affine.Point.some.injEq] at h
    dsimp [u] at h
    linarith [h.1]
  · right; right; right; right
    simp only [Fneg, WeierstrassCurve.Affine.Point.some.injEq] at h
    dsimp [u] at h
    linarith [h.1]

end MazurTorsion.ExceptionalCubic
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalCubicDescent === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderSixteenReduction === -/
section
namespace MazurTorsion.Kubert

open scoped WeierstrassCurve.Affine

def normalizedCurve (a b : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, a, 0, b, 0⟩

private lemma normalized_curve_equation
    {a b x y : ℚ}
    (h : (normalizedCurve a b).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  have heq := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simpa [normalizedCurve] using heq

private lemma normalized_duplication_identity_algebra
    {a b x y x₂ : ℚ} (hy : y ≠ 0)
    (hcurve : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x)
    (hx₂ :
      x₂ =
        ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 -
          a - 2 * x) :
    x₂ * (2 * y) ^ 2 = (x ^ 2 - b) ^ 2 := by
  rw [hx₂]
  field_simp [hy]
  linear_combination -4 * (a + 2 * x) * hcurve

lemma normalized_duplication_identity_of_double
    {a b x y x₂ y₂ : ℚ}
    [_hE : (normalizedCurve a b).IsElliptic]
    (hP : (normalizedCurve a b).toAffine.Nonsingular x y)
    (hP₂ : (normalizedCurve a b).toAffine.Nonsingular x₂ y₂)
    (hdouble :
      (2 : ℕ) •
          WeierstrassCurve.Affine.Point.some x y hP =
        WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂) :
    x₂ * (2 * y) ^ 2 = (x ^ 2 - b) ^ 2 := by
  let W := normalizedCurve a b
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    have hzero :
        (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hP = 0 := by
      rw [two_nsmul,
        WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy]
    rw [hzero] at hdouble
    exact WeierstrassCurve.Affine.Point.some_ne_zero hP₂ hdouble.symm
  have hy0 : y ≠ 0 := by
    intro hy0
    apply hy
    simp [W, normalizedCurve, WeierstrassCurve.Affine.negY, hy0]
  let ℓ := W.toAffine.slope x x y y
  have hadd :=
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne
      (W := W.toAffine) (h₁ := hP) hy
  have hx₂ : W.toAffine.addX x x ℓ = x₂ := by
    have hsum :
        WeierstrassCurve.Affine.Point.some x y hP +
            WeierstrassCurve.Affine.Point.some x y hP =
          WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂ := by
      simpa [two_nsmul] using hdouble
    exact (WeierstrassCurve.Affine.Point.some.inj
      (hadd.symm.trans hsum)).1
  have hℓ :
      ℓ = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
    dsimp [ℓ]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    simp only [WeierstrassCurve.Affine.negY]
    simp [W, normalizedCurve]
    ring
  apply normalized_duplication_identity_algebra hy0
    (normalized_curve_equation hP)
  rw [← hx₂]
  simp only [WeierstrassCurve.Affine.addX]
  rw [hℓ]
  simp [W, normalizedCurve]
  ring

private lemma isCoprime_sub_sq_left
    {m n : ℤ} (hmn : IsCoprime m n) :
    IsCoprime (m ^ 2 - n ^ 2) n := by
  have hsq : IsCoprime (m ^ 2) n := hmn.pow_left
  simpa only [pow_two, sub_eq_add_neg, mul_neg] using
    (hsq.add_mul_left_left (-n))

private lemma isCoprime_add_sq_left
    {m n : ℤ} (hmn : IsCoprime m n) :
    IsCoprime (m ^ 2 + n ^ 2) n := by
  have hsq : IsCoprime (m ^ 2) n := hmn.pow_left
  simpa [pow_two] using
    (hsq.add_mul_left_left n)

private lemma odd_sq_sub_sq_of_opposite_parity
    {m n : ℤ}
    (hpar : (m % 2 = 0 ∧ n % 2 = 1) ∨
      (m % 2 = 1 ∧ n % 2 = 0)) :
    Odd (m ^ 2 - n ^ 2) := by
  rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · obtain ⟨m₀, hm₀⟩ := Int.dvd_of_emod_eq_zero hm
    obtain ⟨n₀, hn₀⟩ :=
      exists_eq_mul_left_of_dvd (Int.dvd_self_sub_of_emod_eq hn)
    rw [sub_eq_iff_eq_add] at hn₀
    rw [Int.odd_iff]
    have hform :
        m ^ 2 - n ^ 2 =
          2 * (2 * m₀ ^ 2 - 2 * n₀ ^ 2 - 2 * n₀ - 1) + 1 := by
      rw [hm₀, hn₀]
      ring
    rw [hform]
    omega
  · obtain ⟨n₀, hn₀⟩ := Int.dvd_of_emod_eq_zero hn
    obtain ⟨m₀, hm₀⟩ :=
      exists_eq_mul_left_of_dvd (Int.dvd_self_sub_of_emod_eq hm)
    rw [sub_eq_iff_eq_add] at hm₀
    rw [Int.odd_iff]
    have hform :
        m ^ 2 - n ^ 2 =
          2 * (2 * m₀ ^ 2 + 2 * m₀ - 2 * n₀ ^ 2) + 1 := by
      rw [hm₀, hn₀]
      ring
    rw [hform]
    omega

private lemma odd_sq_add_sq_of_opposite_parity
    {m n : ℤ}
    (hpar : (m % 2 = 0 ∧ n % 2 = 1) ∨
      (m % 2 = 1 ∧ n % 2 = 0)) :
    Odd (m ^ 2 + n ^ 2) := by
  rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · obtain ⟨m₀, hm₀⟩ := Int.dvd_of_emod_eq_zero hm
    obtain ⟨n₀, hn₀⟩ :=
      exists_eq_mul_left_of_dvd (Int.dvd_self_sub_of_emod_eq hn)
    rw [sub_eq_iff_eq_add] at hn₀
    rw [Int.odd_iff]
    have hform :
        m ^ 2 + n ^ 2 =
          2 * (2 * m₀ ^ 2 + 2 * n₀ ^ 2 + 2 * n₀) + 1 := by
      rw [hm₀, hn₀]
      ring
    rw [hform]
    omega
  · obtain ⟨n₀, hn₀⟩ := Int.dvd_of_emod_eq_zero hn
    obtain ⟨m₀, hm₀⟩ :=
      exists_eq_mul_left_of_dvd (Int.dvd_self_sub_of_emod_eq hm)
    rw [sub_eq_iff_eq_add] at hm₀
    rw [Int.odd_iff]
    have hform :
        m ^ 2 + n ^ 2 =
          2 * (2 * m₀ ^ 2 + 2 * m₀ + 2 * n₀ ^ 2) + 1 := by
      rw [hm₀, hn₀]
      ring
    rw [hform]
    omega

private lemma odd_sub_of_opposite_parity
    {m n : ℤ}
    (hpar : (m % 2 = 0 ∧ n % 2 = 1) ∨
      (m % 2 = 1 ∧ n % 2 = 0)) :
    Odd (m - n) := by
  rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · obtain ⟨m₀, hm₀⟩ := Int.dvd_of_emod_eq_zero hm
    obtain ⟨n₀, hn₀⟩ :=
      exists_eq_mul_left_of_dvd (Int.dvd_self_sub_of_emod_eq hn)
    rw [sub_eq_iff_eq_add] at hn₀
    refine ⟨m₀ - n₀ - 1, ?_⟩
    rw [hm₀, hn₀]
    ring
  · obtain ⟨n₀, hn₀⟩ := Int.dvd_of_emod_eq_zero hn
    obtain ⟨m₀, hm₀⟩ :=
      exists_eq_mul_left_of_dvd (Int.dvd_self_sub_of_emod_eq hm)
    rw [sub_eq_iff_eq_add] at hm₀
    refine ⟨m₀ - n₀, ?_⟩
    rw [hm₀, hn₀]
    ring

private lemma opposite_parity_pairwise_coprime
    {m n : ℤ} (hmn : IsCoprime m n)
    (hpar : (m % 2 = 0 ∧ n % 2 = 1) ∨
      (m % 2 = 1 ∧ n % 2 = 0)) :
    IsCoprime (m ^ 2 - n ^ 2) (m ^ 2 + n ^ 2) ∧
      IsCoprime (m ^ 2 - n ^ 2) (m ^ 2 + 2 * m * n - n ^ 2) ∧
      IsCoprime (m ^ 2 + n ^ 2) (m ^ 2 + 2 * m * n - n ^ 2) := by
  have hAq : IsCoprime (m ^ 2 - n ^ 2) n :=
    isCoprime_sub_sq_left hmn
  have hAp : IsCoprime (m ^ 2 - n ^ 2) m := by
    have h := isCoprime_sub_sq_left hmn.symm
    simpa only [neg_sub] using h.neg_left
  have hA2 : IsCoprime (m ^ 2 - n ^ 2) 2 :=
    Int.isCoprime_two_right.mpr
      (odd_sq_sub_sq_of_opposite_parity hpar)
  have hA2q2 : IsCoprime (m ^ 2 - n ^ 2) (2 * n ^ 2) :=
    hA2.mul_right hAq.pow_right
  have hAB : IsCoprime (m ^ 2 - n ^ 2) (m ^ 2 + n ^ 2) := by
    have h := hA2q2.add_mul_left_right 1
    rw [show 2 * n ^ 2 + (m ^ 2 - n ^ 2) * 1 =
      m ^ 2 + n ^ 2 by ring] at h
    exact h
  have hA2mn : IsCoprime (m ^ 2 - n ^ 2) (2 * m * n) :=
    (hA2.mul_right hAp).mul_right hAq
  have hAC :
    IsCoprime (m ^ 2 - n ^ 2) (m ^ 2 + 2 * m * n - n ^ 2) := by
    have h := hA2mn.add_mul_left_right 1
    rw [show 2 * m * n + (m ^ 2 - n ^ 2) * 1 =
      m ^ 2 + 2 * m * n - n ^ 2 by ring] at h
    exact h
  have hBq : IsCoprime (m ^ 2 + n ^ 2) n :=
    isCoprime_add_sq_left hmn
  have hB2 : IsCoprime (m ^ 2 + n ^ 2) 2 :=
    Int.isCoprime_two_right.mpr
      (odd_sq_add_sq_of_opposite_parity hpar)
  have hDq : IsCoprime (m - n) n := by
    have h := hmn.add_mul_left_left (-1)
    rw [show m + n * (-1) = m - n by ring] at h
    exact h
  have hD2 : IsCoprime (m - n) 2 :=
    Int.isCoprime_two_right.mpr (odd_sub_of_opposite_parity hpar)
  have hD2q2 : IsCoprime (m - n) (2 * n ^ 2) :=
    hD2.mul_right hDq.pow_right
  have hBD : IsCoprime (m ^ 2 + n ^ 2) (m - n) := by
    have h := hD2q2.symm.add_mul_left_left (m + n)
    rw [show 2 * n ^ 2 + (m - n) * (m + n) =
      m ^ 2 + n ^ 2 by ring] at h
    exact h
  have hB2qD : IsCoprime (m ^ 2 + n ^ 2) (2 * n * (m - n)) :=
    (hB2.mul_right hBq).mul_right hBD
  have hBC :
      IsCoprime (m ^ 2 + n ^ 2) (m ^ 2 + 2 * m * n - n ^ 2) := by
    have h := hB2qD.add_mul_left_right 1
    rw [show 2 * n * (m - n) + (m ^ 2 + n ^ 2) * 1 =
      m ^ 2 + 2 * m * n - n ^ 2 by ring] at h
    exact h
  exact ⟨hAB, hAC, hBC⟩

private theorem no_opposite_parity_certificate
    {m n z : ℤ} (hmn : IsCoprime m n) (hm : m ≠ 0) (hn : n ≠ 0)
    (hA : m ^ 2 - n ^ 2 ≠ 0)
    (hpar : (m % 2 = 0 ∧ n % 2 = 1) ∨
      (m % 2 = 1 ∧ n % 2 = 0))
    (hprod :
      (m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) *
        (m ^ 2 + 2 * m * n - n ^ 2) = z ^ 2) :
    False := by
  obtain ⟨hAB, hAC, hBC⟩ :=
    opposite_parity_pairwise_coprime hmn hpar
  obtain ⟨a, ha⟩ : ∃ a : ℤ,
      m ^ 2 - n ^ 2 = a ^ 2 ∨ m ^ 2 - n ^ 2 = -a ^ 2 := by
    apply Int.sq_of_isCoprime (hAB.mul_right hAC) (c := z)
    linear_combination hprod
  obtain ⟨b, hb⟩ : ∃ b : ℤ,
      m ^ 2 + n ^ 2 = b ^ 2 ∨ m ^ 2 + n ^ 2 = -b ^ 2 := by
    apply Int.sq_of_isCoprime (hAB.symm.mul_right hBC) (c := z)
    linear_combination hprod
  have hBpos : 0 < m ^ 2 + n ^ 2 := by
    positivity
  have hbpos : m ^ 2 + n ^ 2 = b ^ 2 := by
    rcases hb with hb | hb
    · exact hb
    · nlinarith [sq_nonneg b]
  have ha0 : a ≠ 0 := by
    intro ha0
    subst a
    rcases ha with ha | ha <;> norm_num at ha <;> exact hA ha
  have hb0 : b ≠ 0 := by
    intro hb0
    subst b
    norm_num at hbpos
    nlinarith [sq_pos_of_ne_zero hm, sq_pos_of_ne_zero hn]
  have hmn0 : 2 * m * n ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hm) hn
  apply MazurTorsion.QuarticDifference.sq_ne_quartic_sub_quartic
    hb0 ha0 hmn0
  calc
    b ^ 4 - a ^ 4 = (b ^ 2) ^ 2 - (a ^ 2) ^ 2 := by ring
    _ = (m ^ 2 + n ^ 2) ^ 2 - (m ^ 2 - n ^ 2) ^ 2 := by
      rcases ha with ha | ha
      · rw [← hbpos, ← ha]
      · rw [← hbpos, ha]
        ring
    _ = (2 * m * n) ^ 2 := by ring

private lemma opposite_parity_of_odd_sum
    {r s : ℤ} (hodd : Odd (r + s)) :
    (r % 2 = 0 ∧ s % 2 = 1) ∨
      (r % 2 = 1 ∧ s % 2 = 0) := by
  rw [Int.odd_iff] at hodd
  rcases Int.emod_two_eq_zero_or_one r with hr | hr <;>
    rcases Int.emod_two_eq_zero_or_one s with hs | hs <;> omega

private theorem no_odd_odd_certificate
    {m n z : ℤ} (hmn : IsCoprime m n)
    (hmOdd : Odd m) (hnOdd : Odd n)
    (hA : m ^ 2 - n ^ 2 ≠ 0)
    (hprod :
      (m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) *
        (m ^ 2 + 2 * m * n - n ^ 2) = z ^ 2) :
    False := by
  obtain ⟨m₀, hm₀⟩ :=
    exists_eq_mul_left_of_dvd
      (Int.dvd_self_sub_of_emod_eq (Int.odd_iff.mp hmOdd))
  obtain ⟨n₀, hn₀⟩ :=
    exists_eq_mul_left_of_dvd
      (Int.dvd_self_sub_of_emod_eq (Int.odd_iff.mp hnOdd))
  rw [sub_eq_iff_eq_add] at hm₀ hn₀
  let r : ℤ := m₀ + n₀ + 1
  let s : ℤ := m₀ - n₀
  have hmrs : m = r + s := by
    rw [hm₀]
    simp only [r, s]
    ring
  have hnrs : n = r - s := by
    rw [hn₀]
    simp only [r, s]
    ring
  have hrs : IsCoprime r s := by
    obtain ⟨u, v, huv⟩ := hmn
    refine ⟨u + v, u - v, ?_⟩
    rw [hmrs, hnrs] at huv
    linear_combination huv
  have hrsParity :
      (r % 2 = 0 ∧ s % 2 = 1) ∨
        (r % 2 = 1 ∧ s % 2 = 0) := by
    apply opposite_parity_of_odd_sum
    rw [← hmrs]
    exact hmOdd
  have hpair := opposite_parity_pairwise_coprime hrs hrsParity
  have hKrs :
      IsCoprime (r ^ 2 + s ^ 2) (r * s) :=
    Int.isCoprime_of_sq_sum' hrs
  have hKr : IsCoprime (r ^ 2 + s ^ 2) r :=
    hKrs.of_mul_right_left
  have hKs : IsCoprime (r ^ 2 + s ^ 2) s :=
    hKrs.of_mul_right_right
  have hDr :
      IsCoprime (r ^ 2 + 2 * r * s - s ^ 2) r := by
    have h :=
      (hrs.symm.pow_left (m := 2)).neg_left.add_mul_left_left (r + 2 * s)
    rw [show -(s ^ 2) + r * (r + 2 * s) =
      r ^ 2 + 2 * r * s - s ^ 2 by ring] at h
    exact h
  have hDs :
      IsCoprime (r ^ 2 + 2 * r * s - s ^ 2) s := by
    have h := (hrs.pow_left (m := 2)).add_mul_left_left (2 * r - s)
    rw [show r ^ 2 + s * (2 * r - s) =
      r ^ 2 + 2 * r * s - s ^ 2 by ring] at h
    exact h
  have hKD :
      IsCoprime (r ^ 2 + s ^ 2) (r ^ 2 + 2 * r * s - s ^ 2) :=
    hpair.2.2
  have hscaled :
      16 * (r * s * (r ^ 2 + s ^ 2) *
        (r ^ 2 + 2 * r * s - s ^ 2)) = z ^ 2 := by
    rw [← hprod, hmrs, hnrs]
    ring
  have hfourPow : (4 : ℤ) ^ 2 ∣ z ^ 2 := by
    refine ⟨r * s * (r ^ 2 + s ^ 2) *
      (r ^ 2 + 2 * r * s - s ^ 2), ?_⟩
    rw [← hscaled]
    ring
  have hfour : (4 : ℤ) ∣ z :=
    (Int.pow_dvd_pow_iff two_ne_zero).mp hfourPow
  obtain ⟨w, hw⟩ := hfour
  have hsmall :
      r * s * (r ^ 2 + s ^ 2) *
        (r ^ 2 + 2 * r * s - s ^ 2) = w ^ 2 := by
    rw [hw] at hscaled
    nlinarith
  have hrD :
      IsCoprime r (r ^ 2 + 2 * r * s - s ^ 2) :=
    hDr.symm
  have hsD :
      IsCoprime s (r ^ 2 + 2 * r * s - s ^ 2) :=
    hDs.symm
  have hrK : IsCoprime r (r ^ 2 + s ^ 2) := hKr.symm
  have hsK : IsCoprime s (r ^ 2 + s ^ 2) := hKs.symm
  obtain ⟨a, ha⟩ : ∃ a : ℤ, r = a ^ 2 ∨ r = -a ^ 2 := by
    apply Int.sq_of_isCoprime
      ((hrs.mul_right hrK).mul_right hrD) (c := w)
    linear_combination hsmall
  obtain ⟨b, hb⟩ : ∃ b : ℤ, s = b ^ 2 ∨ s = -b ^ 2 := by
    apply Int.sq_of_isCoprime
      ((hrs.symm.mul_right hsK).mul_right hsD) (c := w)
    linear_combination hsmall
  obtain ⟨c, hc⟩ : ∃ c : ℤ,
      r ^ 2 + s ^ 2 = c ^ 2 ∨ r ^ 2 + s ^ 2 = -c ^ 2 := by
    apply Int.sq_of_isCoprime
      ((hKr.mul_right hKs).mul_right hKD) (c := w)
    linear_combination hsmall
  have hrs0 : r * s ≠ 0 := by
    intro hrs0
    apply hA
    rw [hmrs, hnrs]
    rcases mul_eq_zero.mp hrs0 with hr0 | hs0
    · simp [hr0]
    · simp [hs0]
  have hr0 : r ≠ 0 := fun hr0 ↦ hrs0 (by simp [hr0])
  have hs0 : s ≠ 0 := fun hs0 ↦ hrs0 (by simp [hs0])
  have hKpos : 0 < r ^ 2 + s ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hr0, sq_pos_of_ne_zero hs0]
  have hcpos : r ^ 2 + s ^ 2 = c ^ 2 := by
    rcases hc with hc | hc
    · exact hc
    · nlinarith [sq_nonneg c]
  have ha0 : a ≠ 0 := by
    intro ha0
    subst a
    rcases ha with ha | ha <;> norm_num at ha <;> exact hr0 ha
  have hb0 : b ≠ 0 := by
    intro hb0
    subst b
    rcases hb with hb | hb <;> norm_num at hb <;> exact hs0 hb
  apply not_fermat_42 ha0 hb0
  calc
    a ^ 4 + b ^ 4 = (a ^ 2) ^ 2 + (b ^ 2) ^ 2 := by ring
    _ = r ^ 2 + s ^ 2 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [← ha, ← hb]
      · rw [← ha, hb]
        ring
      · rw [ha, ← hb]
        ring
      · rw [ha, hb]
        ring
    _ = c ^ 2 := hcpos

lemma integral_certificate_of_sextic_solution
    {u v : ℚ}
    (hcurve :
      v ^ 2 = (u ^ 2 - 1) * (u ^ 2 + 1) *
        (u ^ 2 + 2 * u - 1)) :
    IsSquare
      ((u.num ^ 2 - (u.den : ℤ) ^ 2) *
        (u.num ^ 2 + (u.den : ℤ) ^ 2) *
        (u.num ^ 2 + 2 * u.num * (u.den : ℤ) -
          (u.den : ℤ) ^ 2)) := by
  let m : ℤ := u.num
  let n : ℤ := u.den
  let A : ℤ := m ^ 2 - n ^ 2
  let B : ℤ := m ^ 2 + n ^ 2
  let C : ℤ := m ^ 2 + 2 * m * n - n ^ 2
  have hn0 : (n : ℚ) ≠ 0 := by
    dsimp [n]
    exact_mod_cast u.den_ne_zero
  have hu : u = (m : ℚ) / n := u.num_div_den.symm
  have hscaled :
      (v * (n : ℚ) ^ 3) ^ 2 = (((A * B * C : ℤ) : ℚ)) := by
    calc
      (v * (n : ℚ) ^ 3) ^ 2 = v ^ 2 * (n : ℚ) ^ 6 := by ring
      _ = (((m : ℚ) ^ 2 - (n : ℚ) ^ 2) *
          ((m : ℚ) ^ 2 + (n : ℚ) ^ 2) *
          ((m : ℚ) ^ 2 + 2 * (m : ℚ) * n - (n : ℚ) ^ 2)) := by
        rw [hcurve, hu]
        field_simp [hn0]
      _ = (((A * B * C : ℤ) : ℚ)) := by
        dsimp [A, B, C]
        push_cast
        ring
  have hsquareRat : IsSquare (((A * B * C : ℤ) : ℚ)) :=
    ⟨v * (n : ℚ) ^ 3, by simpa [pow_two] using hscaled.symm⟩
  rw [← Rat.isSquare_intCast_iff]
  simpa [A, B, C, m, n] using hsquareRat

theorem no_nondegenerate_sextic_solution
    {u v : ℚ} (hu : u ≠ 0) (huOne : u ^ 2 ≠ 1) :
    v ^ 2 ≠
      (u ^ 2 - 1) * (u ^ 2 + 1) *
        (u ^ 2 + 2 * u - 1) := by
  intro hcurve
  let m : ℤ := u.num
  let n : ℤ := u.den
  have hmn : IsCoprime m n := by
    simpa [m, n] using Rat.isCoprime_num_den u
  have hm : m ≠ 0 := by
    dsimp [m]
    exact Rat.num_ne_zero.mpr hu
  have hn : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast u.den_ne_zero
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have huFrac : u = (m : ℚ) / n := u.num_div_den.symm
  have hA : m ^ 2 - n ^ 2 ≠ 0 := by
    intro hA0
    apply huOne
    rw [huFrac]
    field_simp [hnq]
    exact_mod_cast (sub_eq_zero.mp hA0)
  obtain ⟨z, hz⟩ :=
    integral_certificate_of_sextic_solution hcurve
  have hprod :
      (m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) *
        (m ^ 2 + 2 * m * n - n ^ 2) = z ^ 2 := by
    simpa [m, n, pow_two] using hz
  rcases Int.emod_two_eq_zero_or_one m with hmEven | hmOdd
  · rcases Int.emod_two_eq_zero_or_one n with hnEven | hnOdd
    · have htwoM : (2 : ℤ) ∣ m := Int.dvd_of_emod_eq_zero hmEven
      have htwoN : (2 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero hnEven
      have hunit : IsUnit (2 : ℤ) :=
        hmn.isUnit_of_dvd' htwoM htwoN
      exact (by norm_num [Int.isUnit_iff] at hunit)
    · exact no_opposite_parity_certificate hmn hm hn hA
        (Or.inl ⟨hmEven, hnOdd⟩) hprod
  · rcases Int.emod_two_eq_zero_or_one n with hnEven | hnOdd
    · exact no_opposite_parity_certificate hmn hm hn hA
        (Or.inr ⟨hmOdd, hnEven⟩) hprod
    · exact no_odd_odd_certificate hmn
        (Int.odd_iff.mpr hmOdd) (Int.odd_iff.mpr hnOdd) hA hprod

private lemma sextic_solution_of_square_relation
    {n ξ : ℚ} (hn : n ≠ 0) (hξ : ξ ≠ 0) (hnOne : n ^ 2 ≠ 1)
    (hsquare :
      (n * (ξ ^ 2 + 1) - 2 * n ^ 3 * ξ) ^ 2 =
        (ξ * (n ^ 4 - 1)) ^ 2) :
    ∃ N V : ℚ, N ≠ 0 ∧ N ^ 2 ≠ 1 ∧
      V ^ 2 =
        (N ^ 2 - 1) * (N ^ 2 + 1) *
          (N ^ 2 + 2 * N - 1) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with hplus | hminus
  · have hnPlus : n + 1 ≠ 0 := by
      intro hnPlus
      apply hnOne
      have hnNeg : n = -1 := by linarith
      rw [hnNeg]
      norm_num
    have hlinear :
        n * (ξ ^ 2 + 1) =
          ξ * (2 * n ^ 3 + n ^ 4 - 1) := by
      linear_combination hplus
    refine ⟨n, n * (ξ ^ 2 - 1) / (ξ * (n + 1)),
      hn, hnOne, ?_⟩
    field_simp [hξ, hnPlus]
    linear_combination
      (n * (ξ ^ 2 + 1) +
        ξ * (2 * n ^ 3 + n ^ 4 - 1)) * hlinear
  · have hnMinus : 1 - n ≠ 0 := by
      intro hnMinus
      apply hnOne
      have hnPos : n = 1 := by linarith
      rw [hnPos]
      norm_num
    have hlinear :
        n * (ξ ^ 2 + 1) =
          ξ * (2 * n ^ 3 - n ^ 4 + 1) := by
      linear_combination hminus
    refine ⟨-n, (-n) * (ξ ^ 2 - 1) / (ξ * (1 - n)),
      neg_ne_zero.mpr hn, ?_, ?_⟩
    · simpa only [neg_sq] using hnOne
    · field_simp [hξ, hnMinus]
      linear_combination
        (n * (ξ ^ 2 + 1) +
          ξ * (2 * n ^ 3 - n ^ 4 + 1)) * hlinear

lemma square_relation_of_scaled_duplication
    {n s ξ : ℚ}
    (hP : 4 * s ^ 2 * n ^ 4 = (n ^ 2 - 1) ^ 4)
    (hR :
      4 * n ^ 2 * (ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ) =
        (ξ ^ 2 - 1) ^ 2) :
    (n * (ξ ^ 2 + 1) - 2 * n ^ 3 * ξ) ^ 2 =
      (ξ * (n ^ 4 - 1)) ^ 2 := by
  linear_combination ξ ^ 2 * hP - n ^ 2 * hR

theorem no_scaled_duplication_chain
    {n s ξ : ℚ} (hn : n ≠ 0) (hξ : ξ ≠ 0)
    (hnOne : n ^ 2 ≠ 1)
    (hP : 4 * s ^ 2 * n ^ 4 = (n ^ 2 - 1) ^ 4)
    (hR :
      4 * n ^ 2 * (ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ) =
        (ξ ^ 2 - 1) ^ 2) :
    False := by
  have hsquare :=
    square_relation_of_scaled_duplication hP hR
  obtain ⟨N, V, hN, hNOne, hV⟩ :=
    sextic_solution_of_square_relation hn hξ hnOne hsquare
  exact no_nondegenerate_sextic_solution hN hNOne hV

private lemma first_scaled_identity
    {n s t : ℚ}
    (hcurve : t ^ 2 = n ^ 6 + (s ^ 2 - 2) * n ^ 4 + n ^ 2)
    (hdup : 4 * t ^ 2 = (n ^ 4 - 1) ^ 2) :
    4 * s ^ 2 * n ^ 4 = (n ^ 2 - 1) ^ 4 := by
  nlinarith [hcurve, hdup]

private lemma second_scaled_identity
    {n s ξ η : ℚ}
    (hcurve : η ^ 2 = ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ)
    (hdup : 4 * n ^ 2 * η ^ 2 = (ξ ^ 2 - 1) ^ 2) :
    4 * n ^ 2 * (ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ) =
      (ξ ^ 2 - 1) ^ 2 := by
  linear_combination -4 * n ^ 2 * hcurve + hdup

private lemma quotient_square_of_duplication
    {b x y x₂ : ℚ} (hy : y ≠ 0)
    (hdup : x₂ * (2 * y) ^ 2 = (x ^ 2 - b) ^ 2) :
    ((x ^ 2 - b) / (2 * y)) ^ 2 = x₂ := by
  field_simp [hy]
  nlinarith [hdup]

private theorem no_normalized_coordinate_duplication_chain_aux
    {a b xR yR xP yP xQ yQ f g : ℚ}
    (hRcurve : yR ^ 2 = xR ^ 3 + a * xR ^ 2 + b * xR)
    (hPcurve : yP ^ 2 = xP ^ 3 + a * xP ^ 2 + b * xP)
    (hQcurve : yQ ^ 2 = xQ ^ 3 + a * xQ ^ 2 + b * xQ)
    (hRP : xP * (2 * yR) ^ 2 = (xR ^ 2 - b) ^ 2)
    (hPQ : xQ * (2 * yP) ^ 2 = (xP ^ 2 - b) ^ 2)
    (hb : b = xQ ^ 2)
    (hf : f ^ 2 = xP) (hg : g ^ 2 = xQ)
    (hxR : xR ≠ 0) (hxP : xP ≠ 0) (hxQ : xQ ≠ 0)
    (hxPQ : xP ≠ xQ) :
    False := by
  have hf0 : f ≠ 0 := by
    intro hf0
    apply hxP
    rw [← hf, hf0]
    norm_num
  have hg0 : g ≠ 0 := by
    intro hg0
    apply hxQ
    rw [← hg, hg0]
    norm_num
  have hbg : b = g ^ 4 := by
    rw [hb, ← hg]
    ring
  let n : ℚ := f / g
  let s : ℚ := yQ / g ^ 3
  let ξ : ℚ := xR / g ^ 2
  let t : ℚ := yP / g ^ 3
  let η : ℚ := yR / g ^ 3
  have hn : n ≠ 0 := div_ne_zero hf0 hg0
  have hξ : ξ ≠ 0 := div_ne_zero hxR (pow_ne_zero 2 hg0)
  have hnOne : n ^ 2 ≠ 1 := by
    intro hnOne
    apply hxPQ
    rw [← hf, ← hg]
    dsimp [n] at hnOne
    field_simp [hg0] at hnOne
    exact hnOne
  have haScaled : a = g ^ 2 * (s ^ 2 - 2) := by
    dsimp [s]
    field_simp [hg0]
    rw [← hg, hbg] at hQcurve
    nlinarith [hQcurve]
  have hsCoeff : s ^ 2 - 2 = a / g ^ 2 := by
    rw [haScaled]
    field_simp [hg0]
  have hPscaled :
      t ^ 2 = n ^ 6 + (s ^ 2 - 2) * n ^ 4 + n ^ 2 := by
    rw [hsCoeff]
    dsimp [t, n]
    field_simp [hg0]
    rw [← hf, hbg] at hPcurve
    nlinarith [hPcurve]
  have hPQscaled :
      4 * t ^ 2 = (n ^ 4 - 1) ^ 2 := by
    dsimp [t, n]
    field_simp [hg0]
    rw [← hg, ← hf, hbg] at hPQ
    nlinarith [hPQ]
  have hPidentity : 4 * s ^ 2 * n ^ 4 = (n ^ 2 - 1) ^ 4 :=
    first_scaled_identity hPscaled hPQscaled
  have hRscaled :
      η ^ 2 = ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ := by
    rw [hsCoeff]
    dsimp [η, ξ]
    field_simp [hg0]
    rw [hbg] at hRcurve
    nlinarith [hRcurve]
  have hRPscaled :
      4 * n ^ 2 * η ^ 2 = (ξ ^ 2 - 1) ^ 2 := by
    dsimp [n, η, ξ]
    field_simp [hg0]
    rw [← hf, hbg] at hRP
    ring_nf at hRP ⊢
    exact hRP
  have hRidentity :
      4 * n ^ 2 * (ξ ^ 3 + (s ^ 2 - 2) * ξ ^ 2 + ξ) =
        (ξ ^ 2 - 1) ^ 2 :=
    second_scaled_identity hRscaled hRPscaled
  exact no_scaled_duplication_chain hn hξ hnOne hPidentity hRidentity

theorem no_normalized_coordinate_duplication_chain
    {a b xR yR xP yP xQ yQ : ℚ}
    (hRcurve : yR ^ 2 = xR ^ 3 + a * xR ^ 2 + b * xR)
    (hPcurve : yP ^ 2 = xP ^ 3 + a * xP ^ 2 + b * xP)
    (hQcurve : yQ ^ 2 = xQ ^ 3 + a * xQ ^ 2 + b * xQ)
    (hRP : xP * (2 * yR) ^ 2 = (xR ^ 2 - b) ^ 2)
    (hPQ : xQ * (2 * yP) ^ 2 = (xP ^ 2 - b) ^ 2)
    (hQT : (xQ ^ 2 - b) ^ 2 = 0)
    (hxR : xR ≠ 0) (hxP : xP ≠ 0) (hxQ : xQ ≠ 0)
    (hyR : yR ≠ 0) (hyP : yP ≠ 0)
    (hxPQ : xP ≠ xQ) :
    False := by
  have hb : b = xQ ^ 2 := by
    nlinarith [sq_nonneg (xQ ^ 2 - b)]
  have hf :
      ((xR ^ 2 - b) / (2 * yR)) ^ 2 = xP :=
    quotient_square_of_duplication hyR hRP
  have hg :
      ((xP ^ 2 - b) / (2 * yP)) ^ 2 = xQ :=
    quotient_square_of_duplication hyP hPQ
  exact no_normalized_coordinate_duplication_chain_aux
    hRcurve hPcurve hQcurve hRP hPQ hb hf hg
    hxR hxP hxQ hxPQ

private lemma normalized_point_eq_origin_of_x_eq_zero
    {a b x y : ℚ}
    (h : (normalizedCurve a b).toAffine.Nonsingular x y)
    (h00 : (normalizedCurve a b).toAffine.Nonsingular 0 0)
    (hx : x = 0) :
    WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some 0 0 h00 := by
  have hcurve := normalized_curve_equation h
  have hy : y = 0 := by
    rw [hx] at hcurve
    norm_num at hcurve
    nlinarith [sq_nonneg y]
  exact WeierstrassCurve.Affine.Point.some_eq_some
    (normalizedCurve a b) hx hy

private lemma normalized_origin_double_eq_zero
    {a b : ℚ} [_hEll : (normalizedCurve a b).IsElliptic]
    (h00 : (normalizedCurve a b).toAffine.Nonsingular 0 0) :
    (2 : ℕ) •
        WeierstrassCurve.Affine.Point.some 0 0 h00 = 0 := by
  rw [two_nsmul,
    WeierstrassCurve.Affine.Point.add_self_of_Y_eq]
  simp [normalizedCurve, WeierstrassCurve.Affine.negY]

theorem normalizedCurve_no_order_sixteen
    (a b : ℚ) [hEll : (normalizedCurve a b).IsElliptic]
    (h00 : (normalizedCurve a b).toAffine.Nonsingular 0 0)
    (R : (normalizedCurve a b).toAffine.Point)
    (hRorder : addOrderOf R = 16)
    (hlast :
      (8 : ℕ) • R =
        WeierstrassCurve.Affine.Point.some 0 0 h00) :
    False := by
  let W := normalizedCurve a b
  let T : W.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00
  let P : W.toAffine.Point := (2 : ℕ) • R
  let Q : W.toAffine.Point := (2 : ℕ) • P
  have hPorder : addOrderOf P = 8 := by
    dsimp [P]
    rw [addOrderOf_nsmul' R (by norm_num), hRorder]
    norm_num
  have hQorder : addOrderOf Q = 4 := by
    dsimp [Q]
    rw [addOrderOf_nsmul' P (by norm_num), hPorder]
    norm_num
  have hR0 : R ≠ 0 := by
    intro hR0
    rw [hR0, addOrderOf_zero] at hRorder
    norm_num at hRorder
  have hP0 : P ≠ 0 := by
    intro hP0
    rw [hP0, addOrderOf_zero] at hPorder
    norm_num at hPorder
  have hQ0 : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, addOrderOf_zero] at hQorder
    norm_num at hQorder
  have hPQne : P ≠ Q := by
    intro hPQ
    rw [hPQ, hQorder] at hPorder
    norm_num at hPorder
  have hQTpoint : (2 : ℕ) • Q = T := by
    dsimp [Q, P, T]
    calc
      (2 : ℕ) • ((2 : ℕ) • ((2 : ℕ) • R)) =
          (8 : ℕ) • R := by abel
      _ = WeierstrassCurve.Affine.Point.some 0 0 h00 := hlast
  have hTdouble : (2 : ℕ) • T = 0 := by
    dsimp [T, W]
    exact normalized_origin_double_eq_zero h00
  obtain ⟨xR, yR, hRns, hRxy⟩ :
      ∃ (x y : ℚ) (h : W.toAffine.Nonsingular x y),
        R = WeierstrassCurve.Affine.Point.some x y h := by
    cases hcase : R with
    | zero => exact (hR0 hcase).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  obtain ⟨xP, yP, hPns, hPxy⟩ :
      ∃ (x y : ℚ) (h : W.toAffine.Nonsingular x y),
        P = WeierstrassCurve.Affine.Point.some x y h := by
    cases hcase : P with
    | zero => exact (hP0 hcase).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  obtain ⟨xQ, yQ, hQns, hQxy⟩ :
      ∃ (x y : ℚ) (h : W.toAffine.Nonsingular x y),
        Q = WeierstrassCurve.Affine.Point.some x y h := by
    cases hcase : Q with
    | zero => exact (hQ0 hcase).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hRPpoint :
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some xR yR hRns =
        WeierstrassCurve.Affine.Point.some xP yP hPns := by
    have hdef : (2 : ℕ) • R = P := rfl
    simpa only [hRxy, hPxy] using hdef
  have hPQpoint :
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some xP yP hPns =
        WeierstrassCurve.Affine.Point.some xQ yQ hQns := by
    have hdef : (2 : ℕ) • P = Q := rfl
    simpa only [hPxy, hQxy] using hdef
  have hQTcoord :
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some xQ yQ hQns =
        WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    simpa only [hQxy, T] using hQTpoint
  have hxR : xR ≠ 0 := by
    intro hxR
    have hsome :=
      normalized_point_eq_origin_of_x_eq_zero hRns h00 hxR
    have hRT : R = T := by
      dsimp [T]
      rw [hRxy]
      exact hsome
    apply hP0
    dsimp [P]
    rw [hRT, hTdouble]
  have hxP : xP ≠ 0 := by
    intro hxP
    have hsome :=
      normalized_point_eq_origin_of_x_eq_zero hPns h00 hxP
    have hPT : P = T := by
      dsimp [T]
      rw [hPxy]
      exact hsome
    apply hQ0
    dsimp [Q]
    rw [hPT, hTdouble]
  have hxQ : xQ ≠ 0 := by
    intro hxQ
    have hsome :=
      normalized_point_eq_origin_of_x_eq_zero hQns h00 hxQ
    have hQT : Q = T := by
      dsimp [T]
      rw [hQxy]
      exact hsome
    have hbad := hQTpoint
    rw [hQT, hTdouble] at hbad
    exact WeierstrassCurve.Affine.Point.some_ne_zero h00 hbad.symm
  have hyR : yR ≠ 0 := by
    intro hyR
    have hvertical : yR = W.toAffine.negY xR yR := by
      simp [W, normalizedCurve, WeierstrassCurve.Affine.negY, hyR]
    have hzero :
        (2 : ℕ) •
            WeierstrassCurve.Affine.Point.some xR yR hRns = 0 := by
      rw [two_nsmul,
        WeierstrassCurve.Affine.Point.add_self_of_Y_eq hvertical]
    rw [hRPpoint] at hzero
    exact WeierstrassCurve.Affine.Point.some_ne_zero hPns hzero
  have hyP : yP ≠ 0 := by
    intro hyP
    have hvertical : yP = W.toAffine.negY xP yP := by
      simp [W, normalizedCurve, WeierstrassCurve.Affine.negY, hyP]
    have hzero :
        (2 : ℕ) •
            WeierstrassCurve.Affine.Point.some xP yP hPns = 0 := by
      rw [two_nsmul,
        WeierstrassCurve.Affine.Point.add_self_of_Y_eq hvertical]
    rw [hPQpoint] at hzero
    exact WeierstrassCurve.Affine.Point.some_ne_zero hQns hzero
  have hxPQ : xP ≠ xQ := by
    intro hxPQ
    rcases WeierstrassCurve.Affine.Y_eq_of_X_eq
        hPns.1 hQns.1 hxPQ with hy | hy
    · apply hPQne
      rw [hPxy, hQxy]
      exact WeierstrassCurve.Affine.Point.some_eq_some W hxPQ hy
    · have hPnegQ : P = -Q := by
        rw [hPxy, hQxy,
          WeierstrassCurve.Affine.Point.neg_some]
        exact WeierstrassCurve.Affine.Point.some_eq_some W hxPQ hy
      rw [hPnegQ, addOrderOf_neg, hQorder] at hPorder
      norm_num at hPorder
  have hRcurve := normalized_curve_equation hRns
  have hPcurve := normalized_curve_equation hPns
  have hQcurve := normalized_curve_equation hQns
  have hRP :=
    normalized_duplication_identity_of_double hRns hPns hRPpoint
  have hPQ :=
    normalized_duplication_identity_of_double hPns hQns hPQpoint
  have hQT :
      (xQ ^ 2 - b) ^ 2 = 0 := by
    have h :=
      normalized_duplication_identity_of_double hQns h00 hQTcoord
    simpa only [zero_mul] using h.symm
  exact no_normalized_coordinate_duplication_chain
    hRcurve hPcurve hQcurve hRP hPQ hQT
    hxR hxP hxQ hyR hyP hxPQ

theorem no_rational_point_of_order_sixteen
    (E : WeierstrassCurve ℚ) [hEll : E.IsElliptic]
    (R : E.toAffine.Point) (hRorder : addOrderOf R = 16) :
    False := by
  let T : E.toAffine.Point := (8 : ℕ) • R
  have hTorder : addOrderOf T = 2 := by
    dsimp [T]
    rw [addOrderOf_nsmul' R (by norm_num), hRorder]
    norm_num
  have hT0 : T ≠ 0 := by
    intro hT0
    rw [hT0, addOrderOf_zero] at hTorder
    norm_num at hTorder
  have hTdouble : (2 : ℕ) • T = 0 := by
    rw [← hTorder]
    exact addOrderOf_nsmul_eq_zero T
  obtain ⟨θ, yT, hTns, hTxy⟩ :
      ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
        T = WeierstrassCurve.Affine.Point.some x y h := by
    cases hcase : T with
    | zero => exact (hT0 hcase).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hvertical : yT = E.toAffine.negY θ yT := by
    by_contra hne
    have hnonzero :
        WeierstrassCurve.Affine.Point.some θ yT hTns +
            WeierstrassCurve.Affine.Point.some θ yT hTns ≠ 0 := by
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne]
      exact WeierstrassCurve.Affine.Point.some_ne_zero _
    apply hnonzero
    rw [← two_nsmul, ← hTxy]
    exact hTdouble
  have hvertical' : E.a₃ + θ * E.a₁ + 2 * yT = 0 := by
    rw [WeierstrassCurve.Affine.negY] at hvertical
    linear_combination hvertical
  set C : WeierstrassCurve.VariableChange ℚ :=
    ⟨1, θ, -E.a₁ / 2, yT⟩ with hC
  let W : WeierstrassCurve ℚ := C • E
  have hWa₁ : W.a₁ = 0 := by
    dsimp [W]
    rw [WeierstrassCurve.variableChange_a₁, hC]
    simp
    ring
  have hWa₃ : W.a₃ = 0 := by
    dsimp [W]
    rw [WeierstrassCurve.variableChange_a₃, hC]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination hvertical'
  have hWa₆ : W.a₆ = 0 := by
    have heq := hTns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    dsimp [W]
    rw [WeierstrassCurve.variableChange_a₆, hC]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -heq
  have h00 : W.toAffine.Nonsingular 0 0 := by
    apply W.toAffine.equation_iff_nonsingular.mp
    rw [WeierstrassCurve.Affine.equation_zero]
    exact hWa₆
  let e : W.toAffine.Point ≃+ E.toAffine.Point :=
    WeierstrassCurve.Affine.Point.equivVariableChange_noE E C
  have hmapOrigin :
      e (WeierstrassCurve.Affine.Point.some 0 0 h00) = T := by
    dsimp [e]
    rw [WeierstrassCurve.Affine.Point.equivVariableChange_noE_some, hTxy]
    exact WeierstrassCurve.Affine.Point.some_eq_some E
      (by simp [hC]) (by simp [hC])
  let R₀ : W.toAffine.Point := e.symm R
  have hR₀order : addOrderOf R₀ = 16 := by
    dsimp [R₀]
    rw [AddEquiv.addOrderOf_eq]
    exact hRorder
  have hlast₀ :
      (8 : ℕ) • R₀ =
        WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    apply e.injective
    calc
      e ((8 : ℕ) • R₀) = (8 : ℕ) • R := by simp [R₀]
      _ = T := rfl
      _ = e (WeierstrassCurve.Affine.Point.some 0 0 h00) :=
        hmapOrigin.symm
  let a : ℚ := W.a₂
  let b : ℚ := W.a₄
  have hWnorm : W = normalizedCurve a b := by
    ext <;> simp [normalizedCurve, a, b, hWa₁, hWa₃, hWa₆]
  let eNorm :
      W.toAffine.Point ≃+
        (normalizedCurve a b).toAffine.Point :=
    WeierstrassCurve.Affine.Point.equivOfEq hWnorm
  let S : (normalizedCurve a b).toAffine.Point := eNorm R₀
  let h00Norm :
      (normalizedCurve a b).toAffine.Nonsingular 0 0 :=
    hWnorm ▸ h00
  letI : (normalizedCurve a b).IsElliptic :=
    hWnorm ▸ (inferInstance : W.IsElliptic)
  have hSorder : addOrderOf S = 16 := by
    dsimp [S]
    rw [AddEquiv.addOrderOf_eq]
    exact hR₀order
  have hlastS :
      (8 : ℕ) • S =
        WeierstrassCurve.Affine.Point.some 0 0 h00Norm := by
    calc
      (8 : ℕ) • S = eNorm ((8 : ℕ) • R₀) := by
        rw [map_nsmul]
      _ = eNorm (WeierstrassCurve.Affine.Point.some 0 0 h00) := by
        rw [hlast₀]
      _ = WeierstrassCurve.Affine.Point.some 0 0 h00Norm := by
        dsimp [eNorm, h00Norm]
        rw [WeierstrassCurve.Affine.Point.equivOfEq_some]
  exact normalizedCurve_no_order_sixteen
    a b h00Norm S hSorder hlastS

theorem point_addOrderOf_ne_sixteen
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (R : E.toAffine.Point) :
    addOrderOf R ≠ 16 :=
  no_rational_point_of_order_sixteen E R

theorem rationalPoint_addOrderOf_ne_sixteen
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (R : (E⁄ℚ).Point) :
    addOrderOf R ≠ 16 := by
  haveI : (E⁄ℚ).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ ℚ)).IsElliptic
  exact point_addOrderOf_ne_sixteen (E⁄ℚ) R

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderSixteenReduction === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.TateBase === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. For the normal forms we
   retain the secant step and the multiples through four.
-/

/- MazurTorsion/EllipticCurve/VariableChange.lean -/
/-
Copyright (c) 2026 Kevin Buzzard, Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Claude, Vasily Ilin
-/


/- MazurTorsion/Kubert/TateNormalForm.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open scoped WeierstrassCurve.Affine

namespace X35.Kubert

def tateNormalCurve (b c : ℚ) : WeierstrassCurve ℚ :=
  ⟨1 - c, -b, -b, 0, 0⟩

@[simp] lemma tateNormalCurve_a₁ (b c : ℚ) : (tateNormalCurve b c).a₁ = 1 - c := rfl
@[simp] lemma tateNormalCurve_a₂ (b c : ℚ) : (tateNormalCurve b c).a₂ = -b := rfl
@[simp] lemma tateNormalCurve_a₃ (b c : ℚ) : (tateNormalCurve b c).a₃ = -b := rfl
@[simp] lemma tateNormalCurve_a₄ (b c : ℚ) : (tateNormalCurve b c).a₄ = 0 := rfl
@[simp] lemma tateNormalCurve_a₆ (b c : ℚ) : (tateNormalCurve b c).a₆ = 0 := rfl

lemma tateNormalCurve_nonsingular_origin (b c : ℚ) (hb : b ≠ 0) :
    (tateNormalCurve b c).toAffine.Nonsingular 0 0 := by
  apply WeierstrassCurve.Affine.nonsingular_zero.mpr
  refine ⟨rfl, Or.inl ?_⟩
  simpa [tateNormalCurve] using neg_ne_zero.mpr hb

lemma three_nsmul_origin_eq_zero
    (W : WeierstrassCurve ℚ) (ha₂ : W.a₂ = 0) (ha₄ : W.a₄ = 0)
    (ha₃ : W.a₃ ≠ 0) (h00 : W.toAffine.Nonsingular 0 0) :
    WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 = 0 := by
  have hvertical : (0 : ℚ) ≠ W.toAffine.negY 0 0 := by
    simp only [WeierstrassCurve.Affine.negY]
    intro h
    apply ha₃
    linarith
  have hslope : W.toAffine.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hvertical]
    simp only [WeierstrassCurve.Affine.negY, ha₂, ha₄]
    ring_nf
  have hdouble :
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        -WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hvertical]
    congr 1
    refine WeierstrassCurve.Affine.Point.some_eq_some W ?_ ?_
    · simp only [WeierstrassCurve.Affine.addX, hslope, ha₂]
      ring
    · simp only [WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, hslope, ha₂]
      ring
  rw [hdouble, neg_add_cancel]

theorem exists_tateNormalCurve_scaled
    (W : WeierstrassCurve ℚ)
    (P : W.toAffine.Point) (hP2 : P + P ≠ 0) (hP3 : P + P + P ≠ 0) :
    ∃ (b c u : ℚ) (_ : u ≠ 0) (_ : b ≠ 0)
      (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
      (e : W.toAffine.Point ≃+ (tateNormalCurve b c).toAffine.Point),
      e P = WeierstrassCurve.Affine.Point.some 0 0 h00 ∧
        u ^ 12 * W.Δ = (tateNormalCurve b c).Δ ∧
        u ^ 4 * W.c₄ = (tateNormalCurve b c).c₄ ∧
        u ^ 6 * W.c₆ = (tateNormalCurve b c).c₆ := by
  obtain ⟨X, Y, hns, hPxy⟩ :
      ∃ (X Y : ℚ) (h : W.toAffine.Nonsingular X Y),
        P = WeierstrassCurve.Affine.Point.some X Y h := by
    rcases hcase : P with _ | ⟨X, Y, h⟩
    · exfalso
      apply hP2
      rw [hcase]
      simp [← WeierstrassCurve.Affine.Point.zero_def]
    · exact ⟨X, Y, h, rfl⟩
  have hnotvertical : Y ≠ W.toAffine.negY X Y := fun h =>
    hP2 (by
      rw [hPxy]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq h)
  have htangentDenom : W.a₃ + X * W.a₁ + 2 * Y ≠ 0 := by
    intro h
    apply hnotvertical
    rw [WeierstrassCurve.Affine.negY]
    linarith
  set s : ℚ :=
    (W.a₄ + 2 * X * W.a₂ - Y * W.a₁ + 3 * X ^ 2) /
      (W.a₃ + X * W.a₁ + 2 * Y) with hs
  set C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, X, s, Y⟩ with hC₁
  have hC₁a₃ : (C₁ • W).a₃ = W.a₃ + X * W.a₁ + 2 * Y := by
    rw [WeierstrassCurve.variableChange_a₃, hC₁]
    simp
  have hC₁a₄ : (C₁ • W).a₄ = 0 := by
    rw [WeierstrassCurve.variableChange_a₄, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    rw [hs]
    field_simp
    ring
  have hC₁a₆ : (C₁ • W).a₆ = 0 := by
    have heq := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    rw [WeierstrassCurve.variableChange_a₆, hC₁]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -heq
  have h00₁ : (C₁ • W).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr
      ⟨hC₁a₆, Or.inl (by rw [hC₁a₃]; exact htangentDenom)⟩
  have hmap₁ :
      WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁
          (WeierstrassCurve.Affine.Point.some 0 0 h00₁) = P := by
    rw [WeierstrassCurve.Affine.Point.equivVariableChange_noE_some, hPxy]
    exact WeierstrassCurve.Affine.Point.some_eq_some W
      (by simp [hC₁]) (by simp [hC₁])
  have hC₁a₂ : (C₁ • W).a₂ ≠ 0 := by
    intro hzero
    apply hP3
    have htriple :
        WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
            WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
            WeierstrassCurve.Affine.Point.some 0 0 h00₁ = 0 :=
      three_nsmul_origin_eq_zero (C₁ • W) hzero hC₁a₄
        (by rw [hC₁a₃]; exact htangentDenom) h00₁
    have himage :=
      congrArg (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁) htriple
    rwa [map_add, map_add, map_zero, hmap₁] at himage
  set scale : ℚˣ :=
    Units.mk0 ((C₁ • W).a₃ / (C₁ • W).a₂)
      (div_ne_zero (by rw [hC₁a₃]; exact htangentDenom) hC₁a₂)
  set C₂ : WeierstrassCurve.VariableChange ℚ := ⟨scale, 0, 0, 0⟩ with hC₂
  have hscale : (scale : ℚ) = (C₁ • W).a₃ / (C₁ • W).a₂ := rfl
  have hscale0 : (scale : ℚ) ≠ 0 := scale.ne_zero
  set b : ℚ := -(C₂ • (C₁ • W)).a₂ with hb
  set c : ℚ := 1 - (C₂ • (C₁ • W)).a₁ with hc
  have hC₂a₄ : (C₂ • (C₁ • W)).a₄ = 0 := by
    rw [WeierstrassCurve.variableChange_a₄, hC₂]
    simp [hC₁a₄]
  have hC₂a₆ : (C₂ • (C₁ • W)).a₆ = 0 := by
    rw [WeierstrassCurve.variableChange_a₆, hC₂]
    simp [hC₁a₆]
  have hC₂a₂a₃ : (C₂ • (C₁ • W)).a₃ = (C₂ • (C₁ • W)).a₂ := by
    rw [WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₂, hC₂]
    simp only [Units.val_inv_eq_inv_val]
    field_simp [hscale]
    rw [hscale]
    field_simp
    ring
  have hC₂a₂ :
      (C₂ • (C₁ • W)).a₂ = ((scale : ℚ))⁻¹ ^ 2 * (C₁ • W).a₂ := by
    rw [WeierstrassCurve.variableChange_a₂, hC₂]
    simp
  have hC₂a₂ne : (C₂ • (C₁ • W)).a₂ ≠ 0 := by
    rw [hC₂a₂]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hscale0)) hC₁a₂
  have hb0 : b ≠ 0 := by
    rw [hb, neg_ne_zero]
    exact hC₂a₂ne
  have hcurve :
      C₂ • (C₁ • W) = tateNormalCurve b c := by
    ext <;> simp [tateNormalCurve, hb, hc, hC₂a₄, hC₂a₆, hC₂a₂a₃]
  have h00₂ : (C₂ • (C₁ • W)).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr
      ⟨hC₂a₆, Or.inl (by rw [hC₂a₂a₃]; exact hC₂a₂ne)⟩
  have hdisc :
      ((scale : ℚ))⁻¹ ^ 12 * W.Δ = (C₂ • (C₁ • W)).Δ := by
    rw [WeierstrassCurve.variableChange_Δ,
      WeierstrassCurve.variableChange_Δ, hC₁, hC₂]
    simp
  refine ⟨b, c, ((scale : ℚ))⁻¹, inv_ne_zero hscale0, hb0,
    hcurve ▸ h00₂,
    (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm.trans
      ((WeierstrassCurve.Affine.Point.equivVariableChange_noE (C₁ • W) C₂).symm.trans
        (WeierstrassCurve.Affine.Point.equivOfEq hcurve)), ?_, ?_, ?_, ?_⟩
  · have hfirst :
        (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm P =
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
      rw [← hmap₁]
      exact (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm_apply_apply _
    have hsecond :
        WeierstrassCurve.Affine.Point.equivVariableChange_noE (C₁ • W) C₂
            (WeierstrassCurve.Affine.Point.some 0 0 h00₂) =
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
      rw [WeierstrassCurve.Affine.Point.equivVariableChange_noE_some]
      exact WeierstrassCurve.Affine.Point.some_eq_some _
        (by simp [hC₂]) (by simp [hC₂])
    simp only [AddEquiv.trans_apply, hfirst, ← hsecond,
      AddEquiv.symm_apply_apply, WeierstrassCurve.Affine.Point.equivOfEq_some]
  · rw [hdisc, hcurve]
  · have hc₄ :
        ((scale : ℚ))⁻¹ ^ 4 * W.c₄ = (C₂ • (C₁ • W)).c₄ := by
      rw [WeierstrassCurve.variableChange_c₄,
        WeierstrassCurve.variableChange_c₄, hC₁, hC₂]
      simp
    rw [hc₄, hcurve]
  · have hc₆ :
        ((scale : ℚ))⁻¹ ^ 6 * W.c₆ = (C₂ • (C₁ • W)).c₆ := by
      rw [WeierstrassCurve.variableChange_c₆,
        WeierstrassCurve.variableChange_c₆, hC₁, hC₂]
      simp
    rw [hc₆, hcurve]

theorem two_mul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₂ : (tateNormalCurve b c).toAffine.Nonsingular b (b * c),
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some b (b * c) h₂ := by
  let W := tateNormalCurve b c
  have hneg : W.toAffine.negY 0 0 = b := by
    simp [W, tateNormalCurve, WeierstrassCurve.Affine.negY]
  have hnotvertical : (0 : ℚ) ≠ W.toAffine.negY 0 0 := by
    rw [hneg]
    exact fun h => hb h.symm
  have hslope : W.toAffine.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hnotvertical]
    simp [W, tateNormalCurve]
  have hx :
      W.toAffine.addX 0 0 (W.toAffine.slope 0 0 0 0) = b := by
    rw [hslope]
    simp [W, tateNormalCurve]
  have hy :
      W.toAffine.addY 0 0 0 (W.toAffine.slope 0 0 0 0) = b * c := by
    rw [hslope]
    simp [W, tateNormalCurve, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY]
    ring
  have h₂ : W.toAffine.Nonsingular b (b * c) := by
    have h :=
      WeierstrassCurve.Affine.nonsingular_add h00 h00
        (fun hxy => hnotvertical hxy.right)
    rwa [hx, hy] at h
  refine ⟨h₂, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hnotvertical]
  exact WeierstrassCurve.Affine.Point.some_eq_some W hx hy

theorem three_mul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₃ : (tateNormalCurve b c).toAffine.Nonsingular c (b - c),
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
            WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some c (b - c) h₃ := by
  let W := tateNormalCurve b c
  obtain ⟨h₂, hdouble⟩ := two_mul_origin_coordinates b c hb h00
  have hslope : W.toAffine.slope b 0 (b * c) 0 = c := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hb]
    field_simp
    ring
  have hx :
      W.toAffine.addX b 0 (W.toAffine.slope b 0 (b * c) 0) = c := by
    rw [hslope]
    simp [W, tateNormalCurve]
    ring
  have hy :
      W.toAffine.addY b 0 (b * c) (W.toAffine.slope b 0 (b * c) 0) =
        b - c := by
    rw [hslope]
    simp [W, tateNormalCurve, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY]
    ring
  have h₃ : W.toAffine.Nonsingular c (b - c) := by
    have h :=
      WeierstrassCurve.Affine.nonsingular_add h₂ h00
        (fun hxy => hb hxy.left)
    rwa [hx, hy] at h
  refine ⟨h₃, ?_⟩
  rw [hdouble]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hb]
  exact WeierstrassCurve.Affine.Point.some_eq_some W hx hy

theorem two_nsmul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₂ : (tateNormalCurve b c).toAffine.Nonsingular b (b * c),
      (2 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some b (b * c) h₂ := by
  simpa [two_nsmul] using two_mul_origin_coordinates b c hb h00

theorem three_nsmul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₃ : (tateNormalCurve b c).toAffine.Nonsingular c (b - c),
      (3 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some c (b - c) h₃ := by
  obtain ⟨h₃, htriple⟩ := three_mul_origin_coordinates b c hb h00
  refine ⟨h₃, ?_⟩
  rw [show (3 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
  exact htriple

theorem four_mul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₄ : (tateNormalCurve b c).toAffine.Nonsingular
        (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3),
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
              WeierstrassCurve.Affine.Point.some 0 0 h00 +
            WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some
          (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) h₄ := by
  let W := tateNormalCurve b c
  obtain ⟨h₃, htriple⟩ := three_mul_origin_coordinates b c hb h00
  have hslope : W.toAffine.slope c 0 (b - c) 0 = (b - c) / c := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hc]
    ring
  have hx :
      W.toAffine.addX c 0 (W.toAffine.slope c 0 (b - c) 0) =
        b * (b - c) / c ^ 2 := by
    rw [hslope]
    simp [W, tateNormalCurve]
    field_simp [hc]
    ring
  have hy :
      W.toAffine.addY c 0 (b - c) (W.toAffine.slope c 0 (b - c) 0) =
        b ^ 2 * (c ^ 2 + c - b) / c ^ 3 := by
    rw [hslope]
    simp [W, tateNormalCurve, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY]
    field_simp [hc]
    ring
  have h₄ : W.toAffine.Nonsingular
      (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) := by
    have h :=
      WeierstrassCurve.Affine.nonsingular_add h₃ h00
        (fun hxy => hc hxy.left)
    rwa [hx, hy] at h
  refine ⟨h₄, ?_⟩
  rw [htriple]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hc]
  exact WeierstrassCurve.Affine.Point.some_eq_some W hx hy

end X35.Kubert

/- MazurTorsion/Kubert/TateNormalFormMultiples.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open scoped WeierstrassCurve.Affine

namespace X35.Kubert

def tateNextX (b c x y : ℚ) : ℚ :=
  (y / x) ^ 2 + (1 - c) * (y / x) + b - x

def tateNextY (b c x y : ℚ) : ℚ :=
  -((y / x) * (tateNextX b c x y - x) + y) -
      (1 - c) * tateNextX b c x y + b

theorem add_origin_coordinates
    (b c x y : ℚ) (hx : x ≠ 0)
    (hxy : (tateNormalCurve b c).toAffine.Nonsingular x y)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ hnext : (tateNormalCurve b c).toAffine.Nonsingular
        (tateNextX b c x y) (tateNextY b c x y),
      WeierstrassCurve.Affine.Point.some x y hxy +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some
          (tateNextX b c x y) (tateNextY b c x y) hnext := by
  let W := tateNormalCurve b c
  have hslope : W.toAffine.slope x 0 y 0 = y / x := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    ring
  have hxnext :
      W.toAffine.addX x 0 (W.toAffine.slope x 0 y 0) =
        tateNextX b c x y := by
    rw [hslope]
    simp [W, tateNormalCurve, tateNextX]
  have hynext :
      W.toAffine.addY x 0 y (W.toAffine.slope x 0 y 0) =
        tateNextY b c x y := by
    rw [hslope]
    simp [W, tateNormalCurve, tateNextX, tateNextY,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY]
  have hnext :
      W.toAffine.Nonsingular (tateNextX b c x y) (tateNextY b c x y) := by
    have h :=
      WeierstrassCurve.Affine.nonsingular_add hxy h00
        (fun hpair => hx hpair.left)
    rwa [hxnext, hynext] at h
  refine ⟨hnext, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  exact WeierstrassCurve.Affine.Point.some_eq_some W hxnext hynext

end X35.Kubert

/- MazurTorsion/Kubert/OrderSevenParametrization.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open scoped WeierstrassCurve.Affine

namespace X35.Kubert

theorem orderSeven_tate_relation
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (hP0 : (WeierstrassCurve.Affine.Point.some 0 0 h00 :
      (tateNormalCurve b c).toAffine.Point) ≠ 0)
    (h7 : (7 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 0 h00 :
      (tateNormalCurve b c).toAffine.Point) = 0) :
    c ≠ 0 ∧ b ^ 2 - b * c - c ^ 3 = 0 := by
  set P : (tateNormalCurve b c).toAffine.Point :=
    WeierstrassCurve.Affine.Point.some 0 0 h00 with hPdef
  obtain ⟨h₃, htriple⟩ := three_nsmul_origin_coordinates b c hb h00
  have hc : c ≠ 0 := by
    intro hc0
    subst hc0
    have h3eq : (3 : ℕ) • P = -P := by
      rw [htriple, hPdef, WeierstrassCurve.Affine.Point.neg_some]
      exact WeierstrassCurve.Affine.Point.some_eq_some _ rfl
        (by norm_num [WeierstrassCurve.Affine.negY, tateNormalCurve])
    have h4 : (4 : ℕ) • P = 0 := by
      have h4split : (4 : ℕ) • P = (3 : ℕ) • P + P := by abel
      rw [h4split, h3eq]
      abel
    apply hP0
    calc
      P = (2 : ℕ) • ((4 : ℕ) • P) - (7 : ℕ) • P := by abel
      _ = 0 := by rw [h4, h7]; simp
  refine ⟨hc, ?_⟩
  obtain ⟨h₄, hquad⟩ := four_mul_origin_coordinates b c hb hc h00
  have hfour : (4 : ℕ) • P = WeierstrassCurve.Affine.Point.some
      (b * (b - c) / c ^ 2) (b ^ 2 * (c ^ 2 + c - b) / c ^ 3) h₄ := by
    rw [hPdef, show (4 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
    exact hquad
  have hthree : (3 : ℕ) • P = WeierstrassCurve.Affine.Point.some
      c (b - c) h₃ := by
    rw [hPdef]
    exact (three_nsmul_origin_coordinates b c hb h00).choose_spec
  have hsum : (4 : ℕ) • P = -((3 : ℕ) • P) := by
    rw [← add_eq_zero_iff_eq_neg]
    calc
      (4 : ℕ) • P + (3 : ℕ) • P = (7 : ℕ) • P := by abel
      _ = 0 := h7
  rw [hfour, hthree, WeierstrassCurve.Affine.Point.neg_some] at hsum
  have hx :=
    (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsum |>.1
  have hcleared : b * (b - c) = c ^ 3 := by
    field_simp at hx
    linarith [hx]
  linarith [hcleared]

theorem orderSeven_parametrization
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0)
    (hrel : b ^ 2 - b * c - c ^ 3 = 0) :
    ∃ d : ℚ, d ≠ 0 ∧ d ≠ 1 ∧
      b = d ^ 3 - d ^ 2 ∧ c = d ^ 2 - d := by
  refine ⟨b / c, div_ne_zero hb hc, ?_, ?_, ?_⟩
  · intro h1
    have hbc : b = c := by
      field_simp at h1
      linarith [h1]
    rw [hbc] at hrel
    have : c ^ 2 * c = 0 := by linarith [hrel]
    exact hc (by
      rcases mul_eq_zero.mp this with h | h
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      · exact h)
  · field_simp
    linear_combination -hrel
  · field_simp
    linear_combination -hrel

theorem orderSeven_Δ (d : ℚ) :
    (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ =
      d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, tateNormalCurve]
  ring

theorem orderSeven_c₄ (d : ℚ) :
    (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ =
      (d ^ 2 - d + 1) *
        (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3 -
          10 * d ^ 2 + 5 * d + 1) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    tateNormalCurve]
  ring

end X35.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.TateBase === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.X37 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/OrderThirtyFiveQuotient.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.OrderThirtyFive

def optimalQuotientModel : WeierstrassCurve ℚ :=
  ⟨0, 1, 1, 9, 1⟩

def optimalQuotientModelIntegral : WeierstrassCurve ℤ :=
  ⟨0, 1, 1, 9, 1⟩

theorem optimalQuotientModelIntegral_discriminant :
    optimalQuotientModelIntegral.Δ = -42875 := by
  norm_num [optimalQuotientModelIntegral, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem map_optimalQuotientModelIntegral :
    (optimalQuotientModelIntegral.map (algebraMap ℤ ℚ)).toAffine =
      optimalQuotientModel.toAffine := by
  ext <;> simp [optimalQuotientModelIntegral, optimalQuotientModel]

instance optimalQuotientModel_isElliptic : optimalQuotientModel.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [optimalQuotientModel, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

def threeTorsionCurve : WeierstrassCurve ℚ :=
  ⟨4, 0, 7, 0, 0⟩

instance threeTorsionCurve_isElliptic : threeTorsionCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [threeTorsionCurve, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

def threeTorsionChange : WeierstrassCurve.VariableChange ℚ :=
  WeierstrassCurve.VariableChange.mk 1 1 2 3

theorem threeTorsionChange_smul :
    threeTorsionChange • optimalQuotientModel = threeTorsionCurve := by
  ext <;>
    norm_num [WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆,
      threeTorsionChange, optimalQuotientModel, threeTorsionCurve]

noncomputable def threeTorsionEquiv :
    threeTorsionCurve.toAffine.Point ≃+
      optimalQuotientModel.toAffine.Point :=
  (WeierstrassCurve.Affine.Point.equivOfEq
      threeTorsionChange_smul.symm).trans
    (WeierstrassCurve.Affine.Point.equivVariableChange_noE
      optimalQuotientModel threeTorsionChange)

private theorem threeTorsionOrigin_nonsingular :
    threeTorsionCurve.toAffine.Nonsingular 0 0 := by
  apply threeTorsionCurve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff,
    threeTorsionCurve]

def threeTorsionOrigin : threeTorsionCurve.toAffine.Point :=
  .some 0 0 threeTorsionOrigin_nonsingular

private theorem double_threeTorsionOrigin :
    (2 : ℕ) • threeTorsionOrigin = -threeTorsionOrigin := by
  simp only [two_nsmul, threeTorsionOrigin]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne]
  · rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    constructor
    · norm_num [WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope,
        WeierstrassCurve.Affine.negY, threeTorsionCurve]
    · norm_num [WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope,
        WeierstrassCurve.Affine.negY, threeTorsionCurve]
  · norm_num [WeierstrassCurve.Affine.negY, threeTorsionCurve]

private theorem three_nsmul_threeTorsionOrigin :
    (3 : ℕ) • threeTorsionOrigin = 0 := by
  calc
    (3 : ℕ) • threeTorsionOrigin =
        threeTorsionOrigin + (2 : ℕ) • threeTorsionOrigin := by abel
    _ = threeTorsionOrigin + -threeTorsionOrigin := by
      rw [double_threeTorsionOrigin]
    _ = 0 := add_neg_cancel _

theorem addOrderOf_threeTorsionOrigin :
    addOrderOf threeTorsionOrigin = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply addOrderOf_eq_prime three_nsmul_threeTorsionOrigin
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

def modelThreeTorsion : optimalQuotientModel.toAffine.Point :=
  .some 1 3 (by
    apply optimalQuotientModel.toAffine.equation_iff_nonsingular.mp
    norm_num [WeierstrassCurve.Affine.equation_iff,
      optimalQuotientModel])

theorem threeTorsionEquiv_origin :
    threeTorsionEquiv threeTorsionOrigin = modelThreeTorsion := by
  rw [threeTorsionEquiv]
  simp only [AddEquiv.trans_apply]
  rw [threeTorsionOrigin]
  rw [WeierstrassCurve.Affine.Point.equivOfEq_some]
  rw [WeierstrassCurve.Affine.Point.equivVariableChange_noE_some]
  apply WeierstrassCurve.Affine.Point.some_eq_some optimalQuotientModel
  · norm_num [threeTorsionChange]
  · norm_num [threeTorsionChange]

theorem addOrderOf_modelThreeTorsion :
    addOrderOf modelThreeTorsion = 3 := by
  rw [← threeTorsionEquiv_origin,
    AddEquiv.addOrderOf_eq threeTorsionEquiv]
  exact addOrderOf_threeTorsionOrigin

end MazurTorsion.OrderThirtyFive
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.X37 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloIndex === -/
section
namespace M25.Cyclo
open NumberField NumberField.InfinitePlace
noncomputable section

abbrev Quint := Oˣ ⧸ (powMonoidHom 5 : Oˣ →* Oˣ).range

private theorem ker_size :
    Nat.card (nsmulAddMonoidHom (α := Additive Oˣ) 5).ker = 5 := by
  let D := (nsmulAddMonoidHom (α := Additive Oˣ) 5).ker
  have hu : rootU^5 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact fifth
  let f : Fin 5 → D := fun n =>
    ⟨Additive.ofMul (rootU^n.val), show (rootU^n.val)^5 = 1 by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hu, one_pow]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro n m he
      have hv := congrArg (fun z : D => (z.1.toMul : O)) he
      change ((rootU^n.val : Oˣ) : O) = ((rootU^m.val : Oˣ) : O) at hv
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hv
      exact Fin.ext (pow_injOn_Iio_orderOf (x := ξ)
        (by rw [prim.eq_orderOf.symm];exact n.isLt)
        (by rw [prim.eq_orderOf.symm];exact m.isLt) hv)
    · intro z
      have hz : z.1.toMul ^ 5 = 1 := z.property
      have hp : (z.1.toMul : O)^5 = 1 := by simpa using congrArg (fun x : Oˣ => (x:O)) hz
      obtain ⟨i,hi,h⟩ := prim.eq_pow_of_pow_eq_one hp
      refine ⟨⟨i,hi⟩,Subtype.ext (Additive.toMul.injective (Units.ext ?_))⟩
      change ((rootU ^ i : Oˣ) : O) = (z.1.toMul : O)
      rw [Units.val_pow_eq_pow_val]
      exact h
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (Nat.card_fin _)

theorem quint_card : Nat.card Quint = 25 := by
  have hr : NumberField.Units.rank L = 1 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero L (by decide : 2 < 5),
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 5 L,
      Nat.totient_prime (by decide : Nat.Prime 5)]
  letI : Group.FG Oˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  have h := AddSubgroup.index_range_nsmul_of_fg (Additive Oˣ) (by decide : (5:ℕ) ≠ 0)
  rw [NumberField.Units.finrank_eq, hr, ker_size] at h
  change (nsmulAddMonoidHom (α := Additive Oˣ) 5).range.index = 25
  norm_num at h ⊢
  exact h

end
end M25.Cyclo
end

/- === END Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloIndex === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurThirteenRationalLocus.UnitIndex === -/
section
namespace X13
open NumberField Polynomial NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

private theorem sqker (L : Type*) [Field L] [NumberField L] :
    Nat.card (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker = 2 := by
  classical
  let D := (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker
  let f : Bool → D := fun b =>
    if b then ⟨Additive.ofMul (-1 : (𝓞 L)ˣ), show ((-1 : (𝓞 L)ˣ)^2) = 1 by simp⟩
    else ⟨0, by simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      have h' := congrArg (fun z : D => (z.1.toMul : 𝓞 L)) h
      cases b <;> cases c <;> norm_num [f] at *
    · intro z
      have hz : z.1.toMul ^ 2 = 1 := z.property
      have hsq : (z.1.toMul : 𝓞 L)^2 = 1 := by
        simpa using congrArg (fun x : (𝓞 L)ˣ => (x : 𝓞 L)) hz
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact ⟨false, Subtype.ext (Additive.toMul.injective (Units.ext h.symm))⟩
      · exact ⟨true, Subtype.ext (Additive.toMul.injective (Units.ext h.symm))⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (by simp)

theorem sqIndex (hm : minpoly ℚ (θ : K) = F) (hd : Module.finrank ℚ K = 6) :
    Nat.card (Units.modPow (𝓞 K) 2) = 8 := by
  have hr : NumberField.Units.rank K = 2 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
      noReal hm, threeComplex hm hd]
  letI : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  have h := AddSubgroup.index_range_nsmul_of_fg
    (Additive (𝓞 K)ˣ) (by decide : (2:ℕ) ≠ 0)
  rw [NumberField.Units.finrank_eq, hr, sqker K] at h
  change (nsmulAddMonoidHom (α := Additive (𝓞 K)ˣ) 2).range.index = 8
  norm_num at h ⊢
  exact h

end X13
end

/- === END Conjectures.CenterManuscripts.MazurThirteenRationalLocus.UnitIndex === -/
