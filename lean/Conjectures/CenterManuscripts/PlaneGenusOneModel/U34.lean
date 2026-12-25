import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.IntegralReduction
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloCoeffs
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U20
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U31
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U32

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB05.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.XOneFourteenDescent === -/
section
namespace MazurTorsion.XOneFourteen

def curve : WeierstrassCurve ℚ :=
  ⟨0, -11, 0, 32, 0⟩

def dualCurve : WeierstrassCurve ℚ :=
  ⟨0, 22, 0, -7, 0⟩

private instance curve_isElliptic : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private instance dualCurve_isElliptic : dualCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [dualCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private abbrev redTwo : ZMod 16 →+* ZMod 2 :=
  ZMod.castHom (by norm_num : 2 ∣ 16) (ZMod 2)

private lemma neg_one_mod_sixteen_obstruction :
    ∀ m n w : ZMod 16,
      (redTwo m ≠ 0 ∨ redTwo n ≠ 0) →
        w ^ 2 ≠ -m ^ 4 + 22 * m ^ 2 * n ^ 2 + 7 * n ^ 4 := by
  decide

private lemma seven_mod_sixteen_obstruction :
    ∀ m n w : ZMod 16,
      (redTwo m ≠ 0 ∨ redTwo n ≠ 0) →
        w ^ 2 ≠ 7 * m ^ 4 + 22 * m ^ 2 * n ^ 2 - n ^ 4 := by
  decide

private lemma primitive_not_both_even
    {m n : ℤ} (hcoprime : IsCoprime m n) :
    redTwo (m : ZMod 16) ≠ 0 ∨ redTwo (n : ZMod 16) ≠ 0 := by
  by_contra hboth
  simp only [not_or, not_not] at hboth
  have hmeven : Even m := by
    rw [← ZMod.intCast_eq_zero_iff_even]
    simpa [redTwo] using hboth.1
  have hneven : Even n := by
    rw [← ZMod.intCast_eq_zero_iff_even]
    simpa [redTwo] using hboth.2
  have hunit : IsUnit (2 : ℤ) :=
    hcoprime.isUnit_of_dvd'
      (even_iff_two_dvd.mp hmeven) (even_iff_two_dvd.mp hneven)
  norm_num [Int.isUnit_iff] at hunit

theorem no_dual_neg_one_class
    (m n w : ℤ) (hcoprime : IsCoprime m n) :
    w ^ 2 ≠ -m ^ 4 + 22 * m ^ 2 * n ^ 2 + 7 * n ^ 4 := by
  intro h
  apply neg_one_mod_sixteen_obstruction
    (m : ZMod 16) (n : ZMod 16) (w : ZMod 16)
    (primitive_not_both_even hcoprime)
  simpa using congrArg (fun z : ℤ ↦ (z : ZMod 16)) h

theorem no_dual_seven_class
    (m n w : ℤ) (hcoprime : IsCoprime m n) :
    w ^ 2 ≠ 7 * m ^ 4 + 22 * m ^ 2 * n ^ 2 - n ^ 4 := by
  intro h
  apply seven_mod_sixteen_obstruction
    (m : ZMod 16) (n : ZMod 16) (w : ZMod 16)
    (primitive_not_both_even hcoprime)
  simpa using congrArg (fun z : ℤ ↦ (z : ZMod 16)) h

theorem no_dual_neg_one_class_rat (z q : ℚ) :
    q ^ 2 ≠ -z ^ 4 + 22 * z ^ 2 + 7 := by
  intro h
  let m : ℤ := z.num
  let n : ℤ := z.den
  have hn : (n : ℚ) ≠ 0 := by
    dsimp [n]
    exact_mod_cast z.den_ne_zero
  have hz : z = (m : ℚ) / n :=
    z.num_div_den.symm
  have hscaled :
      (q * n ^ 2) ^ 2 =
        (((-m ^ 4 + 22 * m ^ 2 * n ^ 2 + 7 * n ^ 4 : ℤ) : ℚ)) := by
    rw [hz] at h
    field_simp [hn] at h
    calc
      (q * n ^ 2) ^ 2 = q ^ 2 * n ^ 4 := by ring
      _ = -(m : ℚ) ^ 4 + 22 * (m : ℚ) ^ 2 * n ^ 2 +
          7 * n ^ 4 := by nlinarith [h]
      _ = (((-m ^ 4 + 22 * m ^ 2 * n ^ 2 + 7 * n ^ 4 : ℤ) : ℚ)) := by
        push_cast
        ring
  have hsquare :
      IsSquare
        (((-m ^ 4 + 22 * m ^ 2 * n ^ 2 + 7 * n ^ 4 : ℤ) : ℚ)) :=
    ⟨q * n ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨w, hw⟩ := Rat.isSquare_intCast_iff.mp hsquare
  exact no_dual_neg_one_class m n w
    (by simpa [m, n] using Rat.isCoprime_num_den z)
    (by simpa [pow_two] using hw.symm)

theorem no_dual_seven_class_rat (z q : ℚ) :
    q ^ 2 ≠ 7 * z ^ 4 + 22 * z ^ 2 - 1 := by
  intro h
  let m : ℤ := z.num
  let n : ℤ := z.den
  have hn : (n : ℚ) ≠ 0 := by
    dsimp [n]
    exact_mod_cast z.den_ne_zero
  have hz : z = (m : ℚ) / n :=
    z.num_div_den.symm
  have hscaled :
      (q * n ^ 2) ^ 2 =
        (((7 * m ^ 4 + 22 * m ^ 2 * n ^ 2 - n ^ 4 : ℤ) : ℚ)) := by
    rw [hz] at h
    field_simp [hn] at h
    calc
      (q * n ^ 2) ^ 2 = q ^ 2 * n ^ 4 := by ring
      _ = 7 * (m : ℚ) ^ 4 + 22 * (m : ℚ) ^ 2 * n ^ 2 -
          n ^ 4 := by nlinarith [h]
      _ = (((7 * m ^ 4 + 22 * m ^ 2 * n ^ 2 - n ^ 4 : ℤ) : ℚ)) := by
        push_cast
        ring
  have hsquare :
      IsSquare
        (((7 * m ^ 4 + 22 * m ^ 2 * n ^ 2 - n ^ 4 : ℤ) : ℚ)) :=
    ⟨q * n ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨w, hw⟩ := Rat.isSquare_intCast_iff.mp hsquare
  exact no_dual_seven_class m n w
    (by simpa [m, n] using Rat.isCoprime_num_den z)
    (by simpa [pow_two] using hw.symm)

private lemma common_divisor_dual_dvd_seven
    {m n d : ℤ} (hcoprime : IsCoprime m n)
    (hA : d ∣ m * n)
    (hB : d ∣ m ^ 2 + 22 * m * n - 7 * n ^ 2) :
    d ∣ 7 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hm3 : d ∣ m ^ 3 := by
    refine ⟨m * b - (22 * m - 7 * n) * a, ?_⟩
    linear_combination m * hb - (22 * m - 7 * n) * ha
  have h7n3 : d ∣ 7 * n ^ 3 := by
    refine ⟨(m + 22 * n) * a - n * b, ?_⟩
    linear_combination (m + 22 * n) * ha - n * hb
  have hcoprimePowers : IsCoprime (m ^ 3) (n ^ 3) :=
    hcoprime.pow
  have hcoprimeDN : IsCoprime d (n ^ 3) :=
    hcoprimePowers.of_isCoprime_of_dvd_left hm3
  exact hcoprimeDN.dvd_of_dvd_mul_right
    (by simpa [mul_comm] using h7n3)

private lemma squareclass_of_gcd_dvd_seven
    {A B C : ℤ} (hA0 : A ≠ 0) (hprod : A * B = C ^ 2)
    (hgcd : GCDMonoid.gcd A B ∣ (7 : ℤ)) :
    ∃ z : ℤ,
      A = z ^ 2 ∨ A = -z ^ 2 ∨
        A = 7 * z ^ 2 ∨ A = -7 * z ^ 2 := by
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
    have hgabs : g.natAbs ∣ 7 := by
      simpa using Int.natAbs_dvd_natAbs.mpr hgcd
    have hgleNat : g.natAbs ≤ 7 :=
      Nat.le_of_dvd (by norm_num) hgabs
    have hgle : g ≤ 7 := by
      have hgleCast : (g.natAbs : ℤ) ≤ 7 := by
        exact_mod_cast hgleNat
      simpa [Int.natCast_natAbs, abs_of_pos hgpos] using hgleCast
    have hgvals : g = 1 ∨ g = 7 := by
      interval_cases g <;> norm_num at hgabs
      all_goals simp
    rcases hgvals with hg | hg
    · rw [hg] at hAz
      exact ⟨z, Or.inl (by simpa using hAz)⟩
    · rw [hg] at hAz
      exact ⟨z, Or.inr (Or.inr (Or.inl (by simpa using hAz)))⟩
  · have hAz : A = -(g * z ^ 2) := by rw [← hga, hz]; ring
    have hgabs : g.natAbs ∣ 7 := by
      simpa using Int.natAbs_dvd_natAbs.mpr hgcd
    have hgleNat : g.natAbs ≤ 7 :=
      Nat.le_of_dvd (by norm_num) hgabs
    have hgle : g ≤ 7 := by
      have hgleCast : (g.natAbs : ℤ) ≤ 7 := by
        exact_mod_cast hgleNat
      simpa [Int.natCast_natAbs, abs_of_pos hgpos] using hgleCast
    have hgvals : g = 1 ∨ g = 7 := by
      interval_cases g <;> norm_num at hgabs
      all_goals simp
    rcases hgvals with hg | hg
    · rw [hg] at hAz
      exact ⟨z, Or.inr (Or.inl (by nlinarith [hAz]))⟩
    · rw [hg] at hAz
      exact ⟨z, Or.inr (Or.inr (Or.inr (by nlinarith [hAz])))⟩

theorem dual_abscissa_squareclass
    {X Y : ℚ} (hX0 : X ≠ 0)
    (hcurve : Y ^ 2 = X * (X ^ 2 + 22 * X - 7)) :
    (∃ z : ℚ, X = z ^ 2) ∨
      (∃ z : ℚ, X = -z ^ 2) ∨
      (∃ z : ℚ, X = 7 * z ^ 2) ∨
      (∃ z : ℚ, X = -7 * z ^ 2) := by
  let m : ℤ := X.num
  let n : ℤ := X.den
  let A : ℤ := m * n
  let B : ℤ := m ^ 2 + 22 * m * n - 7 * n ^ 2
  have hn : (n : ℚ) ≠ 0 := by
    dsimp [n]
    exact_mod_cast X.den_ne_zero
  have hX : X = (m : ℚ) / n :=
    X.num_div_den.symm
  have hscaled :
      (Y * n ^ 2) ^ 2 = (((A * B : ℤ) : ℚ)) := by
    rw [hX] at hcurve
    field_simp [hn] at hcurve
    calc
      (Y * n ^ 2) ^ 2 = Y ^ 2 * n ^ 4 := by ring
      _ = (m : ℚ) * n *
          ((m : ℚ) ^ 2 + 22 * m * n - 7 * n ^ 2) := by
        linear_combination n * hcurve
      _ = (((A * B : ℤ) : ℚ)) := by
        dsimp [A, B]
        push_cast
        ring
  have hsquare : IsSquare (((A * B : ℤ) : ℚ)) :=
    ⟨Y * n ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨C, hC⟩ := Rat.isSquare_intCast_iff.mp hsquare
  have hprod : A * B = C ^ 2 := by
    simpa [pow_two] using hC
  have hA0 : A ≠ 0 := by
    apply mul_ne_zero
    · dsimp [m]
      exact Rat.num_ne_zero.mpr hX0
    · dsimp [n]
      exact_mod_cast X.den_ne_zero
  have hmnCoprime : IsCoprime m n := by
    simpa [m, n] using Rat.isCoprime_num_den X
  have hgcd : GCDMonoid.gcd A B ∣ (7 : ℤ) :=
    common_divisor_dual_dvd_seven hmnCoprime
      (GCDMonoid.gcd_dvd_left A B) (GCDMonoid.gcd_dvd_right A B)
  obtain ⟨z, hA | hA | hA | hA⟩ :=
    squareclass_of_gcd_dvd_seven hA0 hprod hgcd
  · left
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hX]
    simp only [A] at hA
    field_simp [hn]
    exact_mod_cast hA
  · right; left
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hX]
    simp only [A] at hA
    field_simp [hn]
    exact_mod_cast hA
  · right; right; left
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hX]
    simp only [A] at hA
    field_simp [hn]
    exact_mod_cast hA
  · right; right; right
    have hA' : A = -(7 * z ^ 2) := by nlinarith [hA]
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hX]
    simp only [A] at hA'
    field_simp [hn]
    exact_mod_cast hA'

theorem dual_abscissa_isSquare_or_negSeven
    {X Y : ℚ}
    (hcurve : Y ^ 2 = X * (X ^ 2 + 22 * X - 7)) :
    IsSquare X ∨ ∃ z : ℚ, X = -7 * z ^ 2 := by
  rcases eq_or_ne X 0 with rfl | hX0
  · exact Or.inl IsSquare.zero
  rcases dual_abscissa_squareclass hX0 hcurve with
      ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩
  · left
    exact ⟨z, by simpa [pow_two] using hz⟩
  · have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      norm_num at hz
      exact hX0 hz
    exfalso
    apply no_dual_neg_one_class_rat z (Y / z)
    rw [div_pow]
    field_simp [hz0]
    rw [hz] at hcurve
    nlinarith [hcurve]
  · have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      norm_num at hz
      exact hX0 hz
    exfalso
    apply no_dual_seven_class_rat z (Y / (7 * z))
    rw [div_pow]
    field_simp [hz0]
    rw [hz] at hcurve
    nlinarith [hcurve]
  · exact Or.inr ⟨z, hz⟩

private lemma common_divisor_curve_dvd_thirty_two
    {m n d : ℤ} (hcoprime : IsCoprime m n)
    (hA : d ∣ m * n)
    (hB : d ∣ m ^ 2 - 11 * m * n + 32 * n ^ 2) :
    d ∣ 32 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hm3 : d ∣ m ^ 3 := by
    refine ⟨m * b - (-11 * m + 32 * n) * a, ?_⟩
    linear_combination m * hb - (-11 * m + 32 * n) * ha
  have h32n3 : d ∣ 32 * n ^ 3 := by
    refine ⟨n * b - (m - 11 * n) * a, ?_⟩
    linear_combination n * hb - (m - 11 * n) * ha
  have hcoprimePowers : IsCoprime (m ^ 3) (n ^ 3) :=
    hcoprime.pow
  have hcoprimeDN : IsCoprime d (n ^ 3) :=
    hcoprimePowers.of_isCoprime_of_dvd_left hm3
  exact hcoprimeDN.dvd_of_dvd_mul_right
    (by simpa [mul_comm] using h32n3)

private lemma positive_squareclass_of_gcd_dvd_thirty_two
    {A B C : ℤ} (hApos : 0 < A) (hprod : A * B = C ^ 2)
    (hgcd : GCDMonoid.gcd A B ∣ (32 : ℤ)) :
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
  have habcoprime : IsCoprime a b :=
    isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg0
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime habcoprime hab
  · have hAz : A = g * z ^ 2 := by rw [← hga, hz]
    have hgabs : g.natAbs ∣ 32 := by
      simpa using Int.natAbs_dvd_natAbs.mpr hgcd
    have hgleNat : g.natAbs ≤ 32 :=
      Nat.le_of_dvd (by norm_num) hgabs
    have hgle : g ≤ 32 := by
      have hgleCast : (g.natAbs : ℤ) ≤ 32 := by
        exact_mod_cast hgleNat
      simpa [Int.natCast_natAbs, abs_of_pos hgpos] using hgleCast
    have hgvals :
        g = 1 ∨ g = 2 ∨ g = 4 ∨ g = 8 ∨ g = 16 ∨ g = 32 := by
      interval_cases g <;> norm_num at hgabs
      all_goals simp
    rcases hgvals with hg | hg | hg | hg | hg | hg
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
    · rw [hg] at hAz
      exact ⟨4 * z, Or.inr (by nlinarith [hAz])⟩
  · have haNonpos : a ≤ 0 := by nlinarith [sq_nonneg z]
    have hAnonpos : A ≤ 0 := by
      rw [← hga]
      exact mul_nonpos_of_nonneg_of_nonpos hgpos.le haNonpos
    exact (not_lt_of_ge hAnonpos hApos).elim

theorem curve_abscissa_isSquare_or_two
    {U V : ℚ} (hU0 : U ≠ 0)
    (hcurve : V ^ 2 = U * (U ^ 2 - 11 * U + 32)) :
    IsSquare U ∨ ∃ z : ℚ, U = 2 * z ^ 2 := by
  have hquadratic : 0 < U ^ 2 - 11 * U + 32 := by
    nlinarith [sq_nonneg (2 * U - 11)]
  have hUpos : 0 < U := by
    by_contra! hUnonpos
    have hUneg : U < 0 := lt_of_le_of_ne hUnonpos hU0
    have hnegative : U * (U ^ 2 - 11 * U + 32) < 0 :=
      mul_neg_of_neg_of_pos hUneg hquadratic
    rw [← hcurve] at hnegative
    exact (not_lt_of_ge (sq_nonneg V)) hnegative
  let m : ℤ := U.num
  let n : ℤ := U.den
  let A : ℤ := m * n
  let B : ℤ := m ^ 2 - 11 * m * n + 32 * n ^ 2
  have hnpos : 0 < n := by
    dsimp [n]
    exact_mod_cast U.den_pos
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hU : U = (m : ℚ) / n := U.num_div_den.symm
  have hscaled :
      (V * n ^ 2) ^ 2 = (((A * B : ℤ) : ℚ)) := by
    rw [hU] at hcurve
    field_simp [hn0] at hcurve
    calc
      (V * n ^ 2) ^ 2 = V ^ 2 * n ^ 4 := by ring
      _ = (m : ℚ) * n *
          ((m : ℚ) ^ 2 - 11 * m * n + 32 * n ^ 2) := by
        linear_combination n * hcurve
      _ = (((A * B : ℤ) : ℚ)) := by
        dsimp [A, B]
        push_cast
        ring
  have hsquareRat : IsSquare (((A * B : ℤ) : ℚ)) :=
    ⟨V * n ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨C, hC⟩ := Rat.isSquare_intCast_iff.mp hsquareRat
  have hprod : A * B = C ^ 2 := by
    simpa [pow_two] using hC
  have hApos : 0 < A := by
    have hmpos : 0 < m := by
      dsimp [m]
      exact Rat.num_pos.mpr hUpos
    exact mul_pos hmpos hnpos
  have hmnCoprime : IsCoprime m n := by
    simpa [m, n] using Rat.isCoprime_num_den U
  have hgcd : GCDMonoid.gcd A B ∣ (32 : ℤ) :=
    common_divisor_curve_dvd_thirty_two hmnCoprime
      (GCDMonoid.gcd_dvd_left A B) (GCDMonoid.gcd_dvd_right A B)
  obtain ⟨z, hA | hA⟩ :=
    positive_squareclass_of_gcd_dvd_thirty_two hApos hprod hgcd
  · left
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hU]
    simp only [A] at hA
    field_simp [hn0]
    exact_mod_cast hA
  · right
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hU]
    simp only [A] at hA
    field_simp [hn0]
    exact_mod_cast hA

private lemma y_linear_of_reverse_definition
    {X Y q v : ℚ} (hq0 : q ≠ 0)
    (hv : v = 11 / 2 + X / 2 - Y / (2 * q)) :
    Y = q * (X + 11 - 2 * v) := by
  field_simp [hq0] at hv
  linear_combination hv

private lemma y_formula_of_reverse_linear
    {X Y q v : ℚ} (hv0 : v ≠ 0)
    (hlinear : Y = q * (X + 11 - 2 * v))
    (hXv : X * v = v ^ 2 - 11 * v + 32) :
    Y = -q * (v ^ 2 - 32) / v := by
  rw [hlinear]
  field_simp [hv0]
  linear_combination q * hXv

private lemma y_formula_squared
    {Y q v : ℚ} (hv0 : v ≠ 0)
    (hY : Y = -q * (v ^ 2 - 32) / v) :
    Y ^ 2 * v ^ 2 = q ^ 2 * (v ^ 2 - 32) ^ 2 := by
  rw [hY]
  field_simp [hv0]

theorem double_of_square_abscissa
    {U V : ℚ} (hU0 : U ≠ 0)
    (hP : curve.toAffine.Nonsingular U V)
    (hUSquare : IsSquare U) :
    ∃ Q : curve.toAffine.Point,
      (2 : ℕ) • Q =
        WeierstrassCurve.Affine.Point.some U V hP := by
  obtain ⟨s, hs⟩ := hUSquare
  have hU : U = s ^ 2 := by
    simpa [pow_two] using hs
  have hs0 : s ≠ 0 := by
    intro hs
    rw [hs] at hU
    norm_num at hU
    exact hU0 hU
  have hcurve : V ^ 2 = U * (U ^ 2 - 11 * U + 32) := by
    have heq := hP.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    norm_num [curve] at heq
    nlinarith
  let t : ℚ := V / s
  have ht : t ^ 2 = U ^ 2 - 11 * U + 32 := by
    dsimp [t]
    rw [div_pow]
    field_simp [hs0]
    nlinarith [hcurve, hU]
  let X₀ : ℚ := 2 * U - 11 - 2 * t
  let X₁ : ℚ := 2 * U - 11 + 2 * t
  have hXprod : X₀ * X₁ = -7 := by
    dsimp [X₀, X₁]
    nlinarith [ht]
  have hX₀0 : X₀ ≠ 0 := by
    intro h
    rw [h] at hXprod
    norm_num at hXprod
  let Y₀ : ℚ := 2 * s * X₀
  have hdualFactor :
      X₀ ^ 2 + 22 * X₀ - 7 = 4 * U * X₀ := by
    dsimp [X₀]
    nlinarith [ht]
  have hdual :
      Y₀ ^ 2 = X₀ * (X₀ ^ 2 + 22 * X₀ - 7) := by
    rw [hdualFactor]
    dsimp [Y₀]
    rw [hU]
    ring
  obtain ⟨τ, X, q, hτ, hXdef, hX0, hXq⟩ :
      ∃ τ X q : ℚ,
        τ ^ 2 = U ^ 2 - 11 * U + 32 ∧
        X = 2 * U - 11 - 2 * τ ∧
        X ≠ 0 ∧ X = q ^ 2 := by
    rcases dual_abscissa_isSquare_or_negSeven hdual with
        hXsquare | ⟨z, hz⟩
    · obtain ⟨q, hq⟩ := hXsquare
      exact
        ⟨t, X₀, q, ht, rfl, hX₀0,
          by simpa [pow_two] using hq⟩
    · have hz0 : z ≠ 0 := by
        intro hz0
        rw [hz0] at hz
        norm_num at hz
        exact hX₀0 hz
      have hX₁square : X₁ = (1 / z) ^ 2 := by
        rw [hz] at hXprod
        dsimp [X₁]
        field_simp [hz0]
        nlinarith [hXprod]
      have hX₁0 : X₁ ≠ 0 := by
        rw [hX₁square]
        exact pow_ne_zero 2 (div_ne_zero (by norm_num) hz0)
      refine ⟨-t, X₁, 1 / z, ?_, ?_, hX₁0, hX₁square⟩
      · nlinarith [ht]
      · dsimp [X₁]
        ring
  let Y : ℚ := 2 * s * X
  have hfactor :
      X ^ 2 + 22 * X - 7 = 4 * U * X := by
    rw [hXdef]
    nlinarith [hτ]
  have hdualChosen :
      Y ^ 2 = X * (X ^ 2 + 22 * X - 7) := by
    rw [hfactor]
    dsimp [Y]
    rw [hU]
    ring
  have hq0 : q ≠ 0 := by
    intro hq
    rw [hq] at hXq
    norm_num at hXq
    exact hX0 hXq
  have hYq :
      (Y / q) ^ 2 = X ^ 2 + 22 * X - 7 := by
    rw [div_pow]
    field_simp [hq0]
    nlinarith [hdualChosen, hXq]
  let v : ℚ := 11 / 2 + X / 2 - Y / (2 * q)
  let w : ℚ := q * v
  have hvdef : v = 11 / 2 + X / 2 - Y / (2 * q) := rfl
  have hwdef : w = q * v := rfl
  have hXv : X * v = v ^ 2 - 11 * v + 32 := by
    dsimp [v]
    field_simp [hq0] at hYq ⊢
    nlinarith [hYq, hXq]
  have hv0 : v ≠ 0 := by
    intro hv
    rw [hv] at hXv
    norm_num at hXv
  have hw0 : w ≠ 0 :=
    mul_ne_zero hq0 hv0
  have hcurveQ : w ^ 2 = v * (v ^ 2 - 11 * v + 32) := by
    rw [hwdef, ← hXv, hXq]
    ring
  have hQ : curve.toAffine.Nonsingular v w := by
    apply curve.toAffine.equation_iff_nonsingular.mp
    rw [WeierstrassCurve.Affine.equation_iff]
    norm_num [curve]
    linear_combination hcurveQ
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
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne
      (h₁ := hQ) hneg
  have hslope :
      curve.toAffine.slope v v w w =
        (3 * v ^ 2 - 22 * v + 32) / (2 * w) := by
    simp [WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY, curve, hwneneg]
    ring
  have haddX :
      curve.toAffine.addX v v
          (curve.toAffine.slope v v w w) =
        (v ^ 2 - 32) ^ 2 / (4 * w ^ 2) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX]
    norm_num [curve]
    field_simp [hw0]
    rw [hcurveQ]
    ring
  have hYformula :
      Y = -q * (v ^ 2 - 32) / v :=
    y_formula_of_reverse_linear hv0
      (y_linear_of_reverse_definition hq0 hvdef) hXv
  have haddXeq :
      curve.toAffine.addX v v
          (curve.toAffine.slope v v w w) = U := by
    rw [haddX]
    have hYsq : Y ^ 2 = 4 * U * X ^ 2 := by
      dsimp [Y]
      rw [hU]
      ring
    have hYformulaCleared :
        Y ^ 2 * v ^ 2 =
          q ^ 2 * (v ^ 2 - 32) ^ 2 :=
      y_formula_squared hv0 hYformula
    have hcancel :
        q ^ 2 * (v ^ 2 - 32) ^ 2 =
          q ^ 2 * (4 * U * q ^ 2 * v ^ 2) := by
      calc
        q ^ 2 * (v ^ 2 - 32) ^ 2 =
            Y ^ 2 * v ^ 2 := hYformulaCleared.symm
        _ = q ^ 2 * (4 * U * q ^ 2 * v ^ 2) := by
          rw [hYsq, hXq]
          ring
    have htarget :
        (v ^ 2 - 32) ^ 2 = 4 * w ^ 2 * U := by
      have hcancelled :=
        mul_left_cancel₀ (pow_ne_zero 2 hq0) hcancel
      calc
        (v ^ 2 - 32) ^ 2 =
            4 * U * q ^ 2 * v ^ 2 := hcancelled
        _ = 4 * w ^ 2 * U := by rw [hwdef]; ring
    rw [htarget]
    field_simp [hw0]
  have hXcoord :
      Q + Q =
          WeierstrassCurve.Affine.Point.some U V hP ∨
        Q + Q =
          -WeierstrassCurve.Affine.Point.some U V hP := by
    rw [hdouble]
    apply WeierstrassCurve.Affine.Point.X_eq_iff.mp
    exact haddXeq
  rcases hXcoord with hQQ | hQQ
  · exact ⟨Q, by simpa [two_nsmul] using hQQ⟩
  · refine ⟨-Q, ?_⟩
    simp only [two_nsmul]
    calc
      -Q + -Q = -(Q + Q) := by rw [neg_add]
      _ = -(-WeierstrassCurve.Affine.Point.some U V hP) := by
        rw [hQQ]
      _ = WeierstrassCurve.Affine.Point.some U V hP := neg_neg _

private lemma nonsingular_zero_zero :
    curve.toAffine.Nonsingular 0 0 := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

def T : curve.toAffine.Point :=
  .some 0 0 nonsingular_zero_zero

private lemma curve_equation_of_nonsingular
    {U V : ℚ} (hP : curve.toAffine.Nonsingular U V) :
    V ^ 2 = U * (U ^ 2 - 11 * U + 32) := by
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
  obtain ⟨Q, hQ⟩ :=
    double_of_square_abscissa hx0 hxy hxSquare
  refine ⟨Q, ?_⟩
  calc
    P = R + (P - R) := by abel
    _ = R + (2 : ℕ) • Q := by rw [hsub, hQ]

private lemma decompose_two_class
    {U V z : ℚ} (hU0 : U ≠ 0)
    (hP : curve.toAffine.Nonsingular U V)
    (hU : U = 2 * z ^ 2) :
    ∃ Q : curve.toAffine.Point,
      .some U V hP = T + (2 : ℕ) • Q := by
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz] at hU
    norm_num at hU
    exact hU0 hU
  have hcurve := curve_equation_of_nonsingular hP
  have hslope :
      curve.toAffine.slope U 0 V 0 = V / U := by
    simp [WeierstrassCurve.Affine.slope, hU0]
  have haddX :
      curve.toAffine.addX U 0
          (curve.toAffine.slope U 0 V 0) = 32 / U := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX]
    norm_num [curve]
    field_simp [hU0]
    nlinarith [hcurve]
  let hsum : curve.toAffine.Nonsingular
      (curve.toAffine.addX U 0
        (curve.toAffine.slope U 0 V 0))
      (curve.toAffine.addY U 0 V
        (curve.toAffine.slope U 0 V 0)) :=
    WeierstrassCurve.Affine.nonsingular_add
      hP nonsingular_zero_zero (fun h ↦ hU0 h.1)
  have hnegT : -T = T := by
    rw [T, WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    norm_num [WeierstrassCurve.Affine.negY, curve]
  have hsub :
      (.some U V hP : curve.toAffine.Point) - T =
        .some
          (curve.toAffine.addX U 0
            (curve.toAffine.slope U 0 V 0))
          (curve.toAffine.addY U 0 V
            (curve.toAffine.slope U 0 V 0)) hsum := by
    rw [sub_eq_add_neg, hnegT]
    change (.some U V hP : curve.toAffine.Point) +
        .some 0 0 nonsingular_zero_zero = _
    exact WeierstrassCurve.Affine.Point.add_of_X_ne hU0
  apply decompose_of_sub_eq_some hsub
  · rw [haddX, hU]
    exact div_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0))
  · refine ⟨4 / z, ?_⟩
    rw [haddX, hU]
    field_simp [hz0]
    norm_num

theorem two_doubling_cosets (P : curve.toAffine.Point) :
    (∃ Q : curve.toAffine.Point, P = (2 : ℕ) • Q) ∨
      (∃ Q : curve.toAffine.Point, P = T + (2 : ℕ) • Q) := by
  cases P with
  | zero =>
      left
      exact ⟨0, rfl⟩
  | some U V hP =>
      have hcurve := curve_equation_of_nonsingular hP
      rcases eq_or_ne U 0 with rfl | hU0
      · have hV : V = 0 := by
          norm_num at hcurve
          nlinarith [sq_nonneg V]
        subst V
        right
        refine ⟨0, ?_⟩
        simp [T]
      · rcases curve_abscissa_isSquare_or_two hU0 hcurve with
          hUsquare | ⟨z, hU⟩
        · left
          obtain ⟨Q, hQ⟩ :=
            double_of_square_abscissa hU0 hP hUsquare
          exact ⟨Q, hQ.symm⟩
        · right
          exact decompose_two_class hU0 hP hU

abbrev doublingRange : AddSubgroup curve.toAffine.Point :=
  (nsmulAddMonoidHom (α := curve.toAffine.Point) 2).range

private def doublingRepresentative : Fin 2 → curve.toAffine.Point
  | 0 => 0
  | 1 => T

private lemma doubling_quotient_surjective :
    Function.Surjective
      (fun i : Fin 2 ↦
        QuotientAddGroup.mk' doublingRange
          (doublingRepresentative i)) := by
  intro c
  obtain ⟨P, rfl⟩ :=
    QuotientAddGroup.mk'_surjective doublingRange c
  rcases two_doubling_cosets P with ⟨Q, hQ⟩ | ⟨Q, hQ⟩
  · refine
      ⟨0, (QuotientAddGroup.mk'_eq_mk' doublingRange).mpr ?_⟩
    refine ⟨(2 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
    simpa [doublingRepresentative] using hQ.symm
  · refine
      ⟨1, (QuotientAddGroup.mk'_eq_mk' doublingRange).mpr ?_⟩
    refine ⟨(2 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
    simpa [doublingRepresentative] using hQ.symm

theorem doubling_finiteIndex : doublingRange.FiniteIndex := by
  letI : Finite (curve.toAffine.Point ⧸ doublingRange) :=
    Finite.of_surjective _ doubling_quotient_surjective
  exact AddSubgroup.finiteIndex_of_finite_quotient

theorem point_fg : AddGroup.FG curve.toAffine.Point :=
  WeierstrassCurve.Affine.fg_point_of_finiteIndex_two curve
    doubling_finiteIndex

theorem doubling_index_le_two : doublingRange.index ≤ 2 := by
  rw [AddSubgroup.index_eq_card]
  exact
    (Nat.card_le_card_of_surjective _
      doubling_quotient_surjective).trans_eq (by simp)

private lemma double_T : (2 : ℕ) • T = 0 := by
  simp only [two_nsmul]
  rw [T]
  apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
  norm_num [WeierstrassCurve.Affine.negY, curve]

private def twoToTwoTorsion :
    Fin 2 → {P : curve.toAffine.Point // (2 : ℕ) • P = 0}
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨T, double_T⟩

private lemma twoToTwoTorsion_injective :
    Function.Injective twoToTwoTorsion := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [twoToTwoTorsion, T] at hij ⊢

private lemma twoToTwoTorsion_surjective :
    Function.Surjective twoToTwoTorsion := by
  rintro ⟨P, htwo⟩
  cases P with
  | zero =>
      exact ⟨0, rfl⟩
  | some U V hP =>
      have hself :
          WeierstrassCurve.Affine.Point.some U V hP =
            -WeierstrassCurve.Affine.Point.some U V hP := by
        rw [← add_eq_zero_iff_eq_neg]
        simpa [two_nsmul] using htwo
      have hV : V = 0 := by
        rw [WeierstrassCurve.Affine.Point.neg_some] at hself
        simp only [WeierstrassCurve.Affine.Point.some.injEq,
          true_and] at hself
        norm_num [WeierstrassCurve.Affine.negY, curve] at hself
        linarith
      have hcurve := curve_equation_of_nonsingular hP
      have hquadratic : 0 < U ^ 2 - 11 * U + 32 := by
        nlinarith [sq_nonneg (2 * U - 11)]
      have hU : U = 0 := by
        rw [hV] at hcurve
        norm_num at hcurve
        rcases hcurve with hU | hquad
        · exact hU
        · exact (ne_of_gt hquadratic hquad).elim
      subst U
      subst V
      refine ⟨1, ?_⟩
      apply Subtype.ext
      rfl

theorem two_torsion_card_eq_two :
    Nat.card
      {P : curve.toAffine.Point // (2 : ℕ) • P = 0} = 2 := by
  letI : Finite
      {P : curve.toAffine.Point // (2 : ℕ) • P = 0} :=
    MazurTorsion.finite_two_torsion curve
  simpa using
    (Nat.card_congr
      (Equiv.ofBijective twoToTwoTorsion
        ⟨twoToTwoTorsion_injective,
          twoToTwoTorsion_surjective⟩)).symm

theorem point_rank_zero :
    Module.finrank ℤ curve.toAffine.Point = 0 := by
  letI : AddGroup.FG curve.toAffine.Point := point_fg
  have hker :
      Nat.card
          (nsmulAddMonoidHom
            (α := curve.toAffine.Point) 2).ker = 2 := by
    change Nat.card
      {P : curve.toAffine.Point // (2 : ℕ) • P = 0} = 2
    exact two_torsion_card_eq_two
  have hformula :=
    AddSubgroup.index_range_nsmul_of_fg curve.toAffine.Point
      (by norm_num : (2 : ℕ) ≠ 0)
  rw [hker] at hformula
  have hpow :
      2 ^ Module.finrank ℤ curve.toAffine.Point ≤ 1 := by
    have hindex := doubling_index_le_two
    change
      (nsmulAddMonoidHom
        (α := curve.toAffine.Point) 2).range.index ≤ 2
      at hindex
    omega
  have hpowequal :
      2 ^ Module.finrank ℤ curve.toAffine.Point = 1 :=
    le_antisymm hpow
      (Nat.one_le_pow _ _ (by norm_num))
  simpa using hpowequal

theorem point_finite : Finite curve.toAffine.Point := by
  letI : AddGroup.FG curve.toAffine.Point := point_fg
  letI : Module.Finite ℤ curve.toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr point_fg
  have hmoduleTorsion :
      Module.IsTorsion ℤ curve.toAffine.Point :=
    (Module.finrank_eq_zero_iff_isTorsion (R := ℤ)).mp
      point_rank_zero
  exact AddCommGroup.finite_of_fg_torsion curve.toAffine.Point
    (AddMonoid.isTorsion_iff_isTorsion_int.mpr hmoduleTorsion)

private lemma nonsingular_eight_eight :
    curve.toAffine.Nonsingular 8 8 := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

private lemma nonsingular_eight_neg_eight :
    curve.toAffine.Nonsingular 8 (-8) := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

private lemma nonsingular_four_four :
    curve.toAffine.Nonsingular 4 4 := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

private lemma nonsingular_four_neg_four :
    curve.toAffine.Nonsingular 4 (-4) := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

def G : curve.toAffine.Point :=
  .some 8 8 nonsingular_eight_eight

def Gneg : curve.toAffine.Point :=
  .some 8 (-8) nonsingular_eight_neg_eight

def H : curve.toAffine.Point :=
  .some 4 4 nonsingular_four_four

def Hneg : curve.toAffine.Point :=
  .some 4 (-4) nonsingular_four_neg_four

theorem double_G : (2 : ℕ) • G = H := by
  simp only [two_nsmul, G]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne
    (by norm_num [WeierstrassCurve.Affine.negY, curve])]
  rw [H]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · norm_num [WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY, curve]
  · norm_num [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY, curve]

private theorem add_G_H : G + H = T := by
  rw [G, H, T]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne
    (by norm_num : (8 : ℚ) ≠ 4)]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · norm_num [WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope, curve]
  · norm_num [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope, curve]

theorem triple_G : (3 : ℕ) • G = T := by
  calc
    (3 : ℕ) • G = G + (2 : ℕ) • G := by abel
    _ = G + H := by rw [double_G]
    _ = T := add_G_H

private lemma six_G : (6 : ℕ) • G = 0 := by
  calc
    (6 : ℕ) • G = (2 : ℕ) • ((3 : ℕ) • G) := by
      norm_num [← mul_nsmul]
    _ = (2 : ℕ) • T := by rw [triple_G]
    _ = 0 := double_T

theorem addOrderOf_G : addOrderOf G = 6 := by
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul six_G
  intro p hp hpdiv
  have hp23 : p ∣ 2 * 3 := by
    simpa using hpdiv
  have hpvals : p = 2 ∨ p = 3 := by
    rcases hp.dvd_mul.mp hp23 with hp2 | hp3
    · rcases (Nat.dvd_prime
        (by decide : Nat.Prime 2)).mp hp2 with hp1 | hp2
      · exact (hp.ne_one hp1).elim
      · exact Or.inl hp2
    · rcases (Nat.dvd_prime
        (by decide : Nat.Prime 3)).mp hp3 with hp1 | hp3
      · exact (hp.ne_one hp1).elim
      · exact Or.inr hp3
  rcases hpvals with rfl | rfl
  · rw [show 6 / 2 = 3 by norm_num, triple_G]
    simp [T]
  · rw [show 6 / 3 = 2 by norm_num, double_G]
    simp [H]

def sixVisiblePoints : Fin 6 → curve.toAffine.Point
  | 0 => 0
  | 1 => T
  | 2 => G
  | 3 => Gneg
  | 4 => H
  | 5 => Hneg

theorem sixVisiblePoints_injective :
    Function.Injective sixVisiblePoints := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [sixVisiblePoints, T, G, Gneg, H, Hneg] at hij ⊢
  all_goals norm_num at hij

end MazurTorsion.XOneFourteen
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.XOneFourteenDescent === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.XZeroTwentyOneReduction === -/
section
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
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.XZeroTwentyOneReduction === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.TateNormalFormMultiples === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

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

def tateSuccessiveCoordinates (b c : ℚ) : ℕ → ℚ × ℚ
  | 0 => (b, b * c)
  | n + 1 =>
      let Q := tateSuccessiveCoordinates b c n
      (tateNextX b c Q.1 Q.2, tateNextY b c Q.1 Q.2)

def tateSuccessiveX (b c : ℚ) (n : ℕ) : ℚ :=
  (tateSuccessiveCoordinates b c n).1

def tateSuccessiveY (b c : ℚ) (n : ℕ) : ℚ :=
  (tateSuccessiveCoordinates b c n).2

@[simp] lemma tateSuccessiveX_zero (b c : ℚ) :
    tateSuccessiveX b c 0 = b := rfl

@[simp] lemma tateSuccessiveY_zero (b c : ℚ) :
    tateSuccessiveY b c 0 = b * c := rfl

@[simp] lemma tateSuccessiveX_succ (b c : ℚ) (n : ℕ) :
    tateSuccessiveX b c (n + 1) =
      tateNextX b c (tateSuccessiveX b c n) (tateSuccessiveY b c n) := by
  rfl

@[simp] lemma tateSuccessiveY_succ (b c : ℚ) (n : ℕ) :
    tateSuccessiveY b c (n + 1) =
      tateNextY b c (tateSuccessiveX b c n) (tateSuccessiveY b c n) := by
  rfl

theorem nsmul_origin_eq_successiveCoordinates
    (b c : ℚ) (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (n : ℕ) (hx : ∀ k < n, tateSuccessiveX b c k ≠ 0) :
    ∃ h : (tateNormalCurve b c).toAffine.Nonsingular
        (tateSuccessiveX b c n) (tateSuccessiveY b c n),
      (n + 2) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some
          (tateSuccessiveX b c n) (tateSuccessiveY b c n) h := by
  induction n with
  | zero =>
      simpa using two_nsmul_origin_coordinates b c hb h00
  | succ n ih =>
      have hx' : ∀ k < n, tateSuccessiveX b c k ≠ 0 := by
        intro k hk
        exact hx k (Nat.lt_succ_of_lt hk)
      obtain ⟨hn, hncoord⟩ := ih hx'
      obtain ⟨hsucc, hsucccoord⟩ := add_origin_coordinates b c
          (tateSuccessiveX b c n) (tateSuccessiveY b c n)
          (hx n (Nat.lt_succ_self n)) hn h00
      refine ⟨?_, ?_⟩
      · simpa using hsucc
      · rw [show n + 1 + 2 = (n + 2) + 1 by omega, add_nsmul,
          one_nsmul, hncoord, hsucccoord]
        rfl

structure TateClearedCoordinateDatum where
    xNum : ℚ
    xDen : ℚ
    yNum : ℚ
    yDen : ℚ

def tateClearedNext (b c : ℚ)
    (Q : TateClearedCoordinateDatum) : TateClearedCoordinateDatum :=
  let rNum := Q.yNum * Q.xDen
  let rDen := Q.yDen * Q.xNum
  let nextXNum :=
    rNum ^ 2 * Q.xDen +
      (1 - c) * rNum * rDen * Q.xDen +
      b * rDen ^ 2 * Q.xDen - Q.xNum * rDen ^ 2
  let nextXDen := rDen ^ 2 * Q.xDen
  let nextYNum :=
    -rNum * (nextXNum * Q.xDen - Q.xNum * nextXDen) * Q.yDen -
      Q.yNum * rDen * nextXDen * Q.xDen -
      (1 - c) * nextXNum * rDen * Q.xDen * Q.yDen +
      b * rDen * nextXDen * Q.xDen * Q.yDen
  let nextYDen := rDen * nextXDen * Q.xDen * Q.yDen
  ⟨nextXNum, nextXDen, nextYNum, nextYDen⟩

def tateClearedCoordinates (b c : ℚ) : ℕ → TateClearedCoordinateDatum
  | 0 => ⟨b, 1, b * c, 1⟩
  | n + 1 => tateClearedNext b c (tateClearedCoordinates b c n)

private lemma tateClearedNext_spec
    (b c : ℚ) (Q : TateClearedCoordinateDatum)
    (hxNum : Q.xNum ≠ 0) (hxDen : Q.xDen ≠ 0)
    (hyDen : Q.yDen ≠ 0) :
    let next := tateClearedNext b c Q
    next.xDen ≠ 0 ∧ next.yDen ≠ 0 ∧
      tateNextX b c (Q.xNum / Q.xDen) (Q.yNum / Q.yDen) =
        next.xNum / next.xDen ∧
      tateNextY b c (Q.xNum / Q.xDen) (Q.yNum / Q.yDen) =
        next.yNum / next.yDen := by
  dsimp only [tateClearedNext]
  have hrDen : Q.yDen * Q.xNum ≠ 0 := mul_ne_zero hyDen hxNum
  constructor
  · exact mul_ne_zero (pow_ne_zero 2 hrDen) hxDen
  constructor
  · exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero hrDen
          (mul_ne_zero (pow_ne_zero 2 hrDen) hxDen))
        hxDen)
      hyDen
  constructor
  · simp only [tateNextX]
    field_simp [hxNum, hxDen, hyDen]
  · simp only [tateNextY, tateNextX]
    field_simp [hxNum, hxDen, hyDen]
    ring

theorem tateClearedCoordinates_spec
    (b c : ℚ) (n : ℕ)
    (hx : ∀ k < n, tateSuccessiveX b c k ≠ 0) :
    let Q := tateClearedCoordinates b c n
    Q.xDen ≠ 0 ∧ Q.yDen ≠ 0 ∧
      tateSuccessiveX b c n = Q.xNum / Q.xDen ∧
      tateSuccessiveY b c n = Q.yNum / Q.yDen := by
  induction n with
  | zero =>
      simp [tateClearedCoordinates]
  | succ n ih =>
      have hx' : ∀ k < n, tateSuccessiveX b c k ≠ 0 := by
        intro k hk
        exact hx k (Nat.lt_succ_of_lt hk)
      obtain ⟨hxDen, hyDen, hxEq, hyEq⟩ := ih hx'
      let Q := tateClearedCoordinates b c n
      have hxNum : Q.xNum ≠ 0 := by
        intro hxNum
        apply hx n (Nat.lt_succ_self n)
        rw [hxEq, hxNum]
        simp
      obtain ⟨hnextXDen, hnextYDen, hnextX, hnextY⟩ :=
        tateClearedNext_spec b c Q hxNum hxDen hyDen
      refine ⟨hnextXDen, hnextYDen, ?_, ?_⟩
      · rw [tateSuccessiveX_succ, hxEq, hyEq]
        exact hnextX
      · rw [tateSuccessiveY_succ, hxEq, hyEq]
        exact hnextY

def tateFiveX (b c : ℚ) : ℚ :=
  b * c * (c ^ 2 + c - b) / (b - c) ^ 2

def tateFiveY (b c : ℚ) : ℚ :=
  b * c ^ 2 * (b ^ 2 - b * c - c ^ 3) / (b - c) ^ 3

theorem five_nsmul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₅ : (tateNormalCurve b c).toAffine.Nonsingular
        (tateFiveX b c) (tateFiveY b c),
      (5 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some (tateFiveX b c) (tateFiveY b c) h₅ := by
  let x₄ : ℚ := b * (b - c) / c ^ 2
  let y₄ : ℚ := b ^ 2 * (c ^ 2 + c - b) / c ^ 3
  obtain ⟨h₄, hfour⟩ := four_mul_origin_coordinates b c hb hc h00
  have hx₄ : x₄ ≠ 0 := by
    exact div_ne_zero (mul_ne_zero hb (sub_ne_zero.mpr hbc))
      (pow_ne_zero 2 hc)
  obtain ⟨h₅, hfive⟩ := add_origin_coordinates b c x₄ y₄ hx₄ h₄ h00
  have hx :
      tateNextX b c x₄ y₄ = tateFiveX b c := by
    simp only [x₄, y₄, tateNextX, tateFiveX]
    field_simp [hc, sub_ne_zero.mpr hbc]
    ring
  have hy :
      tateNextY b c x₄ y₄ = tateFiveY b c := by
    simp only [x₄, y₄, tateNextY, tateNextX, tateFiveY]
    field_simp [hc, sub_ne_zero.mpr hbc]
    ring
  refine ⟨hx ▸ hy ▸ h₅, ?_⟩
  rw [show (5 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      (WeierstrassCurve.Affine.Point.some 0 0 h00 +
              WeierstrassCurve.Affine.Point.some 0 0 h00 +
            WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00) +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
  rw [hfour, hfive]
  exact WeierstrassCurve.Affine.Point.some_eq_some _ hx hy

def tateSixX (b c : ℚ) : ℚ :=
  tateNextX b c (tateFiveX b c) (tateFiveY b c)

def tateSixY (b c : ℚ) : ℚ :=
  tateNextY b c (tateFiveX b c) (tateFiveY b c)

theorem six_nsmul_origin_coordinates
    (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c)
    (hfiveNumerator : c ^ 2 + c - b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0) :
    ∃ h₆ : (tateNormalCurve b c).toAffine.Nonsingular
        (tateSixX b c) (tateSixY b c),
      (6 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
        WeierstrassCurve.Affine.Point.some (tateSixX b c) (tateSixY b c) h₆ := by
  obtain ⟨h₅, hfive⟩ :=
    five_nsmul_origin_coordinates b c hb hc hbc h00
  have hx₅ : tateFiveX b c ≠ 0 := by
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero hb hc) hfiveNumerator)
      (pow_ne_zero 2 (sub_ne_zero.mpr hbc))
  obtain ⟨h₆, hsix⟩ := add_origin_coordinates b c (tateFiveX b c) (tateFiveY b c) hx₅ h₅ h00
  refine ⟨h₆, ?_⟩
  rw [show (6 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 =
      (5 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h00 +
        WeierstrassCurve.Affine.Point.some 0 0 h00 by abel]
  rw [hfive, hsix]
  rfl

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.TateNormalFormMultiples === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.ThreeNormalForm === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def threeNormalCurve (a₁ a₃ : ℚ) : WeierstrassCurve ℚ :=
  ⟨a₁, 0, a₃, 0, 0⟩

@[simp] lemma threeNormalCurve_a₁ (a₁ a₃ : ℚ) :
    (threeNormalCurve a₁ a₃).a₁ = a₁ := rfl
@[simp] lemma threeNormalCurve_a₂ (a₁ a₃ : ℚ) :
    (threeNormalCurve a₁ a₃).a₂ = 0 := rfl
@[simp] lemma threeNormalCurve_a₃ (a₁ a₃ : ℚ) :
    (threeNormalCurve a₁ a₃).a₃ = a₃ := rfl
@[simp] lemma threeNormalCurve_a₄ (a₁ a₃ : ℚ) :
    (threeNormalCurve a₁ a₃).a₄ = 0 := rfl
@[simp] lemma threeNormalCurve_a₆ (a₁ a₃ : ℚ) :
    (threeNormalCurve a₁ a₃).a₆ = 0 := rfl

lemma threeNormalCurve_Δ (a₁ a₃ : ℚ) :
    (threeNormalCurve a₁ a₃).Δ = a₃ ^ 3 * (a₁ ^ 3 - 27 * a₃) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, threeNormalCurve]
  ring

lemma threeNormalCurve_c₄ (a₁ a₃ : ℚ) :
    (threeNormalCurve a₁ a₃).c₄ = a₁ * (a₁ ^ 3 - 24 * a₃) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    threeNormalCurve]
  ring

lemma a₂_eq_zero_of_three_nsmul_origin_eq_zero
    (W : WeierstrassCurve ℚ) (ha₄ : W.a₄ = 0)
    (ha₃ : W.a₃ ≠ 0) (h00 : W.toAffine.Nonsingular 0 0)
    (htriple :
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 = 0) :
    W.a₂ = 0 := by
  have hvertical : (0 : ℚ) ≠ W.toAffine.negY 0 0 := by
    simp only [WeierstrassCurve.Affine.negY]
    intro h
    apply ha₃
    linarith
  have hslope : W.toAffine.slope 0 0 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hvertical]
    simp only [WeierstrassCurve.Affine.negY, ha₄]
    ring_nf
  have hdouble :
      WeierstrassCurve.Affine.Point.some 0 0 h00 +
          WeierstrassCurve.Affine.Point.some 0 0 h00 =
        -WeierstrassCurve.Affine.Point.some 0 0 h00 := by
    rw [← add_eq_zero_iff_eq_neg]
    exact htriple
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hvertical,
    WeierstrassCurve.Affine.Point.neg_some] at hdouble
  have hx :=
    (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hdouble |>.1
  rw [WeierstrassCurve.Affine.addX, hslope] at hx
  linarith [hx]

theorem exists_threeNormalCurve
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : W.toAffine.Point) (hP0 : P ≠ 0)
    (hP3 : P + P + P = 0) :
    ∃ (a₁ a₃ : ℚ) (_ : a₃ ≠ 0)
      (h00 : (threeNormalCurve a₁ a₃).toAffine.Nonsingular 0 0)
      (e : W.toAffine.Point ≃+ (threeNormalCurve a₁ a₃).toAffine.Point),
      e P = WeierstrassCurve.Affine.Point.some 0 0 h00 ∧
        W.Δ = (threeNormalCurve a₁ a₃).Δ ∧
        W.c₄ = (threeNormalCurve a₁ a₃).c₄ ∧
        W.c₆ = (threeNormalCurve a₁ a₃).c₆ := by
  have hP2 : P + P ≠ 0 := by
    intro h2
    apply hP0
    calc
      P = P + P + P - (P + P) := by abel
      _ = 0 := by rw [hP3, h2, sub_zero]
  obtain ⟨X, Y, hns, hPxy⟩ :
      ∃ (X Y : ℚ) (h : W.toAffine.Nonsingular X Y),
        P = WeierstrassCurve.Affine.Point.some X Y h := by
    rcases hcase : P with _ | ⟨X, Y, h⟩
    · exact absurd (by rw [hcase]; rfl) hP0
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
  have hC₁a₃ne : (C₁ • W).a₃ ≠ 0 := by
    rw [hC₁a₃]
    exact htangentDenom
  have h00₁ : (C₁ • W).toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.nonsingular_zero.mpr
      ⟨hC₁a₆, Or.inl hC₁a₃ne⟩
  have hmap₁ :
      WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁
          (WeierstrassCurve.Affine.Point.some 0 0 h00₁) = P := by
    rw [WeierstrassCurve.Affine.Point.equivVariableChange_noE_some, hPxy]
    exact WeierstrassCurve.Affine.Point.some_eq_some W
      (by simp [hC₁]) (by simp [hC₁])
  have htriple₁ :
      WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ +
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ = 0 := by
    have := congrArg
      (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm hP3
    rw [map_add, map_add, map_zero] at this
    have hpre :
        (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm P =
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
      rw [← hmap₁]
      exact (WeierstrassCurve.Affine.Point.equivVariableChange_noE
        W C₁).symm_apply_apply _
    rwa [hpre] at this
  have hC₁a₂ : (C₁ • W).a₂ = 0 :=
    a₂_eq_zero_of_three_nsmul_origin_eq_zero
      (C₁ • W) hC₁a₄ hC₁a₃ne h00₁ htriple₁
  have hcurve :
      C₁ • W = threeNormalCurve (C₁ • W).a₁ (C₁ • W).a₃ := by
    ext <;> simp [threeNormalCurve, hC₁a₂, hC₁a₄, hC₁a₆]
  have hΔ : W.Δ = (C₁ • W).Δ := by
    rw [WeierstrassCurve.variableChange_Δ, hC₁]
    simp
  have hc₄ : W.c₄ = (C₁ • W).c₄ := by
    rw [WeierstrassCurve.variableChange_c₄, hC₁]
    simp
  refine ⟨(C₁ • W).a₁, (C₁ • W).a₃, hC₁a₃ne,
    hcurve ▸ h00₁,
    (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm.trans
      (WeierstrassCurve.Affine.Point.equivOfEq hcurve), ?_, ?_, ?_, ?_⟩
  · have hfirst :
        (WeierstrassCurve.Affine.Point.equivVariableChange_noE W C₁).symm P =
          WeierstrassCurve.Affine.Point.some 0 0 h00₁ := by
      rw [← hmap₁]
      exact (WeierstrassCurve.Affine.Point.equivVariableChange_noE
        W C₁).symm_apply_apply _
    simp only [AddEquiv.trans_apply, hfirst,
      WeierstrassCurve.Affine.Point.equivOfEq_some]
  · rw [hΔ, hcurve]
    rfl
  · rw [hc₄, hcurve]
    rfl
  · have hc₆W : W.c₆ = (C₁ • W).c₆ := by
      rw [WeierstrassCurve.variableChange_c₆, hC₁]
      simp
    rw [hc₆W, hcurve]
    rfl

theorem threeNormal_hauptmodul_identity
    (a₁ a₃ : ℚ) (ha₃ : a₃ ≠ 0) :
    ((a₁ ^ 3 - 27 * a₃) / a₃ + 27) *
        ((a₁ ^ 3 - 27 * a₃) / a₃ + 3) ^ 3 *
        (threeNormalCurve a₁ a₃).Δ =
      (threeNormalCurve a₁ a₃).c₄ ^ 3 *
        ((a₁ ^ 3 - 27 * a₃) / a₃) := by
  rw [threeNormalCurve_Δ, threeNormalCurve_c₄]
  field_simp
  ring

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.ThreeNormalForm === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.TateBridge === -/
section
namespace X35

open Kubert WeierstrassCurve.Affine

private theorem normalize {W : WeierstrassCurve ℚ} {p : ℕ}
    (hp : Nat.Prime p) (hlt : 3 < p) {P : W.toAffine.Point} (hne : P ≠ 0) (h : p • P = 0) :
    ∃ (b c u : ℚ) (_ : u ≠ 0) (_ : b ≠ 0)
      (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0),
      p • Point.some 0 0 h00 = 0 ∧
      u^12*W.Δ = (tateNormalCurve b c).Δ ∧ u^4*W.c₄ = (tateNormalCurve b c).c₄ := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have ho := addOrderOf_eq_prime h hne
  have hl (m : ℕ) (hm : 0 < m) (hm' : m ≤ 3) : m • P ≠ 0 := by
    intro he
    have := Nat.le_of_dvd hm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he)
    omega
  have h2 : P + P ≠ 0 := by rw [← two_nsmul]; exact hl 2 (by decide) (by decide)
  have h3 : P + P + P ≠ 0 := by
    rw [show P+P+P = (3:ℕ) • P by abel]
    exact hl 3 (by decide) (by decide)
  obtain ⟨b,c,u,hu,hb,h00,e,hP,hD,hC,_⟩ := exists_tateNormalCurve_scaled W P h2 h3
  refine ⟨b,c,u,hu,hb,h00,?_,hD,hC⟩
  rw [← hP, ← map_nsmul, h, map_zero]

private theorem clear_j {x y u A B : ℚ} (hu : u ≠ 0)
    (he : A*(u^12*x) = B*(u^4*y)^3) : A*x = B*y^3 := by
  apply mul_left_cancel₀ (pow_ne_zero 12 hu)
  linear_combination he

private theorem five_Δ (b : ℚ) :
    (tateNormalCurve b b).Δ = b^5*(b^2-11*b-1) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, tateNormalCurve]
  ring

private theorem five_c₄ (b : ℚ) :
    (tateNormalCurve b b).c₄ = b^4 - 12*b^3 + 14*b^2 + 12*b + 1 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, tateNormalCurve]
  ring

private theorem five_parameter {W : WeierstrassCurve ℚ} (hΔ : W.Δ ≠ 0)
    {P : W.toAffine.Point} (hne : P ≠ 0) (h : (5:ℕ) • P = 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (a^2+10*a+5)^3*W.Δ = a*W.c₄^3 := by
  obtain ⟨b,c,u,hu,hb,h00,h5,hD,hC⟩ := normalize (by decide) (by decide) hne h
  obtain ⟨h₂,h2⟩ := two_nsmul_origin_coordinates b c hb h00
  obtain ⟨h₃,h3⟩ := three_nsmul_origin_coordinates b c hb h00
  have hbc : b = c := by
    apply (Point.X_eq_iff (h₁ := h₂) (h₂ := h₃)).mpr
    right
    rw [← h2, ← h3]
    apply eq_neg_of_add_eq_zero_left
    rw [← add_nsmul]
    exact h5
  subst c
  have hn : b^2-11*b-1 ≠ 0 := by
    intro hk
    apply mul_ne_zero (pow_ne_zero 12 hu) hΔ
    rw [hD, five_Δ, hk, mul_zero]
  refine ⟨(b^2-11*b-1)/b, div_ne_zero hn hb, clear_j hu ?_⟩
  rw [hD, hC, five_Δ, five_c₄]
  field_simp
  ring

private theorem seven_parameter {W : WeierstrassCurve ℚ} (hΔ : W.Δ ≠ 0)
    {P : W.toAffine.Point} (hne : P ≠ 0) (h : (7:ℕ) • P = 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (a^2+13*a+49)*(a^2+5*a+1)^3*W.Δ = a*W.c₄^3 := by
  obtain ⟨b,c,u,hu,hb,h00,h7,hD,hC⟩ := normalize (by decide) (by decide) hne h
  obtain ⟨hc,hr⟩ := orderSeven_tate_relation b c hb h00 (Point.some_ne_zero _) h7
  obtain ⟨d,hd0,hd1,rfl,rfl⟩ := orderSeven_parametrization b c hb hc hr
  have hn : d^3-8*d^2+5*d+1 ≠ 0 := by
    intro hk
    apply mul_ne_zero (pow_ne_zero 12 hu) hΔ
    rw [hD, orderSeven_Δ, hk, mul_zero]
  have hdd := mul_ne_zero hd0 (sub_ne_zero.mpr hd1)
  refine ⟨(d^3-8*d^2+5*d+1)/(d*(d-1)), div_ne_zero hn hdd, clear_j hu ?_⟩
  rw [hD, hC, orderSeven_Δ, orderSeven_c₄]
  field_simp [sub_ne_zero.mpr hd1]
  ring

private def step (b c : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  let m := p.2 / p.1
  let x := m^2 + (1-c)*m + b - p.1
  (x,b-(m+1-c)*x)

private def site (b c : ℚ) (n : ℕ) : ℚ × ℚ := (step b c)^[n] (b,b*c)

private theorem at_step (b c : ℚ) (p : ℚ × ℚ) (hp : p.1 ≠ 0) :
    step b c p = (tateNextX b c p.1 p.2, tateNextY b c p.1 p.2) := by
  refine Prod.ext rfl ?_
  simp only [step, tateNextY, tateNextX]
  field_simp
  ring

private theorem coordinates {b c : ℚ} (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (hx : ∀ i : ℕ, i ≤ 15 → (site b c i).1 ≠ 0) (n : ℕ) (hn : n ≤ 16) :
    ∃ h : (tateNormalCurve b c).toAffine.Nonsingular (site b c n).1 (site b c n).2,
      (n+2) • Point.some 0 0 h00 = Point.some (site b c n).1 (site b c n).2 h := by
  induction n with
  | zero => exact two_nsmul_origin_coordinates b c hb h00
  | succ n ih =>
    obtain ⟨hp,he⟩ := ih (by omega)
    have hpn := hx n (by omega)
    obtain ⟨hr,hr'⟩ := add_origin_coordinates b c _ _ hpn hp h00
    have hstep : site b c n.succ = step b c (site b c n) :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep, at_step _ _ _ hpn]
    refine ⟨hr, ?_⟩
    rw [show n.succ+2 = (n+2)+1 by omega, add_nsmul, he, one_nsmul]
    exact hr'

private theorem torsion {b c : ℚ} (hb : b ≠ 0)
    (h00 : (tateNormalCurve b c).toAffine.Nonsingular 0 0)
    (hx : ∀ i : ℕ, i ≤ 15 → (site b c i).1 ≠ 0)
    (hy : (site b c 15).1 = (site b c 16).1) :
    let P := Point.some 0 0 h00
    (35:ℕ) • P = 0 ∧ (5:ℕ) • P ≠ 0 ∧ (7:ℕ) • P ≠ 0 := by
  intro P
  obtain ⟨h15,e15⟩ := coordinates hb h00 hx 15 (by decide)
  obtain ⟨h16,e16⟩ := coordinates hb h00 hx 16 (by decide)
  have hm : (17:ℕ) • P = (18:ℕ) • P ∨ (17:ℕ) • P = -((18:ℕ) • P) := by
    change (15+2:ℕ) • P = (16+2:ℕ) • P ∨ (15+2:ℕ) • P = -((16+2:ℕ) • P)
    rw [e15, e16]
    exact Point.X_eq_iff.mp hy
  refine ⟨?_, ?_, ?_⟩
  · rcases hm with h | h
    · exfalso
      apply Point.some_ne_zero h00
      change P = 0
      calc
        P = (18:ℕ) • P - (17:ℕ) • P := by abel
        _ = 0 := by rw [h, sub_self]
    · rw [show (35:ℕ) = 17+18 by decide, add_nsmul, h, neg_add_cancel]
  · obtain ⟨h3,e3⟩ := coordinates hb h00 hx 3 (by decide)
    change (3+2:ℕ) • P ≠ 0
    rw [e3]
    exact Point.some_ne_zero h3
  · obtain ⟨h5,e5⟩ := coordinates hb h00 hx 5 (by decide)
    change (5+2:ℕ) • P ≠ 0
    rw [e5]
    exact Point.some_ne_zero h5

theorem parameters (b c : ℚ) :
    let W : WeierstrassCurve ℚ := ⟨1-c,-b,-b,0,0⟩
    b ≠ 0 → W.Δ ≠ 0 →
    let step : ℚ × ℚ → ℚ × ℚ := fun p =>
      let m := p.2 / p.1
      let x := m^2 + (1-c)*m + b - p.1
      (x,b-(m+1-c)*x)
    let X : ℕ → ℚ := fun i => ((step^[i]) (b,b*c)).1
    ((∀ i : ℕ, i ≤ 15 → X i ≠ 0) ∧ X 15 = X (15+1)) →
    ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ (a^2+10*a+5)^3*b = a*(b^2+13*b+49)*(b^2+5*b+1)^3 := by
  intro W hb hΔ step X he
  change (tateNormalCurve b c).Δ ≠ 0 at hΔ
  have h00 := tateNormalCurve_nonsingular_origin b c hb
  obtain ⟨h35,h5,h7⟩ := torsion hb h00 he.1 he.2
  obtain ⟨u,hu,eu⟩ := five_parameter hΔ h7 (by rw [← mul_smul]; exact h35)
  obtain ⟨v,hv,ev⟩ := seven_parameter hΔ h5 (by rw [← mul_smul]; exact h35)
  refine ⟨u,v,hu,hv,?_⟩
  apply mul_right_cancel₀ hΔ
  linear_combination v * eu - u * ev

end X35
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.TateBridge === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloClass === -/
section
namespace M25.Cyclo
noncomputable section

theorem filter_res {x y : ℤ} {w : O} {e : Fin 2} {j k : Fin 5}
    (hx : ¬ 5 ∣ x)
    (h : (x : O) + ξ*y = (1-ξ)^e.val * ξ^j.val * (1+ξ)^k.val * w^5) :
    (e = 0 ∧ j = 0 ∧ k = 0 ∧ 5 ∣ y) ∨
    (e = 0 ∧ j = 0 ∧ k = 1 ∧ 5 ∣ x-y) ∨
    (e = 1 ∧ j = 0 ∧ k = 0) := by
  obtain ⟨r,ha,hb,hc,hd⟩ := rep_dvd h
  have hr : ¬5 ∣ r := fun ht => hx (by
    have hv := dvd_mul_of_dvd_left ht (rep e j k).a
    convert dvd_add ha hv using 1
    ring)
  have hp : Prime (5:ℤ) := by norm_num
  have hm := rep_test e j k ⟨(hp.dvd_or_dvd hc).resolve_left hr,
    (hp.dvd_or_dvd hd).resolve_left hr⟩
  unfold good at hm
  rcases hm with ⟨he,hj,hk⟩ | ⟨he,hj,hk⟩ | ⟨he,hj,hk⟩ | ⟨he,hj,hk⟩
  · left
    refine ⟨Fin.ext he,Fin.ext hj,Fin.ext hk,?_⟩
    have ht : (rep e j k).b = 0 := by rw [he,hj,hk];rfl
    simpa only [ht,mul_zero,sub_zero] using hb
  · have ht : (rep e j k).a = 0 := by rw [he,hj,hk];rfl
    exact (hx (by simpa only [ht,mul_zero,sub_zero] using ha)).elim
  · right; left
    refine ⟨Fin.ext he,Fin.ext hj,Fin.ext hk,?_⟩
    have ht : (rep e j k).b = (rep e j k).a := by rw [he,hj,hk];rfl
    rw [ht] at hb
    convert dvd_sub ha hb using 1
    ring
  · exact Or.inr (Or.inr ⟨Fin.ext he,Fin.ext hj,Fin.ext hk⟩)

def tag (n : Fin 5 × Fin 5) : Oˣ := rootU^n.1.val * plusU^n.2.val

def cls (n : Fin 5 × Fin 5) : Quint := ↑(tag n)

theorem cls_one {n : Fin 5 × Fin 5} (h : cls n = 1) : n = (0,0) := by
  obtain ⟨b,hb⟩ := (QuotientGroup.eq_one_iff (tag n)).mp h
  change b^5 = tag n at hb
  have he : (↑(1:ℤ) : O) + ξ*↑(0:ℤ) = (1-ξ)^(0:Fin 2).val * ξ^n.1.val *
      (1+ξ)^n.2.val * (((b⁻¹:Oˣ):O))^5 := by
    have ha : tag n * (b⁻¹)^5 = 1 := by rw [← hb, inv_pow, mul_inv_cancel]
    have hh := congrArg (fun v : Oˣ => (v:O)) ha
    simp only [tag, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] at hh
    norm_num
    exact hh.symm
  rcases filter_res (by decide : ¬(5:ℤ) ∣ 1) he with ⟨_,h1,h2,_⟩|⟨_,_,_,hdiv⟩|⟨h0,_⟩
  · exact Prod.ext h1 h2
  · norm_num at hdiv
  · exact absurd h0 (by decide)

private theorem mod_exp (u : Oˣ) (n : ℕ) : (u : Quint)^n = (u : Quint)^(n % 5) := by
  have hu : (u : Quint)^5 = 1 := by
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
  conv_lhs => rw [← Nat.mod_add_div n 5]
  rw [pow_add, pow_mul, hu, one_pow, mul_one]

theorem cls_add (m n : Fin 5 × Fin 5) : cls (m+n) = cls m * cls n := by
  simp only [cls, tag, Prod.fst_add, Prod.snd_add, Fin.val_add,
    QuotientGroup.mk_mul, QuotientGroup.mk_pow]
  rw [← mod_exp, ← mod_exp, pow_add, pow_add]
  exact congrArg (fun z : Oˣ => (z : Quint)) (mul_mul_mul_comm
    (rootU^m.1.val) (rootU^n.1.val) (plusU^m.2.val) (plusU^n.2.val))

theorem cls_inj : Function.Injective cls := by
  intro m n h
  apply sub_eq_zero.mp
  apply cls_one
  rw [sub_eq_add_neg, cls_add, h, ← cls_add, add_neg_cancel]
  change ((rootU^0 * plusU^0 : Oˣ) : Quint) = 1
  rw [pow_zero, pow_zero, one_mul]
  rfl

theorem class_normal (u : Oˣ) :
    ∃ (j k : Fin 5) (z : O), (u:O) = ξ^j.val * (1+ξ)^k.val * z^5 := by
  classical
  haveI : Finite Quint := Nat.finite_of_card_ne_zero (by rw [quint_card]; decide)
  letI : Fintype Quint := Fintype.ofFinite _
  have hb : Function.Bijective cls := by
    apply (Fintype.bijective_iff_injective_and_card cls).mpr
    exact ⟨cls_inj, by rw [← Nat.card_eq_fintype_card (α := Quint),quint_card];simp⟩
  obtain ⟨n,h⟩ := hb.2 ↑u
  obtain ⟨b,he⟩ := QuotientGroup.eq.mp h
  change b^5 = (tag n)⁻¹*u at he
  have heq : u = tag n * b^5 := by rw [he, mul_inv_cancel_left]
  refine ⟨n.1,n.2,(b:O),?_⟩
  rw [heq, tag, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  rfl

end
end M25.Cyclo
end

/- === END Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CycloClass === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurThirteenRationalLocus.UnitClasses === -/
section
namespace X13
open NumberField Polynomial
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {θ i : 𝓞 K}

private def nameElt (θ : 𝓞 K) : Option (Fin 7) → 𝓞 K
  | none => 0
  | some n => θ ^ n.val

private theorem label_inj (hd : Module.finrank ℚ K = 6) (hi : i^2 = -1)
    (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0) :
    Function.Injective (fun n => Ideal.Quotient.mk (J i) (nameElt θ n)) := by
  haveI := J_max hd hi ht
  letI : Field (𝓞 K ⧸ J i) := Ideal.Quotient.field _
  let q := Ideal.Quotient.mk (J i)
  have ht2 : (2 : 𝓞 K ⧸ J i) = 0 := by
    simpa only [map_ofNat] using (show q 2 = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (two_mem_J hi))
  have hc := cubic_map q ht2 ht
  have ho := cubic_order ht2 hc
  have hx : q θ ≠ 0 := by
    intro h
    rw [h] at hc
    norm_num at hc
  intro u v he
  change q (nameElt θ u) = q (nameElt θ v) at he
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some k =>
      simp only [nameElt, map_zero, map_pow] at he
      exact ((pow_ne_zero _ hx) he.symm).elim
  | some j =>
    cases v with
    | none =>
      simp only [nameElt, map_zero, map_pow] at he
      exact ((pow_ne_zero _ hx) he).elim
    | some k =>
      simp only [nameElt, map_pow] at he
      have hj : j.val ∈ Set.Iio (orderOf (q θ)) := by rw [ho]; exact j.isLt
      have hk : k.val ∈ Set.Iio (orderOf (q θ)) := by rw [ho]; exact k.isLt
      exact congrArg some (Fin.ext (pow_injOn_Iio_orderOf hj hk he))

private theorem class_eq_red (hd : Module.finrank ℚ K = 6) (hi : i^2 = -1)
    (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0) (x y : (𝓞 K)ˣ)
    (h : (x : Units.modPow (𝓞 K) 2) = (y : Units.modPow (𝓞 K) 2)) :
    cell2 (x : 𝓞 K)^7 = cell2 (y : 𝓞 K)^7 := by
  obtain ⟨z,hz⟩ := QuotientGroup.eq.mp h
  change z^2 = x⁻¹*y at hz
  have hy : y = x*z^2 := by rw [hz, mul_inv_cancel_left]
  rw [hy, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
    mul_pow, ← pow_mul, show 2*7 = 14 by decide, unit_fourteen hd hi ht z, mul_one]

/-- The residue after taking seventh powers detects the square class of a unit. -/
theorem square_of_residue (hm : minpoly ℚ (θ : K) = F) (hd : Module.finrank ℚ K = 6)
    (hi : i^2 = -1) (ht : θ^3+θ^2-2*θ-1+2*i*θ*(θ+1)=0)
    (hl : ∀ n : ℕ, ∃ e : (𝓞 K)ˣ,
        cell2 (e : 𝓞 K)^7 = 1 + cell2 (1+i) * cell2 (θ^n))
    (ε : (𝓞 K)ˣ) (hε : cell2 (ε : 𝓞 K)^7 = 1) :
    ∃ b : (𝓞 K)ˣ, b^2 = ε := by
  classical
  choose g hg using hl
  let e : Option (Fin 7) → (𝓞 K)ˣ := fun n => n.elim 1 (fun a => g a.val)
  have he : ∀ n, cell2 (e n : 𝓞 K)^7 = 1 + cell2 (1+i)*cell2 (nameElt θ n) := by
    intro n
    cases n with
    | none => simp [e, nameElt]
    | some n => exact hg n.val
  let f : Option (Fin 7) → Units.modPow (𝓞 K) 2 := fun n => ↑(e n)
  have hinj : Function.Injective f := by
    intro m n h
    have heq := class_eq_red hd hi ht (e m) (e n) h
    rw [he, he] at heq
    exact label_inj hd hi ht (red2_cancel hi (add_left_cancel heq))
  haveI : Finite (Units.modPow (𝓞 K) 2) :=
    Nat.finite_of_card_ne_zero (by rw [sqIndex hm hd]; decide)
  letI : Fintype (Units.modPow (𝓞 K) 2) := Fintype.ofFinite _
  have hbij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨hinj, by rw [← Nat.card_eq_fintype_card (α := Units.modPow (𝓞 K) 2),
      sqIndex hm hd]; simp⟩
  obtain ⟨n,hn⟩ := hbij.2 (ε : Units.modPow (𝓞 K) 2)
  have hs : cell2 (e n : 𝓞 K)^7 = cell2 (e none : 𝓞 K)^7 := by
    rw [class_eq_red hd hi ht (e n) ε hn, hε]
    simp [e]
  rw [he, he] at hs
  have hnone : n = none := label_inj hd hi ht (red2_cancel hi (add_left_cancel hs))
  rw [hnone] at hn
  have hone : (ε : Units.modPow (𝓞 K) 2) = 1 := hn.symm
  exact (QuotientGroup.eq_one_iff ε).mp hone

end
end X13
end

/- === END Conjectures.CenterManuscripts.MazurThirteenRationalLocus.UnitClasses === -/
