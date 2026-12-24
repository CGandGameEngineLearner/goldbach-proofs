import Mathlib

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/


/- Adapted from Vilin97/MazurTheorem 9327963d4ec14fba49c7b14b004fd00707ffc2e9
MazurTorsion/NumberTheory/XOneFourteenDescent.lean by Vasily Ilin.
The squareclass computation and reverse doubling are specialized to rational
coordinates. The final denominator descent replaces the group argument. -/

namespace MazurTorsion.XOneFourteen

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

/-- The primitive quartic attached to the dual squareclass `-1` has no
integer point. -/
theorem no_dual_neg_one_class
    (m n w : ℤ) (hcoprime : IsCoprime m n) :
    w ^ 2 ≠ -m ^ 4 + 22 * m ^ 2 * n ^ 2 + 7 * n ^ 4 := by
  intro h
  apply neg_one_mod_sixteen_obstruction
    (m : ZMod 16) (n : ZMod 16) (w : ZMod 16)
    (primitive_not_both_even hcoprime)
  simpa using congrArg (fun z : ℤ ↦ (z : ZMod 16)) h

/-- The primitive quartic attached to the dual squareclass `7` has no
integer point. -/
theorem no_dual_seven_class
    (m n w : ℤ) (hcoprime : IsCoprime m n) :
    w ^ 2 ≠ 7 * m ^ 4 + 22 * m ^ 2 * n ^ 2 - n ^ 4 := by
  intro h
  apply seven_mod_sixteen_obstruction
    (m : ZMod 16) (n : ZMod 16) (w : ZMod 16)
    (primitive_not_both_even hcoprime)
  simpa using congrArg (fun z : ℤ ↦ (z : ZMod 16)) h

/-- Rational denominator-cleared form of `no_dual_neg_one_class`. -/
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

/-- Rational denominator-cleared form of `no_dual_seven_class`. -/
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

lemma common_divisor_dual_dvd_seven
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

/-- On the dual `X₁(14)` curve, every nonzero abscissa initially has one
of the four squareclasses `1`, `-1`, `7`, and `-7`. -/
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

/-- The two impossible squareclasses are removed: a rational point on the
dual curve has abscissa a square or `-7` times a square. -/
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

lemma common_divisor_curve_dvd_thirty_two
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

/-- Every nonzero abscissa on the original curve has squareclass `1` or
`2`. -/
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

lemma lift
    {U V : ℚ} (hU0 : U ≠ 0)
    (hcurve : V ^ 2 = U * (U ^ 2 - 11 * U + 32))
    (hUSquare : IsSquare U) :
    ∃ X v : ℚ, 0 < X ∧ v ≠ 0 ∧ IsSquare X ∧
      X ^ 2 + 22 * X - 7 = 4 * U * X ∧
      X * v = v ^ 2 - 11 * v + 32 := by
  obtain ⟨s, hs⟩ := hUSquare
  have hU : U = s ^ 2 := by
    simpa [pow_two] using hs
  have hs0 : s ≠ 0 := by
    intro hs
    rw [hs] at hU
    norm_num at hU
    exact hU0 hU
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
  refine ⟨X,v,?_,hv0,⟨q,by simpa [pow_two] using hXq⟩,hfactor,hXv⟩
  rw [hXq]
  exact sq_pos_of_ne_zero hq0

/- In the two reverse maps the common factors of the projective
   coordinates divide 7 and 32. Suppose t = m/n is the chosen square
   preimage. If n is at least the denominator of U, these two bounds give
   m (m^2 - 11 m n + 32 n^2) ≤ 7 * 32^2. Completing the square both ways
   bounds m by 50 and n by 64. Both coordinates are squares. -/

private lemma primitive_scale {a b x y c : ℤ}
    (hb : 0 < b) (hy : 0 < y) (hc : 0 < c)
    (hcop : IsCoprime a b) (he : a * y = b * x)
    (h : ∀ d : ℤ, d ∣ y → d ∣ x → d ∣ c) :
    ∃ k : ℤ, 0 < k ∧ k ≤ c ∧ y = b * k ∧ x = a * k := by
  have hd : b ∣ y := hcop.symm.dvd_of_dvd_mul_left ⟨x, he⟩
  obtain ⟨k, hk⟩ := hd
  have h' : x = a * k := by
    apply mul_left_cancel₀ hb.ne'
    rw [← he, hk]
    ring
  refine ⟨k, pos_of_mul_pos_right (hk ▸ hy : 0 < b * k) hb.le, ?_,hk,h'⟩
  exact Int.le_of_dvd hc (h k ⟨b,by rw [hk,mul_comm]⟩ ⟨a,by rw [h',mul_comm]⟩)

private lemma fourden (U : ℚ) : ((4 * U).den : ℤ) ≤ U.den := by
  have e : (4*U).num * (U.den:ℤ) = (4*U).den * (4*U.num) := by
    have e' : (((4*U).num:ℤ) : ℚ) * U.den = ((4*U).den:ℚ) * (4*(U.num:ℚ)) := by
      rw [← (4*U).den_mul_eq_num, ← U.den_mul_eq_num]
      ring
    exact_mod_cast e'
  apply Int.le_of_dvd (by exact_mod_cast U.den_pos)
  exact (Rat.isCoprime_num_den _).symm.dvd_of_dvd_mul_left ⟨_,e⟩

private lemma bound_int {m n A B C D : ℤ}
    (hm : 0 < m) (hn : 0 < n) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hmn : IsCoprime m n) (hAB : IsCoprime A B) (hCD : IsCoprime C D)
    (hl : A * (m*n) = B * (m^2-11*m*n+32*n^2))
    (hr : C * (A*B) = D * (A^2+22*A*B-7*B^2))
    (hle : D ≤ n) :
    m ≤ 50 ∧ n ≤ 64 := by
  obtain ⟨k,hk,hku,hy,hx⟩ :=
    primitive_scale hB (mul_pos hm hn) (show (0:ℤ) < 32 by decide) hAB hl
      (fun _ => common_divisor_curve_dvd_thirty_two hmn)
  obtain ⟨l,hl',hlu,hy',_⟩ :=
    primitive_scale hD (mul_pos hA hB) (show (0:ℤ) < 7 by decide) hCD hr
      (fun _ => common_divisor_dual_dvd_seven hAB)
  have hprod : m * (m^2-11*m*n+32*n^2) ≤ 7168 := by
    apply le_of_mul_le_mul_left _ hn
    calc
      _ = (m*n) * (m^2-11*m*n+32*n^2) := by ring
      _ = k^2*(D*l) := by rw [hy,hx,← hy'];ring
      _ ≤ (32:ℤ)^2*(n*7) := by gcongr
      _ = _ := by ring
  have hq : 7*m^2 ≤ 128 * (m^2-11*m*n+32*n^2) := by
    nlinarith [sq_nonneg (11*m-64*n)]
  have hr' : 7*n^2 ≤ 4 * (m^2-11*m*n+32*n^2) := by
    nlinarith [sq_nonneg (2*m-11*n)]
  constructor
  · by_contra! hm'
    have hlo : (51:ℤ)^3 ≤ m^3 := by gcongr; omega
    nlinarith [mul_le_mul_of_nonneg_left hq hm.le]
  · by_contra! hn'
    have hlo : (65:ℤ)^2 ≤ n^2 := by gcongr; omega
    have hq' : 0 ≤ m^2-11*m*n+32*n^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) hq']

set_option maxHeartbeats 1500000 in
private lemma small_check :
    ∀ i : Fin 8, ∀ j : Fin 9,
    0 < i.val → 0 < j.val →
    IsSquare ((i.val:ℤ)^4 - 11*i.val^2*j.val^2 + 32*j.val^4) →
    (i.val:ℤ)^2 = 4 * (j.val:ℤ)^2 := by
  decide +kernel

private lemma cleared_quad {X v : ℚ} (h : X * v = v^2 - 11*v + 32) :
    X.num * (v.num * (v.den:ℤ)) =
      X.den * (v.num^2 - 11*v.num*v.den + 32*(v.den:ℤ)^2) := by
  have hx : X = (X.num:ℚ) / X.den := X.num_div_den.symm
  have hv : v = (v.num:ℚ) / v.den := v.num_div_den.symm
  rw [hx,hv] at h
  have H : (X.den:ℚ) ≠ 0 := by exact_mod_cast X.den_ne_zero
  have H' : (v.den:ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  field_simp at h
  have aux : (X.num:ℚ) * (v.num * (v.den:ℚ)) =
      X.den * ((v.num:ℚ)^2 - 11*v.num*v.den + 32*(v.den:ℚ)^2) := by
    linear_combination h
  exact_mod_cast aux

private lemma cleared_dual {W X : ℚ} (h : X^2 + 22*X - 7 = W*X) :
    W.num * (X.num * (X.den:ℤ)) =
      W.den * (X.num^2 + 22*X.num*X.den - 7*(X.den:ℤ)^2) := by
  have hx : X = (X.num:ℚ) / X.den := X.num_div_den.symm
  have hw : W = (W.num:ℚ) / W.den := W.num_div_den.symm
  rw [hw,hx] at h
  have H : (X.den:ℚ) ≠ 0 := by exact_mod_cast X.den_ne_zero
  have H' : (W.den:ℚ) ≠ 0 := by exact_mod_cast W.den_ne_zero
  field_simp at h
  have aux : (W.num:ℚ) * (X.num * (X.den:ℚ)) =
      W.den * ((X.num:ℚ)^2 + 22*X.num*X.den - 7*(X.den:ℚ)^2) := by
    linear_combination -h
  exact_mod_cast aux

private lemma sq_quad {v X : ℚ} (hv : IsSquare v) (hX : IsSquare X)
    (h : X * v = v^2 - 11*v + 32) :
    IsSquare (v.num^2 - 11*v.num*v.den + 32*(v.den:ℤ)^2) := by
  apply Rat.isSquare_intCast_iff.mp
  push_cast
  have h' : (v.num:ℚ)^2 - 11*v.num*v.den + 32*(v.den:ℚ)^2 =
      (X * v) * ((v.den:ℚ) * v.den) := by
    rw [h,← v.den_mul_eq_num]
    ring
  rw [h']
  exact (hX.mul hv).mul ⟨_,rfl⟩

private lemma small_point {v : ℚ} (h0 : v ≠ 0) (hvsq : IsSquare v)
    (hm : v.num ≤ 50) (hn : (v.den:ℤ) ≤ 64)
    (hD : IsSquare (v.num^2 - 11*v.num*v.den + 32*(v.den:ℤ)^2)) :
    v = 4 := by
  obtain ⟨s,hs⟩ := hvsq
  rw [← pow_two] at hs
  let i := s.num.natAbs
  let j := s.den
  have hi : v.num = (i:ℤ)^2 := by rw [hs,Rat.num_pow];exact (Int.natAbs_sq _).symm
  have hj : (v.den:ℤ) = (j:ℤ)^2 := by rw [hs,Rat.den_pow];simp [j]
  rw [hi] at hm
  rw [hj] at hn
  have hi0 : 0 < i := by
    by_contra! hi'
    exact Rat.num_ne_zero.mpr h0 (by rw [hi,show i = 0 by omega];norm_num)
  have hj0 : 0 < j := s.den_pos
  have hilt : i < 8 := by
    by_contra! h'
    have hh : (8:ℤ) ≤ (i:ℤ) := by omega
    nlinarith
  have hjlt : j < 9 := by
    by_contra! h'
    have hh : (9:ℤ) ≤ (j:ℤ) := by omega
    nlinarith
  rw [hi,hj,← pow_mul,← pow_mul] at hD
  have hv : v.num = 4 * (v.den:ℤ) := by
    rw [hi,hj]
    exact small_check ⟨i,hilt⟩ ⟨j,hjlt⟩ hi0 hj0 hD
  rw [← v.num_div_den, hv]
  push_cast
  have hne : (v.den:ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  field_simp

private lemma square_preimage {X v : ℚ} (h0 : v ≠ 0) (hX : IsSquare X)
    (h : X*v = v^2 - 11*v + 32) :
    ∃ t : ℚ, t ≠ 0 ∧ IsSquare t ∧ X*t = t^2 - 11*t + 32 := by
  obtain ⟨q,hq⟩ := hX
  have hV : (q*v)^2 = v*(v^2 - 11*v + 32) := by
    rw [← h, hq]
    ring
  rcases curve_abscissa_isSquare_or_two h0 hV with hs | ⟨z,hz⟩
  · exact ⟨v,h0,hs,h⟩
  have hz0 : z ≠ 0 := by
    intro bad
    exact h0 (by rw [hz,bad];ring)
  refine ⟨32/v,div_ne_zero (by norm_num) h0,⟨4/z,?_⟩,?_⟩
  · rw [hz]
    field_simp
    ring
  · field_simp
    linear_combination h

private lemma square_only {U V : ℚ} (h0 : U ≠ 0)
    (hP : V^2 = U*(U^2-11*U+32)) (hS : IsSquare U) : U = 4 := by
  generalize hu : U.den = n
  induction n using Nat.strong_induction_on generalizing U V with
  | ind n ih =>
    obtain ⟨X,v,hXp,hv0,hXs,hr,hl⟩ := lift h0 hP hS
    obtain ⟨t,ht0,hts,hl'⟩ := square_preimage hv0 hXs hl
    have ht : t = 4 := by
      by_cases hlt : t.den < n
      · obtain ⟨q,hq⟩ := hXs
        have htP : (q*t)^2 = t*(t^2-11*t+32) := by
          rw [← hl', hq]
          ring
        exact ih _ hlt ht0 htP hts rfl
      · have htp : 0 < t := by
          obtain ⟨v,hv⟩ := hts
          exact lt_of_le_of_ne (by rw [hv];exact mul_self_nonneg _) ht0.symm
        have hle : ((4 * U).den:ℤ) ≤ t.den :=
          (fourden U).trans (by omega)
        obtain ⟨hm,hn⟩ := bound_int
          (Rat.num_pos.mpr htp) (by exact_mod_cast t.den_pos)
          (Rat.num_pos.mpr hXp) (by exact_mod_cast X.den_pos)
          (by exact_mod_cast (4*U).den_pos)
          (Rat.isCoprime_num_den t) (Rat.isCoprime_num_den X)
          (Rat.isCoprime_num_den (4*U)) (cleared_quad hl') (cleared_dual hr) hle
        exact small_point ht0 hts hm hn (sq_quad hts hXs hl')
    rw [ht] at hl'
    have he : X = 1 := by linarith
    rw [he] at hr
    linarith

end MazurTorsion.XOneFourteen

open MazurTorsion.XOneFourteen in
theorem Conjectures.CenterManuscripts.MazurFourteenRationalLocus : (by
  classical
  exact ∀ x y : ℚ, y^2 = x*(x^2-11*x+32) → x = 0 ∨ x = 4 ∨ x = 8) := by
  intro U V hP
  by_cases h0 : U = 0
  · exact Or.inl h0
  right
  rcases curve_abscissa_isSquare_or_two h0 hP with hs | ⟨z,hz⟩
  · exact Or.inl (square_only h0 hP hs)
  right
  have hz0 : z ≠ 0 := by
    intro bad
    exact h0 (by rw [hz,bad];ring)
  have hs : IsSquare (32/U) := by
    refine ⟨4/z,?_⟩
    rw [hz]
    field_simp
    ring
  have hQ : (32*V/U^2)^2 = (32/U)*((32/U)^2-11*(32/U)+32) := by
    field_simp
    linear_combination hP
  have h' := square_only (div_ne_zero (by norm_num) h0) hQ hs
  field_simp at h'
  linarith
