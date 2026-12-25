import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U03
import Conjectures.CenterManuscripts.MazurCompositeExclusions.IntegralReduction
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U09
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U15
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U30
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U31
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U59

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB04.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.XOneFifteenDescent === -/
section
namespace MazurTorsion.XOneFifteen

def curve : WeierstrassCurve ℚ :=
  ⟨0, -7, 0, 16, 0⟩

def dualCurve : WeierstrassCurve ℚ :=
  ⟨0, 14, 0, -15, 0⟩

private instance curve_isElliptic : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private instance dualCurve_isElliptic : dualCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [dualCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem modular_equation_iff_curve_equation (s t : ℚ) :
    s ^ 2 + s * t + s = t ^ 3 + t ^ 2 ↔
      (4 * (2 * s + t + 1)) ^ 2 =
        (4 * (t + 1)) *
          ((4 * (t + 1)) ^ 2 - 7 * (4 * (t + 1)) + 16) := by
  constructor
  · intro h
    linear_combination 64 * h
  · intro h
    linear_combination (1 / 64 : ℚ) * h

theorem to_curve_equation
    {s t : ℚ} (h : s ^ 2 + s * t + s = t ^ 3 + t ^ 2) :
    (4 * (2 * s + t + 1)) ^ 2 =
      (4 * (t + 1)) *
        ((4 * (t + 1)) ^ 2 - 7 * (4 * (t + 1)) + 16) :=
  (modular_equation_iff_curve_equation s t).mp h

private abbrev redTwo : ZMod 16 →+* ZMod 2 :=
  ZMod.castHom (by norm_num : 2 ∣ 16) (ZMod 2)

private lemma curve_two_mod_sixteen_obstruction :
    ∀ m n w : ZMod 16,
      (redTwo m ≠ 0 ∨ redTwo n ≠ 0) →
        w ^ 2 ≠
          2 * m ^ 4 - 7 * m ^ 2 * n ^ 2 + 8 * n ^ 4 := by
  decide

private lemma dual_neg_one_mod_sixteen_obstruction :
    ∀ m n w : ZMod 16,
      (redTwo m ≠ 0 ∨ redTwo n ≠ 0) →
        w ^ 2 ≠
          -m ^ 4 + 14 * m ^ 2 * n ^ 2 + 15 * n ^ 4 := by
  decide

private lemma dual_three_mod_sixteen_obstruction :
    ∀ m n w : ZMod 16,
      (redTwo m ≠ 0 ∨ redTwo n ≠ 0) →
        w ^ 2 ≠
          3 * m ^ 4 + 14 * m ^ 2 * n ^ 2 - 5 * n ^ 4 := by
  decide

private lemma dual_neg_five_mod_sixteen_obstruction :
    ∀ m n w : ZMod 16,
      (redTwo m ≠ 0 ∨ redTwo n ≠ 0) →
        w ^ 2 ≠
          -5 * m ^ 4 + 14 * m ^ 2 * n ^ 2 + 3 * n ^ 4 := by
  decide

private lemma dual_fifteen_mod_sixteen_obstruction :
    ∀ m n w : ZMod 16,
      (redTwo m ≠ 0 ∨ redTwo n ≠ 0) →
        w ^ 2 ≠
          15 * m ^ 4 + 14 * m ^ 2 * n ^ 2 - n ^ 4 := by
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

theorem no_curve_two_class
    (m n w : ℤ) (hcoprime : IsCoprime m n) :
    w ^ 2 ≠ 2 * m ^ 4 - 7 * m ^ 2 * n ^ 2 + 8 * n ^ 4 := by
  intro h
  apply curve_two_mod_sixteen_obstruction
    (m : ZMod 16) (n : ZMod 16) (w : ZMod 16)
    (primitive_not_both_even hcoprime)
  simpa using congrArg (fun z : ℤ ↦ (z : ZMod 16)) h

theorem no_dual_neg_one_class
    (m n w : ℤ) (hcoprime : IsCoprime m n) :
    w ^ 2 ≠ -m ^ 4 + 14 * m ^ 2 * n ^ 2 + 15 * n ^ 4 := by
  intro h
  apply dual_neg_one_mod_sixteen_obstruction
    (m : ZMod 16) (n : ZMod 16) (w : ZMod 16)
    (primitive_not_both_even hcoprime)
  simpa using congrArg (fun z : ℤ ↦ (z : ZMod 16)) h

theorem no_dual_three_class
    (m n w : ℤ) (hcoprime : IsCoprime m n) :
    w ^ 2 ≠ 3 * m ^ 4 + 14 * m ^ 2 * n ^ 2 - 5 * n ^ 4 := by
  intro h
  apply dual_three_mod_sixteen_obstruction
    (m : ZMod 16) (n : ZMod 16) (w : ZMod 16)
    (primitive_not_both_even hcoprime)
  simpa using congrArg (fun z : ℤ ↦ (z : ZMod 16)) h

theorem no_dual_neg_five_class
    (m n w : ℤ) (hcoprime : IsCoprime m n) :
    w ^ 2 ≠ -5 * m ^ 4 + 14 * m ^ 2 * n ^ 2 + 3 * n ^ 4 := by
  intro h
  apply dual_neg_five_mod_sixteen_obstruction
    (m : ZMod 16) (n : ZMod 16) (w : ZMod 16)
    (primitive_not_both_even hcoprime)
  simpa using congrArg (fun z : ℤ ↦ (z : ZMod 16)) h

theorem no_dual_fifteen_class
    (m n w : ℤ) (hcoprime : IsCoprime m n) :
    w ^ 2 ≠ 15 * m ^ 4 + 14 * m ^ 2 * n ^ 2 - n ^ 4 := by
  intro h
  apply dual_fifteen_mod_sixteen_obstruction
    (m : ZMod 16) (n : ZMod 16) (w : ZMod 16)
    (primitive_not_both_even hcoprime)
  simpa using congrArg (fun z : ℤ ↦ (z : ZMod 16)) h

private lemma no_quartic_rat_of_no_int
    (a b c : ℤ)
    (hno :
      ∀ m n w : ℤ, IsCoprime m n →
        w ^ 2 ≠ a * m ^ 4 + b * m ^ 2 * n ^ 2 + c * n ^ 4)
    (z q : ℚ) :
    q ^ 2 ≠ (a : ℚ) * z ^ 4 + (b : ℚ) * z ^ 2 + c := by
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
        (((a * m ^ 4 + b * m ^ 2 * n ^ 2 + c * n ^ 4 : ℤ) : ℚ)) := by
    rw [hz] at h
    field_simp [hn] at h
    calc
      (q * n ^ 2) ^ 2 = q ^ 2 * n ^ 4 := by ring
      _ = (a : ℚ) * (m : ℚ) ^ 4 +
          (b : ℚ) * (m : ℚ) ^ 2 * n ^ 2 +
          (c : ℚ) * n ^ 4 := by nlinarith [h]
      _ =
          (((a * m ^ 4 + b * m ^ 2 * n ^ 2 + c * n ^ 4 : ℤ) : ℚ)) := by
        push_cast
        ring
  have hsquare :
      IsSquare
        (((a * m ^ 4 + b * m ^ 2 * n ^ 2 + c * n ^ 4 : ℤ) : ℚ)) :=
    ⟨q * n ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨w, hw⟩ := Rat.isSquare_intCast_iff.mp hsquare
  exact hno m n w
    (by simpa [m, n] using Rat.isCoprime_num_den z)
    (by simpa [pow_two] using hw.symm)

theorem no_curve_two_class_rat (z q : ℚ) :
    q ^ 2 ≠ 2 * z ^ 4 - 7 * z ^ 2 + 8 := by
  convert
    no_quartic_rat_of_no_int 2 (-7) 8
      (fun m n w h ↦ by
        convert no_curve_two_class m n w h using 1
        all_goals ring) z q
      using 1
  all_goals ring

theorem no_dual_neg_one_class_rat (z q : ℚ) :
    q ^ 2 ≠ -z ^ 4 + 14 * z ^ 2 + 15 := by
  convert
    no_quartic_rat_of_no_int (-1) 14 15
      (fun m n w h ↦ by
        convert no_dual_neg_one_class m n w h using 1
        all_goals ring) z q
      using 1
  all_goals ring

theorem no_dual_three_class_rat (z q : ℚ) :
    q ^ 2 ≠ 3 * z ^ 4 + 14 * z ^ 2 - 5 := by
  convert
    no_quartic_rat_of_no_int 3 14 (-5)
      (fun m n w h ↦ by
        convert no_dual_three_class m n w h using 1
        all_goals ring) z q
      using 1
  all_goals ring

theorem no_dual_neg_five_class_rat (z q : ℚ) :
    q ^ 2 ≠ -5 * z ^ 4 + 14 * z ^ 2 + 3 := by
  simpa using
    no_quartic_rat_of_no_int (-5) 14 3 no_dual_neg_five_class z q

theorem no_dual_fifteen_class_rat (z q : ℚ) :
    q ^ 2 ≠ 15 * z ^ 4 + 14 * z ^ 2 - 1 := by
  convert
    no_quartic_rat_of_no_int 15 14 (-1)
      (fun m n w h ↦ by
        convert no_dual_fifteen_class m n w h using 1
        all_goals ring) z q
      using 1
  all_goals ring

private lemma common_divisor_dual_dvd_fifteen
    {m n d : ℤ} (hcoprime : IsCoprime m n)
    (hA : d ∣ m * n)
    (hB : d ∣ m ^ 2 + 14 * m * n - 15 * n ^ 2) :
    d ∣ 15 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hm3 : d ∣ m ^ 3 := by
    refine ⟨m * b - (14 * m - 15 * n) * a, ?_⟩
    linear_combination m * hb - (14 * m - 15 * n) * ha
  have h15n3 : d ∣ 15 * n ^ 3 := by
    refine ⟨(m + 14 * n) * a - n * b, ?_⟩
    linear_combination (m + 14 * n) * ha - n * hb
  have hcoprimePowers : IsCoprime (m ^ 3) (n ^ 3) :=
    hcoprime.pow
  have hcoprimeDN : IsCoprime d (n ^ 3) :=
    hcoprimePowers.of_isCoprime_of_dvd_left hm3
  exact hcoprimeDN.dvd_of_dvd_mul_right
    (by simpa [mul_comm] using h15n3)

private lemma squareclass_of_gcd_dvd_fifteen
    {A B C : ℤ} (hA0 : A ≠ 0) (hprod : A * B = C ^ 2)
    (hgcd : GCDMonoid.gcd A B ∣ (15 : ℤ)) :
    ∃ z : ℤ,
      A = z ^ 2 ∨ A = -z ^ 2 ∨
        A = 3 * z ^ 2 ∨ A = -3 * z ^ 2 ∨
          A = 5 * z ^ 2 ∨ A = -5 * z ^ 2 ∨
            A = 15 * z ^ 2 ∨ A = -15 * z ^ 2 := by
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
  have hgabs : g.natAbs ∣ 15 := by
    simpa using Int.natAbs_dvd_natAbs.mpr hgcd
  have hgleNat : g.natAbs ≤ 15 :=
    Nat.le_of_dvd (by norm_num) hgabs
  have hgle : g ≤ 15 := by
    have hgleCast : (g.natAbs : ℤ) ≤ 15 := by
      exact_mod_cast hgleNat
    simpa [Int.natCast_natAbs, abs_of_pos hgpos] using hgleCast
  have hgvals : g = 1 ∨ g = 3 ∨ g = 5 ∨ g = 15 := by
    interval_cases g <;> norm_num at hgabs
    all_goals simp
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime habcoprime hab
  · have hAz : A = g * z ^ 2 := by rw [← hga, hz]
    rcases hgvals with hg | hg | hg | hg
    · rw [hg] at hAz
      exact ⟨z, Or.inl (by simpa using hAz)⟩
    · rw [hg] at hAz
      exact ⟨z, Or.inr (Or.inr (Or.inl (by simpa using hAz)))⟩
    · rw [hg] at hAz
      exact
        ⟨z, Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl (by simpa using hAz)))))⟩
    · rw [hg] at hAz
      exact
        ⟨z, Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl (by simpa using hAz)))))))⟩
  · have hAz : A = -(g * z ^ 2) := by rw [← hga, hz]; ring
    rcases hgvals with hg | hg | hg | hg
    · rw [hg] at hAz
      exact ⟨z, Or.inr (Or.inl (by nlinarith [hAz]))⟩
    · rw [hg] at hAz
      exact
        ⟨z, Or.inr (Or.inr (Or.inr
          (Or.inl (by nlinarith [hAz]))))⟩
    · rw [hg] at hAz
      exact
        ⟨z, Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl (by nlinarith [hAz]))))))⟩
    · rw [hg] at hAz
      exact
        ⟨z, Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (by nlinarith [hAz])))))))⟩

theorem dual_abscissa_squareclass
    {X Y : ℚ} (hX0 : X ≠ 0)
    (hcurve : Y ^ 2 = X * (X ^ 2 + 14 * X - 15)) :
    (∃ z : ℚ, X = z ^ 2) ∨
      (∃ z : ℚ, X = -z ^ 2) ∨
      (∃ z : ℚ, X = 3 * z ^ 2) ∨
      (∃ z : ℚ, X = -3 * z ^ 2) ∨
      (∃ z : ℚ, X = 5 * z ^ 2) ∨
      (∃ z : ℚ, X = -5 * z ^ 2) ∨
      (∃ z : ℚ, X = 15 * z ^ 2) ∨
      (∃ z : ℚ, X = -15 * z ^ 2) := by
  let m : ℤ := X.num
  let n : ℤ := X.den
  let A : ℤ := m * n
  let B : ℤ := m ^ 2 + 14 * m * n - 15 * n ^ 2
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
          ((m : ℚ) ^ 2 + 14 * m * n - 15 * n ^ 2) := by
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
  have hgcd : GCDMonoid.gcd A B ∣ (15 : ℤ) :=
    common_divisor_dual_dvd_fifteen hmnCoprime
      (GCDMonoid.gcd_dvd_left A B) (GCDMonoid.gcd_dvd_right A B)
  have lift_squareclass :
      ∀ {d z : ℤ}, A = d * z ^ 2 →
        X = (d : ℚ) * (((z : ℚ) / n) ^ 2) := by
    intro d z hd
    rw [hX]
    simp only [A] at hd
    field_simp [hn]
    exact_mod_cast hd
  obtain ⟨z, hA | hA | hA | hA | hA | hA | hA | hA⟩ :=
    squareclass_of_gcd_dvd_fifteen hA0 hprod hgcd
  · left
    refine ⟨(z : ℚ) / n, ?_⟩
    simpa using lift_squareclass (d := 1) (by simpa using hA)
  · right; left
    refine ⟨(z : ℚ) / n, ?_⟩
    simpa using lift_squareclass (d := -1) (by nlinarith [hA])
  · right; right; left
    exact ⟨(z : ℚ) / n, lift_squareclass hA⟩
  · right; right; right; left
    refine ⟨(z : ℚ) / n, ?_⟩
    simpa using lift_squareclass (d := -3) (by nlinarith [hA])
  · right; right; right; right; left
    exact ⟨(z : ℚ) / n, lift_squareclass hA⟩
  · right; right; right; right; right; left
    refine ⟨(z : ℚ) / n, ?_⟩
    simpa using lift_squareclass (d := -5) (by nlinarith [hA])
  · right; right; right; right; right; right; left
    exact ⟨(z : ℚ) / n, lift_squareclass hA⟩
  · right; right; right; right; right; right; right
    refine ⟨(z : ℚ) / n, ?_⟩
    simpa using lift_squareclass (d := -15) (by nlinarith [hA])

theorem dual_abscissa_visible_squareclasses
    {X Y : ℚ}
    (hcurve : Y ^ 2 = X * (X ^ 2 + 14 * X - 15)) :
    IsSquare X ∨
      (∃ z : ℚ, X = -15 * z ^ 2) ∨
      (∃ z : ℚ, X = 5 * z ^ 2) ∨
      (∃ z : ℚ, X = -3 * z ^ 2) := by
  rcases eq_or_ne X 0 with rfl | hX0
  · exact Or.inl IsSquare.zero
  rcases dual_abscissa_squareclass hX0 hcurve with
      ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩ |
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
    apply no_dual_three_class_rat z (Y / (3 * z))
    rw [div_pow]
    field_simp [hz0]
    rw [hz] at hcurve
    nlinarith [hcurve]
  · right; right; right
    exact ⟨z, hz⟩
  · right; right; left
    exact ⟨z, hz⟩
  · have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      norm_num at hz
      exact hX0 hz
    exfalso
    apply no_dual_neg_five_class_rat z (Y / (5 * z))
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
    apply no_dual_fifteen_class_rat z (Y / (15 * z))
    rw [div_pow]
    field_simp [hz0]
    rw [hz] at hcurve
    nlinarith [hcurve]
  · right; left
    exact ⟨z, hz⟩

private lemma common_divisor_curve_dvd_sixteen
    {m n d : ℤ} (hcoprime : IsCoprime m n)
    (hA : d ∣ m * n)
    (hB : d ∣ m ^ 2 - 7 * m * n + 16 * n ^ 2) :
    d ∣ 16 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hm3 : d ∣ m ^ 3 := by
    refine ⟨m * b - (-7 * m + 16 * n) * a, ?_⟩
    linear_combination m * hb - (-7 * m + 16 * n) * ha
  have h16n3 : d ∣ 16 * n ^ 3 := by
    refine ⟨n * b - (m - 7 * n) * a, ?_⟩
    linear_combination n * hb - (m - 7 * n) * ha
  have hcoprimePowers : IsCoprime (m ^ 3) (n ^ 3) :=
    hcoprime.pow
  have hcoprimeDN : IsCoprime d (n ^ 3) :=
    hcoprimePowers.of_isCoprime_of_dvd_left hm3
  exact hcoprimeDN.dvd_of_dvd_mul_right
    (by simpa [mul_comm] using h16n3)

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
  have habcoprime : IsCoprime a b :=
    isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg0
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
    have hgvals :
        g = 1 ∨ g = 2 ∨ g = 4 ∨ g = 8 ∨ g = 16 := by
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
  · have haNonpos : a ≤ 0 := by nlinarith [sq_nonneg z]
    have hAnonpos : A ≤ 0 := by
      rw [← hga]
      exact mul_nonpos_of_nonneg_of_nonpos hgpos.le haNonpos
    exact (not_lt_of_ge hAnonpos hApos).elim

theorem curve_abscissa_isSquare_or_two
    {U V : ℚ} (hU0 : U ≠ 0)
    (hcurve : V ^ 2 = U * (U ^ 2 - 7 * U + 16)) :
    IsSquare U ∨ ∃ z : ℚ, U = 2 * z ^ 2 := by
  have hquadratic : 0 < U ^ 2 - 7 * U + 16 := by
    nlinarith [sq_nonneg (2 * U - 7)]
  have hUpos : 0 < U := by
    by_contra! hUnonpos
    have hUneg : U < 0 := lt_of_le_of_ne hUnonpos hU0
    have hnegative : U * (U ^ 2 - 7 * U + 16) < 0 :=
      mul_neg_of_neg_of_pos hUneg hquadratic
    rw [← hcurve] at hnegative
    exact (not_lt_of_ge (sq_nonneg V)) hnegative
  let m : ℤ := U.num
  let n : ℤ := U.den
  let A : ℤ := m * n
  let B : ℤ := m ^ 2 - 7 * m * n + 16 * n ^ 2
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
          ((m : ℚ) ^ 2 - 7 * m * n + 16 * n ^ 2) := by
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
  have hgcd : GCDMonoid.gcd A B ∣ (16 : ℤ) :=
    common_divisor_curve_dvd_sixteen hmnCoprime
      (GCDMonoid.gcd_dvd_left A B) (GCDMonoid.gcd_dvd_right A B)
  obtain ⟨z, hA | hA⟩ :=
    positive_squareclass_of_gcd_dvd_sixteen hApos hprod hgcd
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

theorem curve_abscissa_isSquare
    {U V : ℚ}
    (hcurve : V ^ 2 = U * (U ^ 2 - 7 * U + 16)) :
    IsSquare U := by
  rcases eq_or_ne U 0 with rfl | hU0
  · exact IsSquare.zero
  rcases curve_abscissa_isSquare_or_two hU0 hcurve with
      hUsquare | ⟨z, hU⟩
  · exact hUsquare
  · have hz0 : z ≠ 0 := by
      intro hz
      rw [hz] at hU
      norm_num at hU
      exact hU0 hU
    exfalso
    apply no_curve_two_class_rat z (V / (2 * z))
    rw [div_pow]
    field_simp [hz0]
    rw [hU] at hcurve
    nlinarith [hcurve]

private lemma y_linear_of_reverse_definition
    {X Y q v : ℚ} (hq0 : q ≠ 0)
    (hv : v = 7 / 2 + X / 2 - Y / (2 * q)) :
    Y = q * (X + 7 - 2 * v) := by
  field_simp [hq0] at hv
  linear_combination hv

private lemma y_formula_of_reverse_linear
    {X Y q v : ℚ} (hv0 : v ≠ 0)
    (hlinear : Y = q * (X + 7 - 2 * v))
    (hXv : X * v = v ^ 2 - 7 * v + 16) :
    Y = -q * (v ^ 2 - 16) / v := by
  rw [hlinear]
  field_simp [hv0]
  linear_combination q * hXv

private lemma y_formula_squared
    {Y q v : ℚ} (hv0 : v ≠ 0)
    (hY : Y = -q * (v ^ 2 - 16) / v) :
    Y ^ 2 * v ^ 2 = q ^ 2 * (v ^ 2 - 16) ^ 2 := by
  rw [hY]
  field_simp [hv0]

private theorem double_of_chosen_square_dual_abscissa
    {U V s τ X q : ℚ} (hU0 : U ≠ 0)
    (hP : curve.toAffine.Nonsingular U V)
    (hU : U = s ^ 2)
    (hτ : τ ^ 2 = U ^ 2 - 7 * U + 16)
    (hXdef : X = 2 * U - 7 - 2 * τ)
    (hX0 : X ≠ 0) (hXq : X = q ^ 2) :
    ∃ Q : curve.toAffine.Point,
      (2 : ℕ) • Q =
        WeierstrassCurve.Affine.Point.some U V hP := by
  have hs0 : s ≠ 0 := by
    intro hs
    rw [hs] at hU
    norm_num at hU
    exact hU0 hU
  let Y : ℚ := 2 * s * X
  have hfactor :
      X ^ 2 + 14 * X - 15 = 4 * U * X := by
    rw [hXdef]
    nlinarith [hτ]
  have hdual :
      Y ^ 2 = X * (X ^ 2 + 14 * X - 15) := by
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
      (Y / q) ^ 2 = X ^ 2 + 14 * X - 15 := by
    rw [div_pow]
    field_simp [hq0]
    nlinarith [hdual, hXq]
  let v : ℚ := 7 / 2 + X / 2 - Y / (2 * q)
  let w : ℚ := q * v
  have hvdef : v = 7 / 2 + X / 2 - Y / (2 * q) := rfl
  have hwdef : w = q * v := rfl
  have hXv : X * v = v ^ 2 - 7 * v + 16 := by
    dsimp [v]
    field_simp [hq0] at hYq ⊢
    nlinarith [hYq, hXq]
  have hv0 : v ≠ 0 := by
    intro hv
    rw [hv] at hXv
    norm_num at hXv
  have hw0 : w ≠ 0 :=
    mul_ne_zero hq0 hv0
  have hcurveQ : w ^ 2 = v * (v ^ 2 - 7 * v + 16) := by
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
        (3 * v ^ 2 - 14 * v + 16) / (2 * w) := by
    simp [WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY, curve, hwneneg]
    ring
  have haddX :
      curve.toAffine.addX v v
          (curve.toAffine.slope v v w w) =
        (v ^ 2 - 16) ^ 2 / (4 * w ^ 2) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX]
    norm_num [curve]
    field_simp [hw0]
    rw [hcurveQ]
    ring
  have hYformula :
      Y = -q * (v ^ 2 - 16) / v :=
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
          q ^ 2 * (v ^ 2 - 16) ^ 2 :=
      y_formula_squared hv0 hYformula
    have hcancel :
        q ^ 2 * (v ^ 2 - 16) ^ 2 =
          q ^ 2 * (4 * U * q ^ 2 * v ^ 2) := by
      calc
        q ^ 2 * (v ^ 2 - 16) ^ 2 =
            Y ^ 2 * v ^ 2 := hYformulaCleared.symm
        _ = q ^ 2 * (4 * U * q ^ 2 * v ^ 2) := by
          rw [hYsq, hXq]
          ring
    have htarget :
        (v ^ 2 - 16) ^ 2 = 4 * w ^ 2 * U := by
      have hcancelled :=
        mul_left_cancel₀ (pow_ne_zero 2 hq0) hcancel
      calc
        (v ^ 2 - 16) ^ 2 =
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

private theorem double_of_direct_auxiliary_class
    {U V s τ X : ℚ} (hU0 : U ≠ 0)
    (hP : curve.toAffine.Nonsingular U V)
    (hU : U = s ^ 2)
    (hτ : τ ^ 2 = U ^ 2 - 7 * U + 16)
    (hXdef : X = 2 * U - 7 - 2 * τ)
    (hX0 : X ≠ 0)
    (hclass : IsSquare X ∨ ∃ z : ℚ, X = -15 * z ^ 2) :
    ∃ Q : curve.toAffine.Point,
      (2 : ℕ) • Q =
        WeierstrassCurve.Affine.Point.some U V hP := by
  rcases hclass with hXsquare | ⟨z, hz⟩
  · obtain ⟨q, hq⟩ := hXsquare
    exact
      double_of_chosen_square_dual_abscissa hU0 hP hU hτ hXdef hX0
        (by simpa [pow_two] using hq)
  · have hz0 : z ≠ 0 := by
      intro hz0
      rw [hz0] at hz
      norm_num at hz
      exact hX0 hz
    let X₁ : ℚ := 2 * U - 7 + 2 * τ
    have hprod : X * X₁ = -15 := by
      rw [hXdef]
      dsimp [X₁]
      nlinarith [hτ]
    have hX₁square : X₁ = (1 / z) ^ 2 := by
      rw [hz] at hprod
      field_simp [hz0]
      nlinarith [hprod]
    have hX₁0 : X₁ ≠ 0 := by
      rw [hX₁square]
      exact pow_ne_zero 2 (div_ne_zero (by norm_num) hz0)
    apply
      double_of_chosen_square_dual_abscissa hU0 hP hU
        (τ := -τ) (X := X₁) (q := 1 / z)
    · nlinarith [hτ]
    · dsimp [X₁]
      ring
    · exact hX₁0
    · exact hX₁square

theorem doubling_or_exceptional_auxiliary_squareclass
    {U V : ℚ} (hU0 : U ≠ 0)
    (hP : curve.toAffine.Nonsingular U V) :
    (∃ Q : curve.toAffine.Point,
      (2 : ℕ) • Q =
        WeierstrassCurve.Affine.Point.some U V hP) ∨
      ∃ s t X z : ℚ,
        U = s ^ 2 ∧ t = V / s ∧
          X = 2 * U - 7 - 2 * t ∧
            (X = 5 * z ^ 2 ∨ X = -3 * z ^ 2) := by
  have hcurve : V ^ 2 = U * (U ^ 2 - 7 * U + 16) := by
    have heq := hP.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    norm_num [curve] at heq
    nlinarith
  obtain ⟨s, hs⟩ := curve_abscissa_isSquare hcurve
  have hU : U = s ^ 2 := by
    simpa [pow_two] using hs
  have hs0 : s ≠ 0 := by
    intro hs
    rw [hs] at hU
    norm_num at hU
    exact hU0 hU
  let t : ℚ := V / s
  have ht : t ^ 2 = U ^ 2 - 7 * U + 16 := by
    dsimp [t]
    rw [div_pow]
    field_simp [hs0]
    nlinarith [hcurve, hU]
  let X₀ : ℚ := 2 * U - 7 - 2 * t
  let X₁ : ℚ := 2 * U - 7 + 2 * t
  have hXprod : X₀ * X₁ = -15 := by
    dsimp [X₀, X₁]
    nlinarith [ht]
  have hX₀0 : X₀ ≠ 0 := by
    intro h
    rw [h] at hXprod
    norm_num at hXprod
  let Y₀ : ℚ := 2 * s * X₀
  have hdualFactor :
      X₀ ^ 2 + 14 * X₀ - 15 = 4 * U * X₀ := by
    dsimp [X₀]
    nlinarith [ht]
  have hdual :
      Y₀ ^ 2 = X₀ * (X₀ ^ 2 + 14 * X₀ - 15) := by
    rw [hdualFactor]
    dsimp [Y₀]
    rw [hU]
    ring
  rcases dual_abscissa_visible_squareclasses hdual with
      hXsquare | ⟨z, hz⟩ | ⟨z, hz⟩ | ⟨z, hz⟩
  · obtain ⟨q, hq⟩ := hXsquare
    left
    exact
      double_of_chosen_square_dual_abscissa hU0 hP hU ht rfl hX₀0
        (by simpa [pow_two] using hq)
  · have hz0 : z ≠ 0 := by
      intro hz0
      rw [hz0] at hz
      norm_num at hz
      exact hX₀0 hz
    have hX₁square : X₁ = (1 / z) ^ 2 := by
      rw [hz] at hXprod
      field_simp [hz0]
      nlinarith [hXprod]
    have hX₁0 : X₁ ≠ 0 := by
      rw [hX₁square]
      exact pow_ne_zero 2 (div_ne_zero (by norm_num) hz0)
    left
    apply
      double_of_chosen_square_dual_abscissa hU0 hP hU
        (τ := -t) (X := X₁) (q := 1 / z)
    · nlinarith [ht]
    · dsimp [X₁]
      ring
    · exact hX₁0
    · exact hX₁square
  · right
    exact ⟨s, t, X₀, z, hU, rfl, rfl, Or.inl hz⟩
  · right
    exact ⟨s, t, X₀, z, hU, rfl, rfl, Or.inr hz⟩

private lemma nonsingular_zero_zero :
    curve.toAffine.Nonsingular 0 0 := by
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

def T : curve.toAffine.Point :=
  .some 0 0 nonsingular_zero_zero

def G : curve.toAffine.Point :=
  .some 4 4 nonsingular_four_four

private lemma double_G : (2 : ℕ) • G = T := by
  simp only [two_nsmul, G]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne
    (by norm_num [WeierstrassCurve.Affine.negY, curve])]
  rw [T]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · norm_num [WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY, curve]
  · norm_num [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY, curve]

private lemma double_T : (2 : ℕ) • T = 0 := by
  simp only [two_nsmul]
  rw [T]
  apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
  norm_num [WeierstrassCurve.Affine.negY, curve]

private lemma four_G : (4 : ℕ) • G = 0 := by
  calc
    (4 : ℕ) • G = (2 : ℕ) • ((2 : ℕ) • G) := by
      norm_num [← mul_nsmul]
    _ = (2 : ℕ) • T := by rw [double_G]
    _ = 0 := double_T

private lemma translated_x_identity
    {U V s t : ℚ} (hU : U = s ^ 2) (hV : V = s * t)
    (ht : t ^ 2 = U ^ 2 - 7 * U + 16)
    (hUfour : U ≠ 4) :
    ((V + 4) / (U - 4)) ^ 2 + 7 - U - 4 =
      (2 * (t + s) / (U - 4)) ^ 2 := by
  rw [hU] at ht hUfour ⊢
  rw [hV]
  field_simp [hUfour]
  linear_combination (s ^ 2 - 4) * ht

private lemma translated_y_identity
    {U V s t : ℚ} (hU : U = s ^ 2) (hV : V = s * t)
    (hUfour : U ≠ 4) :
    -((V + 4) / (U - 4) *
          ((2 * (t + s) / (U - 4)) ^ 2 - U) + V) =
      (2 * (t + s) / (U - 4)) *
        (2 *
          (s * (U - 4) ^ 2 - (s * t + 4) * (t + s)) /
            (U - 4) ^ 2) := by
  rw [hU] at hUfour ⊢
  rw [hV]
  field_simp [hUfour]
  ring

private lemma translated_t_square
    {U s t : ℚ} (hU : U = s ^ 2)
    (ht : t ^ 2 = U ^ 2 - 7 * U + 16)
    (hUfour : U ≠ 4) :
    (2 *
        (s * (U - 4) ^ 2 - (s * t + 4) * (t + s)) /
          (U - 4) ^ 2) ^ 2 =
      (2 * (t + s) / (U - 4)) ^ 4 -
        7 * (2 * (t + s) / (U - 4)) ^ 2 + 16 := by
  rw [hU] at ht hUfour ⊢
  field_simp [hUfour]
  linear_combination
    -4 * (s ^ 2 - s - t - 4) * (s ^ 2 + s + t - 4) *
      (s ^ 2 - 4) * ht

private lemma translated_auxiliary_identity
    {U s t : ℚ} (hU : U = s ^ 2)
    (ht : t ^ 2 = U ^ 2 - 7 * U + 16)
    (hUfour : U ≠ 4) :
    2 * (2 * (t + s) / (U - 4)) ^ 2 - 7 -
        2 *
          (2 *
            (s * (U - 4) ^ 2 - (s * t + 4) * (t + s)) /
              (U - 4) ^ 2) =
      (s ^ 2 + 4 * t + 4) / (s - 2) ^ 2 := by
  have hsminus : s - 2 ≠ 0 := by
    intro hs
    apply hUfour
    rw [hU]
    nlinarith
  rw [hU] at ht hUfour ⊢
  field_simp [hUfour, hsminus]
  linear_combination 4 * (s + 2) * (s - 2) ^ 2 * ht

private lemma translated_auxiliary_product
    {U s t X₁ : ℚ} (hU : U = s ^ 2)
    (ht : t ^ 2 = U ^ 2 - 7 * U + 16)
    (hX₁ : X₁ = 2 * U - 7 + 2 * t) :
    (s ^ 2 + 4 * t + 4) * X₁ =
      5 * (t + s ^ 2 - 2) ^ 2 := by
  rw [hU] at ht hX₁
  rw [hX₁]
  nlinarith [ht]

private theorem exceptional_auxiliary_translate_double
    {U V s t z : ℚ}
    (hP : curve.toAffine.Nonsingular U V)
    (hU : U = s ^ 2) (hV : V = s * t)
    (ht : t ^ 2 = U ^ 2 - 7 * U + 16)
    (hUfour : U ≠ 4)
    (hcase :
      2 * U - 7 - 2 * t = 5 * z ^ 2 ∨
        2 * U - 7 - 2 * t = -3 * z ^ 2) :
    ∃ Q : curve.toAffine.Point,
      WeierstrassCurve.Affine.Point.some U V hP =
        G + (2 : ℕ) • Q := by
  let sr : ℚ := 2 * (t + s) / (U - 4)
  let tr : ℚ :=
    2 * (s * (U - 4) ^ 2 - (s * t + 4) * (t + s)) /
      (U - 4) ^ 2
  let ur : ℚ := sr ^ 2
  let vr : ℚ := sr * tr
  have htr : tr ^ 2 = ur ^ 2 - 7 * ur + 16 := by
    dsimp [tr, ur, sr]
    convert translated_t_square hU ht hUfour using 1
    all_goals ring
  have hcurveR : vr ^ 2 = ur * (ur ^ 2 - 7 * ur + 16) := by
    calc
      vr ^ 2 = ur * tr ^ 2 := by dsimp [vr, ur]; ring
      _ = ur * (ur ^ 2 - 7 * ur + 16) := by rw [htr]
  have hR : curve.toAffine.Nonsingular ur vr := by
    apply curve.toAffine.equation_iff_nonsingular.mp
    rw [WeierstrassCurve.Affine.equation_iff]
    norm_num [curve]
    linear_combination hcurveR
  let R : curve.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some ur vr hR
  have hslope :
      curve.toAffine.slope U 4 V (-4) = (V + 4) / (U - 4) := by
    simp [WeierstrassCurve.Affine.slope, hUfour]
  have haddX :
      curve.toAffine.addX U 4
          (curve.toAffine.slope U 4 V (-4)) = ur := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX]
    norm_num [curve]
    dsimp [ur, sr]
    exact translated_x_identity hU hV ht hUfour
  have haddY :
      curve.toAffine.addY U 4 V
          (curve.toAffine.slope U 4 V (-4)) = vr := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY]
    norm_num [curve]
    rw [translated_x_identity hU hV ht hUfour]
    dsimp [vr, sr, tr]
    convert translated_y_identity hU hV hUfour using 1
    all_goals ring
  have hnegG :
      -G =
        WeierstrassCurve.Affine.Point.some
          4 (-4) nonsingular_four_neg_four := by
    rw [G, WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    norm_num [WeierstrassCurve.Affine.negY, curve]
  let hsum : curve.toAffine.Nonsingular
      (curve.toAffine.addX U 4 (curve.toAffine.slope U 4 V (-4)))
      (curve.toAffine.addY U 4 V (curve.toAffine.slope U 4 V (-4))) :=
    WeierstrassCurve.Affine.nonsingular_add hP nonsingular_four_neg_four
      (fun h ↦ hUfour h.1)
  have point_some_eq_of_coordinates {x₁ y₁ x₂ y₂ : ℚ}
      (h₁ : curve.toAffine.Nonsingular x₁ y₁)
      (h₂ : curve.toAffine.Nonsingular x₂ y₂)
      (hx : x₁ = x₂) (hy : y₁ = y₂) :
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
    subst x₂
    subst y₂
    rfl
  have hsub :
      WeierstrassCurve.Affine.Point.some U V hP - G = R := by
    calc
      WeierstrassCurve.Affine.Point.some U V hP - G =
          WeierstrassCurve.Affine.Point.some
            (curve.toAffine.addX U 4 (curve.toAffine.slope U 4 V (-4)))
            (curve.toAffine.addY U 4 V (curve.toAffine.slope U 4 V (-4))) hsum := by
        rw [sub_eq_add_neg, hnegG]
        exact WeierstrassCurve.Affine.Point.add_of_X_ne hUfour
      _ = R := by
        exact point_some_eq_of_coordinates hsum hR haddX haddY
  have hsum0 : t + s ≠ 0 := by
    intro hsum
    have htneg : t = -s := by linarith
    have hsquare : (s ^ 2 - 4) ^ 2 = 0 := by
      rw [htneg, hU] at ht
      nlinarith [ht]
    have hsvalue : s ^ 2 - 4 = 0 :=
      sq_eq_zero_iff.mp hsquare
    apply hUfour
    rw [hU]
    linarith
  have hsr0 : sr ≠ 0 := by
    dsimp [sr]
    exact div_ne_zero
      (mul_ne_zero (by norm_num) hsum0)
      (sub_ne_zero.mpr hUfour)
  have hur0 : ur ≠ 0 := by
    dsimp [ur]
    exact pow_ne_zero 2 hsr0
  let X₀ : ℚ := 2 * U - 7 - 2 * t
  let X₁ : ℚ := 2 * U - 7 + 2 * t
  have hXprod : X₀ * X₁ = -15 := by
    dsimp [X₀, X₁]
    nlinarith [ht]
  have hX₀0 : X₀ ≠ 0 := by
    intro h
    rw [h] at hXprod
    norm_num at hXprod
  have hsminus : s - 2 ≠ 0 := by
    intro hs
    apply hUfour
    rw [hU]
    nlinarith
  let Xr : ℚ := 2 * ur - 7 - 2 * tr
  let Xr₁ : ℚ := 2 * ur - 7 + 2 * tr
  have hXrprod : Xr * Xr₁ = -15 := by
    dsimp [Xr, Xr₁]
    nlinarith [htr]
  have hXr0 : Xr ≠ 0 := by
    intro h
    rw [h] at hXrprod
    norm_num at hXrprod
  have hXrformula :
      Xr = (s ^ 2 + 4 * t + 4) / (s - 2) ^ 2 := by
    dsimp [Xr, ur, sr, tr]
    exact translated_auxiliary_identity hU ht hUfour
  have hauxprod :
      (s ^ 2 + 4 * t + 4) * X₁ =
        5 * (t + s ^ 2 - 2) ^ 2 :=
    translated_auxiliary_product hU ht rfl
  have hdirect :
      IsSquare Xr ∨ ∃ q : ℚ, Xr = -15 * q ^ 2 := by
    rcases hcase with hfive | hnegthree
    · have hz0 : z ≠ 0 := by
        intro hz
        rw [hz] at hfive
        norm_num at hfive
        exact hX₀0 (by simpa [X₀] using hfive)
      have hX₁eq : X₁ = -3 / z ^ 2 := by
        rw [show X₀ = 5 * z ^ 2 by simpa [X₀] using hfive] at hXprod
        field_simp [hz0]
        linear_combination (1 / 5 : ℚ) * hXprod
      have hnumerator :
          3 * (s ^ 2 + 4 * t + 4) =
            -5 * z ^ 2 * (t + s ^ 2 - 2) ^ 2 := by
        rw [hX₁eq] at hauxprod
        field_simp [hz0] at hauxprod
        linear_combination -hauxprod
      right
      refine
        ⟨z * (t + s ^ 2 - 2) / (3 * (s - 2)), ?_⟩
      rw [hXrformula]
      field_simp [hsminus]
      linear_combination 3 * hnumerator
    · have hz0 : z ≠ 0 := by
        intro hz
        rw [hz] at hnegthree
        norm_num at hnegthree
        exact hX₀0 (by simpa [X₀] using hnegthree)
      have hX₁eq : X₁ = 5 / z ^ 2 := by
        rw [show X₀ = -3 * z ^ 2 by simpa [X₀] using hnegthree] at hXprod
        field_simp [hz0]
        linear_combination (-1 / 3 : ℚ) * hXprod
      have hnumerator :
          s ^ 2 + 4 * t + 4 =
            z ^ 2 * (t + s ^ 2 - 2) ^ 2 := by
        rw [hX₁eq] at hauxprod
        field_simp [hz0] at hauxprod
        linear_combination hauxprod
      left
      refine
        ⟨z * (t + s ^ 2 - 2) / (s - 2), ?_⟩
      rw [hXrformula]
      field_simp [hsminus]
      linear_combination hnumerator
  obtain ⟨Q, hQ⟩ :=
    double_of_direct_auxiliary_class hur0 hR rfl htr rfl hXr0 hdirect
  refine ⟨Q, ?_⟩
  calc
    WeierstrassCurve.Affine.Point.some U V hP =
        G + (WeierstrassCurve.Affine.Point.some U V hP - G) := by
          abel
    _ = G + R := by rw [hsub]
    _ = G + (2 : ℕ) • Q := by rw [hQ]

private lemma curve_equation_of_nonsingular
    {U V : ℚ} (hP : curve.toAffine.Nonsingular U V) :
    V ^ 2 = U * (U ^ 2 - 7 * U + 16) := by
  have heq := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  norm_num [curve] at heq
  nlinarith

theorem two_doubling_cosets (P : curve.toAffine.Point) :
    (∃ Q : curve.toAffine.Point, P = (2 : ℕ) • Q) ∨
      (∃ Q : curve.toAffine.Point, P = G + (2 : ℕ) • Q) := by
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
        left
        refine ⟨G, ?_⟩
        simpa [T] using double_G.symm
      · rcases eq_or_ne U 4 with rfl | hUfour
        · have hVsquare : V ^ 2 = (4 : ℚ) ^ 2 := by
            norm_num at hcurve ⊢
            exact hcurve
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hVsquare with hV | hV
          · subst V
            right
            exact ⟨0, by simp [G]⟩
          · have hV' : V = -4 := by simpa using hV
            subst V
            have hpointneg :
                WeierstrassCurve.Affine.Point.some 4 (-4) hP = -G := by
              rw [G, WeierstrassCurve.Affine.Point.neg_some]
              simp only [WeierstrassCurve.Affine.Point.some.injEq]
              norm_num [WeierstrassCurve.Affine.negY, curve]
            have hthree : G + (2 : ℕ) • G = -G := by
              rw [eq_neg_iff_add_eq_zero]
              calc
                G + (2 : ℕ) • G + G = (4 : ℕ) • G := by abel
                _ = 0 := four_G
            right
            exact ⟨G, hpointneg.trans hthree.symm⟩
        · rcases doubling_or_exceptional_auxiliary_squareclass hU0 hP with
            ⟨Q, hQ⟩ | ⟨s, t, X, z, hU, htdef, hXdef, hcase⟩
          · left
            exact ⟨Q, hQ.symm⟩
          · have hs0 : s ≠ 0 := by
              intro hs
              rw [hs] at hU
              norm_num at hU
              exact hU0 hU
            have hV : V = s * t := by
              rw [htdef]
              field_simp [hs0]
            have ht : t ^ 2 = U ^ 2 - 7 * U + 16 := by
              rw [htdef, div_pow]
              field_simp [hs0]
              nlinarith [hcurve, hU]
            have hcase' :
                2 * U - 7 - 2 * t = 5 * z ^ 2 ∨
                  2 * U - 7 - 2 * t = -3 * z ^ 2 := by
              rw [← hXdef]
              exact hcase
            right
            exact
              exceptional_auxiliary_translate_double hP hU hV ht hUfour hcase'

abbrev doublingRange : AddSubgroup curve.toAffine.Point :=
  (nsmulAddMonoidHom (α := curve.toAffine.Point) 2).range

private def doublingRepresentative : Fin 2 → curve.toAffine.Point
  | 0 => 0
  | 1 => G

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
      have hquadratic : 0 < U ^ 2 - 7 * U + 16 := by
        nlinarith [sq_nonneg (2 * U - 7)]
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

end MazurTorsion.XOneFifteen
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.XOneFifteenDescent === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D81 === -/
section
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
/- Adapted from Vilin97/MazurTheorem 9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source EllipticCurves/WeierstrassFormalGroup/Reduction.lean
   Original EllipticCurves sources by Michael Stoll at
   3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f.
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port revises the dependencies, visibility, names and proofs for 4.36. -/

section

open IsLocalRing

namespace WeierstrassCurve.Affine

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R} {W : Affine (v.adicCompletion K)}
  {W₀ : WeierstrassCurve (v.adicCompletionIntegers K)}
  (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)



noncomputable abbrev adicRedCurve (W₀ : WeierstrassCurve (v.adicCompletionIntegers K)) :
    Affine (ResidueField (v.adicCompletionIntegers K)) :=
  (W₀.map (IsLocalRing.residue (v.adicCompletionIntegers K))).toAffine

include hW in

lemma equation_integral {x y : v.adicCompletion K} (h : W.Equation x y)
    (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    (W₀.toAffine).Equation (⟨x, hx⟩ : v.adicCompletionIntegers K) ⟨y, hy⟩ := by
  have hinj : Function.Injective
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) :=
    IsFractionRing.injective (v.adicCompletionIntegers K) (v.adicCompletion K)
  rw [← hW] at h
  exact ((W₀.toAffine).map_equation hinj (⟨x, hx⟩ : v.adicCompletionIntegers K) ⟨y, hy⟩).mp h

include hW in

private lemma coe_negY {x y : v.adicCompletion K} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    W.negY x y = ((W₀.toAffine).negY (⟨x, hx⟩ : v.adicCompletionIntegers K) ⟨y, hy⟩ :
      v.adicCompletion K) := by
  conv_lhs => rw [← hW]
  exact (W₀.toAffine).map_negY (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
    ⟨x, hx⟩ ⟨y, hy⟩

include hW in

private lemma valued_negY_le {x y : v.adicCompletion K} (hx : Valued.v x ≤ 1)
    (hy : Valued.v y ≤ 1) : Valued.v (W.negY x y) ≤ 1 := by
  rw [coe_negY hW hx hy]; exact valued_coe_le_one _

include hW in

private lemma redCoord_negY {x y : v.adicCompletion K} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1)
    (hn : Valued.v (W.negY x y) ≤ 1) :
    IsLocalRing.residue _ ⟨W.negY x y, (mem_adicCompletionIntegers R K v).2 hn⟩ =
      (adicRedCurve W₀).negY
        (IsLocalRing.residue _ ⟨x, (mem_adicCompletionIntegers R K v).2 hx⟩)
        (IsLocalRing.residue _ ⟨y, (mem_adicCompletionIntegers R K v).2 hy⟩) := by
  have hsub : (⟨W.negY x y, (mem_adicCompletionIntegers R K v).2 hn⟩ :
      v.adicCompletionIntegers K) = (W₀.toAffine).negY
        ⟨x, (mem_adicCompletionIntegers R K v).2 hx⟩
        ⟨y, (mem_adicCompletionIntegers R K v).2 hy⟩ := Subtype.ext (coe_negY hW hx hy)
  rw [hsub]
  exact ((W₀.toAffine).map_negY (IsLocalRing.residue (v.adicCompletionIntegers K))
    ⟨x, (mem_adicCompletionIntegers R K v).2 hx⟩
    ⟨y, (mem_adicCompletionIntegers R K v).2 hy⟩).symm

include hW in

private lemma coe_addX {x₁ x₂ ℓ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1) (h₂ : Valued.v x₂ ≤ 1)
    (hℓ : Valued.v ℓ ≤ 1) :
    W.addX x₁ x₂ ℓ = ((W₀.toAffine).addX (⟨x₁, h₁⟩ : v.adicCompletionIntegers K) ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩ :
      v.adicCompletion K) := by
  conv_lhs => rw [← hW]
  exact (W₀.toAffine).map_addX (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
    ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩

include hW in

private lemma coe_addY {x₁ x₂ y₁ ℓ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1)
    (h₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) (hℓ : Valued.v ℓ ≤ 1) :
    W.addY x₁ x₂ y₁ ℓ = ((W₀.toAffine).addY (⟨x₁, h₁⟩ : v.adicCompletionIntegers K) ⟨x₂, h₂⟩
      ⟨y₁, hy₁⟩ ⟨ℓ, hℓ⟩ : v.adicCompletion K) := by
  conv_lhs => rw [← hW]
  exact (W₀.toAffine).map_addY (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
    ⟨x₁, h₁⟩ ⟨y₁, hy₁⟩ ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩

include hW in

private lemma redCoord_addX {x₁ x₂ ℓ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1)
    (h₂ : Valued.v x₂ ≤ 1) (hℓ : Valued.v ℓ ≤ 1) (hs : Valued.v (W.addX x₁ x₂ ℓ) ≤ 1) :
    IsLocalRing.residue _ ⟨W.addX x₁ x₂ ℓ, hs⟩ = (adicRedCurve W₀).addX
      (IsLocalRing.residue _ ⟨x₁, h₁⟩) (IsLocalRing.residue _ ⟨x₂, h₂⟩)
      (IsLocalRing.residue _ ⟨ℓ, hℓ⟩) := by
  have hsub : (⟨W.addX x₁ x₂ ℓ, hs⟩ : v.adicCompletionIntegers K)
      = (W₀.toAffine).addX ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩ := Subtype.ext (coe_addX hW h₁ h₂ hℓ)
  rw [hsub]
  exact ((W₀.toAffine).map_addX (IsLocalRing.residue (v.adicCompletionIntegers K))
    ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩).symm

include hW in

private lemma redCoord_addY {x₁ x₂ y₁ ℓ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1)
    (h₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) (hℓ : Valued.v ℓ ≤ 1)
    (hs : Valued.v (W.addY x₁ x₂ y₁ ℓ) ≤ 1) :
    IsLocalRing.residue _ ⟨W.addY x₁ x₂ y₁ ℓ, hs⟩ = (adicRedCurve W₀).addY
      (IsLocalRing.residue _ ⟨x₁, h₁⟩) (IsLocalRing.residue _ ⟨x₂, h₂⟩)
      (IsLocalRing.residue _ ⟨y₁, hy₁⟩) (IsLocalRing.residue _ ⟨ℓ, hℓ⟩) := by
  have hsub : (⟨W.addY x₁ x₂ y₁ ℓ, hs⟩ : v.adicCompletionIntegers K)
      = (W₀.toAffine).addY ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨y₁, hy₁⟩ ⟨ℓ, hℓ⟩ :=
    Subtype.ext (coe_addY hW h₁ h₂ hy₁ hℓ)
  rw [hsub]
  exact ((W₀.toAffine).map_addY (IsLocalRing.residue (v.adicCompletionIntegers K))
    ⟨x₁, h₁⟩ ⟨y₁, hy₁⟩ ⟨x₂, h₂⟩ ⟨ℓ, hℓ⟩).symm

include hW in
private lemma res_a₁ : IsLocalRing.residue _ ⟨W.a₁, valued_a₁ hW⟩ = (adicRedCurve W₀).a₁ := by
  rw [show (⟨W.a₁, valued_a₁ hW⟩ : v.adicCompletionIntegers K) = W₀.a₁ from
    Subtype.ext (coe_a₁ hW).symm]
  exact (W₀.map_a₁ (IsLocalRing.residue (v.adicCompletionIntegers K))).symm

include hW in
private lemma res_a₂ : IsLocalRing.residue _ ⟨W.a₂, valued_a₂ hW⟩ = (adicRedCurve W₀).a₂ := by
  rw [show (⟨W.a₂, valued_a₂ hW⟩ : v.adicCompletionIntegers K) = W₀.a₂ from
    Subtype.ext (coe_a₂ hW).symm]
  exact (W₀.map_a₂ (IsLocalRing.residue (v.adicCompletionIntegers K))).symm

include hW in
private lemma res_a₃ : IsLocalRing.residue _ ⟨W.a₃, valued_a₃ hW⟩ = (adicRedCurve W₀).a₃ := by
  rw [show (⟨W.a₃, valued_a₃ hW⟩ : v.adicCompletionIntegers K) = W₀.a₃ from
    Subtype.ext (coe_a₃ hW).symm]
  exact (W₀.map_a₃ (IsLocalRing.residue (v.adicCompletionIntegers K))).symm

include hW in
private lemma res_a₄ : IsLocalRing.residue _ ⟨W.a₄, valued_a₄ hW⟩ = (adicRedCurve W₀).a₄ := by
  rw [show (⟨W.a₄, valued_a₄ hW⟩ : v.adicCompletionIntegers K) = W₀.a₄ from
    Subtype.ext (coe_a₄ hW).symm]
  exact (W₀.map_a₄ (IsLocalRing.residue (v.adicCompletionIntegers K))).symm

private lemma res_sub {a b : v.adicCompletion K} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1)
    (hab : Valued.v (a - b) ≤ 1) :
    IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨a - b, (mem_adicCompletionIntegers R K v).2 hab⟩ : v.adicCompletionIntegers K) =
      IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨a, (mem_adicCompletionIntegers R K v).2 ha⟩ -
        IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨b, (mem_adicCompletionIntegers R K v).2 hb⟩ := by
  rw [show (⟨a - b, (mem_adicCompletionIntegers R K v).2 hab⟩ :
      v.adicCompletionIntegers K) =
      ⟨a, (mem_adicCompletionIntegers R K v).2 ha⟩ -
        ⟨b, (mem_adicCompletionIntegers R K v).2 hb⟩ from
    Subtype.ext (by push_cast; ring), map_sub]

private lemma residue_div' {p q : v.adicCompletion K} (hp : Valued.v p ≤ 1) (hq : Valued.v q ≤ 1)
    (hqu : IsLocalRing.residue (v.adicCompletionIntegers K) (⟨q, (mem_adicCompletionIntegers R K v).2 hq⟩ :
      v.adicCompletionIntegers K) ≠ 0) (hpq : Valued.v (p / q) ≤ 1) :
    IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨p / q, (mem_adicCompletionIntegers R K v).2 hpq⟩ : v.adicCompletionIntegers K) =
      IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨p, (mem_adicCompletionIntegers R K v).2 hp⟩ /
        IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨q, (mem_adicCompletionIntegers R K v).2 hq⟩ := by
  have hq0 : (q : v.adicCompletion K) ≠ 0 := fun h ↦ hqu <| by
    rw [show (⟨q, (mem_adicCompletionIntegers R K v).2 hq⟩ :
      v.adicCompletionIntegers K) = 0 from Subtype.ext (by push_cast; exact h),
      map_zero]
  rw [eq_div_iff hqu, ← map_mul]
  congr 1
  apply Subtype.ext
  push_cast
  field_simp

include hW in

private lemma res_ficoNum {x₁ x₂ y₁ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1)
    (h₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1)
    (hN : Valued.v (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) ≤ 1) :
    IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁,
        (mem_adicCompletionIntegers R K v).2 hN⟩ :
        v.adicCompletionIntegers K)
      = IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₁, (mem_adicCompletionIntegers R K v).2 h₁⟩ ^ 2 +
          IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₁, (mem_adicCompletionIntegers R K v).2 h₁⟩ *
            IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, (mem_adicCompletionIntegers R K v).2 h₂⟩ +
          IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, (mem_adicCompletionIntegers R K v).2 h₂⟩ ^ 2 +
        (adicRedCurve W₀).a₂ *
          (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₁, (mem_adicCompletionIntegers R K v).2 h₁⟩ +
            IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, (mem_adicCompletionIntegers R K v).2 h₂⟩) +
        (adicRedCurve W₀).a₄ - (adicRedCurve W₀).a₁ *
          IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₁, (mem_adicCompletionIntegers R K v).2 hy₁⟩ := by
  rw [← res_a₁ hW, ← res_a₂ hW, ← res_a₄ hW,
    show (⟨x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁,
        (mem_adicCompletionIntegers R K v).2 hN⟩ :
        v.adicCompletionIntegers K)
      = ⟨x₁, (mem_adicCompletionIntegers R K v).2 h₁⟩ ^ 2 +
          ⟨x₁, (mem_adicCompletionIntegers R K v).2 h₁⟩ *
            ⟨x₂, (mem_adicCompletionIntegers R K v).2 h₂⟩ +
          ⟨x₂, (mem_adicCompletionIntegers R K v).2 h₂⟩ ^ 2
        + ⟨W.a₂, valued_a₂ hW⟩ * (⟨x₁, h₁⟩ + ⟨x₂, h₂⟩) + ⟨W.a₄, valued_a₄ hW⟩
        - ⟨W.a₁, valued_a₁ hW⟩ *
          ⟨y₁, (mem_adicCompletionIntegers R K v).2 hy₁⟩ from
      Subtype.ext (by push_cast; ring)]
  simp only [map_add, map_sub, map_mul, map_pow]

private lemma valued_sub_le {a b : v.adicCompletion K} (ha : Valued.v a ≤ 1)
    (hb : Valued.v b ≤ 1) : Valued.v (a - b) ≤ 1 :=
  (Valued.v.map_sub _ _).trans (max_le ha hb)

private lemma not_exp_two_le_of_le_one {a : v.adicCompletion K} (ha : Valued.v a ≤ 1) :
    ¬ exp (2 : ℤ) ≤ Valued.v a := fun hc ↦
  absurd (hc.trans ha) (by rw [not_le, ← exp_zero]; exact exp_lt_exp.mpr (by lia))

include hW in

private lemma valued_ficoNum_le {x₁ x₂ y₁ : v.adicCompletion K} (h₁ : Valued.v x₁ ≤ 1)
    (h₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) :
    Valued.v (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁) ≤ 1 := by
  rw [show x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁
      = ((⟨x₁, h₁⟩ ^ 2 + ⟨x₁, h₁⟩ * ⟨x₂, h₂⟩ + ⟨x₂, h₂⟩ ^ 2
          + ⟨W.a₂, valued_a₂ hW⟩ * (⟨x₁, h₁⟩ + ⟨x₂, h₂⟩) + ⟨W.a₄, valued_a₄ hW⟩
          - ⟨W.a₁, valued_a₁ hW⟩ * ⟨y₁, hy₁⟩ : v.adicCompletionIntegers K) :
        v.adicCompletion K) from by push_cast; ring]
  exact valued_coe_le_one _

lemma nonsingular_deriv_disj {F : Type*} [Field F] {E' : Affine F} {a b : F}
    (h : E'.Nonsingular a b) :
    E'.a₁ * b - (3 * a ^ 2 + 2 * E'.a₂ * a + E'.a₄) ≠ 0 ∨ b - E'.negY a b ≠ 0 := by
  rcases ((E'.nonsingular_iff' a b).mp h).2 with h1 | h2
  · exact Or.inl h1
  · refine Or.inr fun hc ↦ h2 ?_
    rw [Affine.negY] at hc
    linear_combination hc

private lemma valued_eq_one_of_residue_ne {a : v.adicCompletion K} (ha : Valued.v a ≤ 1)
    (h : IsLocalRing.residue (v.adicCompletionIntegers K) (⟨a, ha⟩ : v.adicCompletionIntegers K) ≠ 0) : Valued.v a = 1 :=
  valued_coe_isUnit (a := (⟨a, ha⟩ : v.adicCompletionIntegers K))
    ((residue_ne_zero_iff_isUnit (⟨a, ha⟩ : v.adicCompletionIntegers K)).mp h)

private lemma ne_zero_of_residue_ne {a : v.adicCompletion K} (ha : Valued.v a ≤ 1)
    (h : IsLocalRing.residue (v.adicCompletionIntegers K) (⟨a, ha⟩ : v.adicCompletionIntegers K) ≠ 0) : a ≠ 0 := by
  rintro rfl; exact h (map_zero _)

include hW in

private lemma residue_sub_negY_ne_zero {x₂ y₁ y₂ : v.adicCompletion K} (hx₂ : Valued.v x₂ ≤ 1)
    (hy₁ : Valued.v y₁ ≤ 1) (hy₂ : Valued.v y₂ ≤ 1)
    (hYne : IsLocalRing.residue (v.adicCompletionIntegers K) (⟨y₁, hy₁⟩ : v.adicCompletionIntegers K)
      ≠ (adicRedCurve W₀).negY (IsLocalRing.residue (v.adicCompletionIntegers K) ⟨x₂, hx₂⟩) (IsLocalRing.residue (v.adicCompletionIntegers K) ⟨y₂, hy₂⟩)) :
    IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨y₁ - W.negY x₂ y₂, valued_sub_le hy₁ (valued_negY_le hW hx₂ hy₂)⟩ :
      v.adicCompletionIntegers K) ≠ 0 := by
  rw [res_sub hy₁ (valued_negY_le hW hx₂ hy₂)
      (valued_sub_le hy₁ (valued_negY_le hW hx₂ hy₂)),
    redCoord_negY hW hx₂ hy₂ (valued_negY_le hW hx₂ hy₂)]
  exact sub_ne_zero.mpr hYne

include hW in

private lemma not_eq_and_eq_negY {x₁ x₂ y₁ y₂ : v.adicCompletion K} (hx₁ : Valued.v x₁ ≤ 1)
    (hx₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) (hy₂ : Valued.v y₂ ≤ 1)
    (hne : ¬ (IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨x₁, (mem_adicCompletionIntegers R K v).2 hx₁⟩ :
        v.adicCompletionIntegers K) =
      IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, (mem_adicCompletionIntegers R K v).2 hx₂⟩ ∧
      IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₁, (mem_adicCompletionIntegers R K v).2 hy₁⟩ = (adicRedCurve W₀).negY
        (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, (mem_adicCompletionIntegers R K v).2 hx₂⟩)
        (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₂, (mem_adicCompletionIntegers R K v).2 hy₂⟩))) :
    ¬ (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := by
  intro ⟨ex, ey⟩
  refine hne ⟨congrArg (IsLocalRing.residue _) (Subtype.ext ex), ?_⟩
  rw [show (⟨y₁, hy₁⟩ : v.adicCompletionIntegers K)
      = ⟨W.negY x₂ y₂, valued_negY_le hW hx₂ hy₂⟩ from Subtype.ext ey,
    redCoord_negY hW hx₂ hy₂ (valued_negY_le hW hx₂ hy₂)]

section

variable [DecidableEq (v.adicCompletion K)]

private lemma slope_eq_div {x₁ x₂ y₁ y₂ : v.adicCompletion K} (hc₁ : W.Equation x₁ y₁)
    (hc₂ : W.Equation x₂ y₂) (hD0 : y₁ - W.negY x₂ y₂ ≠ 0) :
    W.slope x₁ x₂ y₁ y₂
      = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₁)
        / (y₁ - W.negY x₂ y₂) := by
  by_cases hxx : x₁ = x₂
  · have hyne : y₁ ≠ W.negY x₂ y₂ := sub_ne_zero.mp hD0
    rw [W.slope_of_Y_ne hxx hyne, ← hxx,
      ← (W.Y_eq_of_X_eq hc₁ hc₂ hxx).resolve_right hyne]
    ring
  · rw [W.slope_of_X_ne hxx, div_eq_div_iff (sub_ne_zero.mpr hxx) hD0, Affine.negY]
    linear_combination (W.equation_iff x₁ y₁).mp hc₁ - (W.equation_iff x₂ y₂).mp hc₂

variable [DecidableEq (IsLocalRing.ResidueField (v.adicCompletionIntegers K))]

include hW in

lemma red_slope {x₁ x₂ y₁ y₂ : v.adicCompletion K} (hx₁ : Valued.v x₁ ≤ 1)
    (hx₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) (hy₂ : Valued.v y₂ ≤ 1)
    (hc₁ : W.Equation x₁ y₁) (hc₂ : W.Equation x₂ y₂) (hℓ : Valued.v (W.slope x₁ x₂ y₁ y₂) ≤ 1)
    (hne : ¬ (IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨x₁, hx₁⟩ : v.adicCompletionIntegers K) = IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, hx₂⟩ ∧
      IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₁, hy₁⟩ = (adicRedCurve W₀).negY (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, hx₂⟩) (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₂, hy₂⟩))) :
    IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨W.slope x₁ x₂ y₁ y₂, (mem_adicCompletionIntegers R K v).2 hℓ⟩ :
      v.adicCompletionIntegers K) = (adicRedCurve W₀).slope
      (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₁, (mem_adicCompletionIntegers R K v).2 hx₁⟩)
      (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, (mem_adicCompletionIntegers R K v).2 hx₂⟩)
      (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₁, (mem_adicCompletionIntegers R K v).2 hy₁⟩)
      (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₂, (mem_adicCompletionIntegers R K v).2 hy₂⟩) := by
  by_cases hXeq : IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨x₁, (mem_adicCompletionIntegers R K v).2 hx₁⟩ :
      v.adicCompletionIntegers K) =
    IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, (mem_adicCompletionIntegers R K v).2 hx₂⟩
  ·
    have hYne : IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨y₁, (mem_adicCompletionIntegers R K v).2 hy₁⟩ :
        v.adicCompletionIntegers K) ≠ (adicRedCurve W₀).negY
          (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, (mem_adicCompletionIntegers R K v).2 hx₂⟩)
          (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₂, (mem_adicCompletionIntegers R K v).2 hy₂⟩) :=
      fun h ↦ hne ⟨hXeq, h⟩
    have hDu := residue_sub_negY_ne_zero hW hx₂ hy₁ hy₂ hYne
    have hD0 : y₁ - W.negY x₂ y₂ ≠ 0 := ne_zero_of_residue_ne _ hDu
    have hYeq : IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨y₁, (mem_adicCompletionIntegers R K v).2 hy₁⟩ :
        v.adicCompletionIntegers K) =
      IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₂, (mem_adicCompletionIntegers R K v).2 hy₂⟩ :=
      ((adicRedCurve W₀).Y_eq_of_X_eq (Equation.map _ (equation_integral hW hc₁ hx₁ hy₁))
        (Equation.map _ (equation_integral hW hc₂ hx₂ hy₂)) hXeq).resolve_right hYne
    rw [show (⟨W.slope x₁ x₂ y₁ y₂, (mem_adicCompletionIntegers R K v).2 hℓ⟩ :
        v.adicCompletionIntegers K) = ⟨_, (mem_adicCompletionIntegers R K v).2
          (W.slope_eq_div hc₁ hc₂ hD0 ▸ hℓ)⟩ from
        Subtype.ext (W.slope_eq_div hc₁ hc₂ hD0),
      residue_div' (valued_ficoNum_le hW hx₁ hx₂ hy₁)
        (valued_sub_le hy₁ (valued_negY_le hW hx₂ hy₂)) hDu
        (W.slope_eq_div hc₁ hc₂ hD0 ▸ hℓ), res_ficoNum hW hx₁ hx₂ hy₁
        (valued_ficoNum_le hW hx₁ hx₂ hy₁),
      res_sub hy₁ (valued_negY_le hW hx₂ hy₂)
        (valued_sub_le hy₁ (valued_negY_le hW hx₂ hy₂)),
      redCoord_negY hW hx₂ hy₂ (valued_negY_le hW hx₂ hy₂),
      (adicRedCurve W₀).slope_of_Y_ne hXeq hYne, ← hXeq, ← hYeq]
    ring
  ·
    have hxx : x₁ ≠ x₂ := fun h ↦ hXeq (congrArg (IsLocalRing.residue _) (Subtype.ext h))
    have hden : Valued.v (x₁ - x₂) ≤ 1 := valued_sub_le hx₁ hx₂
    have hnum : Valued.v (y₁ - y₂) ≤ 1 := valued_sub_le hy₁ hy₂
    have hdenu : IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨x₁ - x₂, (mem_adicCompletionIntegers R K v).2 hden⟩ :
        v.adicCompletionIntegers K) ≠ 0 := by
      rw [res_sub hx₁ hx₂ hden]; exact sub_ne_zero.mpr hXeq
    rw [show (⟨W.slope x₁ x₂ y₁ y₂, (mem_adicCompletionIntegers R K v).2 hℓ⟩ :
        v.adicCompletionIntegers K) = ⟨(y₁ - y₂) / (x₁ - x₂),
          (mem_adicCompletionIntegers R K v).2 (W.slope_of_X_ne hxx ▸ hℓ)⟩ from
        Subtype.ext (W.slope_of_X_ne hxx),
      residue_div' hnum hden hdenu (W.slope_of_X_ne hxx ▸ hℓ),
      res_sub hx₁ hx₂ hden, res_sub hy₁ hy₂ hnum,
      (adicRedCurve W₀).slope_of_X_ne hXeq]

omit [DecidableEq (ResidueField (v.adicCompletionIntegers K))] in
include hW in

lemma valued_slope_le {x₁ x₂ y₁ y₂ : v.adicCompletion K} (hx₁ : Valued.v x₁ ≤ 1)
    (hx₂ : Valued.v x₂ ≤ 1) (hy₁ : Valued.v y₁ ≤ 1) (hy₂ : Valued.v y₂ ≤ 1)
    (hc₁ : W.Equation x₁ y₁) (hc₂ : W.Equation x₂ y₂)
    (hne : ¬ (IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨x₁, hx₁⟩ : v.adicCompletionIntegers K) = IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, hx₂⟩ ∧
      IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₁, hy₁⟩ = (adicRedCurve W₀).negY (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, hx₂⟩) (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₂, hy₂⟩))) :
    Valued.v (W.slope x₁ x₂ y₁ y₂) ≤ 1 := by
  classical
  by_cases hXeq : IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨x₁, hx₁⟩ : v.adicCompletionIntegers K) = IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, hx₂⟩
  · have hDu := residue_sub_negY_ne_zero hW hx₂ hy₁ hy₂ (fun h ↦ hne ⟨hXeq, h⟩)
    rw [slope_eq_div hc₁ hc₂ (ne_zero_of_residue_ne _ hDu), map_div₀,
      valued_coe_isUnit ((residue_ne_zero_iff_isUnit _).mp hDu), div_one]
    exact valued_ficoNum_le hW hx₁ hx₂ hy₁
  · have hxx : x₁ ≠ x₂ := fun h ↦ hXeq (congrArg (IsLocalRing.residue _) (Subtype.ext h))
    have hdenu : IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨x₁ - x₂, valued_sub_le hx₁ hx₂⟩ : v.adicCompletionIntegers K) ≠ 0 := by
      rw [res_sub hx₁ hx₂ (valued_sub_le hx₁ hx₂)]; exact sub_ne_zero.mpr hXeq
    rw [W.slope_of_X_ne hxx, map_div₀,
      valued_coe_isUnit ((residue_ne_zero_iff_isUnit _).mp hdenu), div_one]
    exact valued_sub_le hy₁ hy₂

end

section

variable [W.IsElliptic] [DecidableEq (v.adicCompletion K)] [CharZero K]

include hW in

private lemma add_self_mem_filtration_of_slope {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hψ : y₀ ≠ W.negY x₀ y₀)
    (hs : exp (1 : ℤ) ≤ Valued.v (W.slope x₀ x₀ y₀ y₀)) :
    (.some x₀ y₀ h₀ : W.Point) + .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  have ha₁ : Valued.v W.a₁ ≤ 1 := valued_a₁ hW
  have ha₂ : Valued.v W.a₂ ≤ 1 := valued_a₂ hW
  rw [Point.add_some (fun hc ↦ hψ hc.2), some_mem_filtration, Affine.addX]
  set L : v.adicCompletion K := W.slope x₀ x₀ y₀ y₀ with hL
  have hL1 : (1 : ℤᵐ⁰) < Valued.v L := lt_of_lt_of_le (by rw [← exp_zero, exp_lt_exp]; lia) hs
  have hbig : ∀ c : ℤᵐ⁰, c ≤ 1 → c < Valued.v L ^ 2 := fun c hc ↦
    lt_of_le_of_lt hc (by
      calc (1 : ℤᵐ⁰) < Valued.v L := hL1
        _ = Valued.v L ^ 1 := (pow_one _).symm
        _ < Valued.v L ^ 2 := pow_lt_pow_right₀ hL1 (by lia))
  have hrest : Valued.v (W.a₁ * L - W.a₂ - x₀ - x₀) < Valued.v L ^ 2 := by
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt ?_ (hbig _ ha₂))) (hbig _ hx₀))) (hbig _ hx₀))
    rw [map_mul]
    calc Valued.v W.a₁ * Valued.v L ≤ 1 * Valued.v L := mul_le_mul' ha₁ le_rfl
      _ = Valued.v L ^ 1 := by rw [one_mul, pow_one]
      _ < Valued.v L ^ 2 := pow_lt_pow_right₀ hL1 (by lia)
  rw [show L ^ 2 + W.a₁ * L - W.a₂ - x₀ - x₀ = L ^ 2 + (W.a₁ * L - W.a₂ - x₀ - x₀) by ring,
    Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact hrest), map_pow]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left' hs 2)
  rw [← exp_nsmul, nsmul_eq_mul]
  norm_num

include hW in

private lemma sub_mem_filtration_of_eq {x y x₀ y₀ : v.adicCompletion K} (h : W.Nonsingular x y)
    (h₀ : W.Nonsingular x₀ y₀) (hx : x = x₀) (hy : y = y₀) :
    (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  rw [show (.some x y h : W.Point) = .some x₀ y₀ h₀ by subst hx hy; rfl, sub_self]
  exact zero_mem _

end

variable [W₀.IsElliptic]

include hW in

lemma adicRed_nonsingular {x y : v.adicCompletion K} (h : W.Equation x y)
    (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    (adicRedCurve W₀).Nonsingular (IsLocalRing.residue _ ⟨x, hx⟩)
      (IsLocalRing.residue _ ⟨y, hy⟩) := by
  rw [← equation_iff_nonsingular]
  exact Equation.map (IsLocalRing.residue (v.adicCompletionIntegers K))
    (equation_integral hW h hx hy)

include hW in

noncomputable def adicRed : W.Point → (adicRedCurve W₀).Point
  | .zero => 0
  | .some x y h =>
      if hx : exp (2 : ℤ) ≤ Valued.v x then 0
      else
        .some (IsLocalRing.residue _ ⟨x, (integral_of_not_mem hW h.left hx).1⟩)
              (IsLocalRing.residue _ ⟨y, (integral_of_not_mem hW h.left hx).2⟩)
              (adicRed_nonsingular hW h.left (integral_of_not_mem hW h.left hx).1
                (integral_of_not_mem hW h.left hx).2)

@[simp] lemma adicRed_zero : adicRed hW (0 : W.Point) = 0 := rfl

include hW in

lemma adicRed_some_of_mem {x y : v.adicCompletion K} {h : W.Nonsingular x y}
    (hx : exp (2 : ℤ) ≤ Valued.v x) : adicRed hW (.some x y h) = 0 :=
  dif_pos hx

include hW in

lemma adicRed_some_of_not_mem {x y : v.adicCompletion K} {h : W.Nonsingular x y}
    (hx : ¬ exp (2 : ℤ) ≤ Valued.v x) :
    adicRed hW (.some x y h)
      = .some (IsLocalRing.residue _ ⟨x, (integral_of_not_mem hW h.left hx).1⟩)
          (IsLocalRing.residue _ ⟨y, (integral_of_not_mem hW h.left hx).2⟩)
          (adicRed_nonsingular hW h.left (integral_of_not_mem hW h.left hx).1
            (integral_of_not_mem hW h.left hx).2) :=
  dif_neg hx

include hW in

lemma adicRed_neg (P : W.Point) : adicRed hW (-P) = - adicRed hW P := by
  match P with
  | .zero => rfl
  | .some x y h =>
      by_cases hx : exp (2 : ℤ) ≤ Valued.v x
      · rw [Point.neg_some, adicRed_some_of_mem hW hx, adicRed_some_of_mem hW hx]; simp
      · rw [Point.neg_some, adicRed_some_of_not_mem hW hx, adicRed_some_of_not_mem hW hx,
          Point.neg_some, Point.some.injEq]
        exact ⟨rfl, redCoord_negY hW
          (integral_of_not_mem hW h.left hx).1 (integral_of_not_mem hW h.left hx).2
          (valued_negY_le hW (integral_of_not_mem hW h.left hx).1
            (integral_of_not_mem hW h.left hx).2)⟩

include hW in

private lemma unit_deriv {x₀ y₀ : v.adicCompletion K} (h₀ : W.Nonsingular x₀ y₀)
    (hx₀ : Valued.v x₀ ≤ 1) (hy₀ : Valued.v y₀ ≤ 1) :
    Valued.v (y₀ - W.negY x₀ y₀) = 1 ∨
      Valued.v (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) = 1 := by
  have hnegYint : Valued.v (W.negY x₀ y₀) ≤ 1 := valued_negY_le hW hx₀ hy₀
  have hψint : Valued.v (y₀ - W.negY x₀ y₀) ≤ 1 := valued_sub_le hy₀ hnegYint

  set φ₀ : v.adicCompletionIntegers K :=
    ⟨W.a₁, valued_a₁ hW⟩ * ⟨y₀, hy₀⟩ - (⟨x₀, hx₀⟩ ^ 2 + ⟨x₀, hx₀⟩ ^ 2 + ⟨x₀, hx₀⟩ ^ 2
      + (⟨W.a₂, valued_a₂ hW⟩ * ⟨x₀, hx₀⟩ + ⟨W.a₂, valued_a₂ hW⟩ * ⟨x₀, hx₀⟩)
      + ⟨W.a₄, valued_a₄ hW⟩) with hφ₀
  have hφint : Valued.v (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) ≤ 1 := by
    rw [show W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄) = (φ₀ : v.adicCompletion K)
      from by rw [hφ₀]; push_cast; ring]
    exact valued_coe_le_one _
  have hresψ : IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨y₀ - W.negY x₀ y₀, hψint⟩ : v.adicCompletionIntegers K)
      = IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₀, hy₀⟩ - (adicRedCurve W₀).negY (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₀, hx₀⟩) (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₀, hy₀⟩) := by
    rw [res_sub hy₀ hnegYint hψint, redCoord_negY hW hx₀ hy₀ hnegYint]
  have hresφ : IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄), hφint⟩ :
        v.adicCompletionIntegers K)
      = (adicRedCurve W₀).a₁ * IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₀, hy₀⟩
        - (3 * IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₀, hx₀⟩ ^ 2 + 2 * (adicRedCurve W₀).a₂ * IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₀, hx₀⟩
          + (adicRedCurve W₀).a₄) := by
    rw [← res_a₁ hW, ← res_a₂ hW, ← res_a₄ hW,
      show (⟨W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄), hφint⟩ : v.adicCompletionIntegers K)
        = φ₀ from Subtype.ext (by rw [hφ₀]; push_cast; ring), hφ₀]
    simp only [map_sub, map_add, map_mul, map_pow]
    ring
  rcases nonsingular_deriv_disj (adicRed_nonsingular hW h₀.left hx₀ hy₀) with hφ | hψ
  · exact Or.inr (valued_eq_one_of_residue_ne hφint (fun h ↦ hφ (hresφ.symm.trans h)))
  · exact Or.inl (valued_eq_one_of_residue_ne hψint (fun h ↦ hψ (hresψ.symm.trans h)))

variable [W.IsElliptic] [DecidableEq (v.adicCompletion K)] [CharZero K]

include hW in

lemma adicRed_eq_zero_iff {P : W.Point} : adicRed hW P = 0 ↔ P ∈ filtration hW 0 := by
  match P with
  | .zero => exact iff_of_true rfl zero_mem_filtration
  | .some x y h =>
      rw [some_mem_filtration]
      by_cases hx : exp (2 : ℤ) ≤ Valued.v x
      · exact iff_of_true (adicRed_some_of_mem hW hx) (le_trans (exp_le_exp.mpr (by lia)) hx)
      · refine iff_of_false ?_ (fun hc ↦ hx (le_trans (exp_le_exp.mpr (by lia)) hc))
        rw [adicRed_some_of_not_mem hW hx]; exact Point.some_ne_zero _

include hW in

private lemma add_self_mem_filtration_of_sub_negY_small {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hy₀ : Valued.v y₀ ≤ 1)
    (hψsmall : Valued.v (y₀ - W.negY x₀ y₀) ≤ exp (-1 : ℤ)) (hψ0 : y₀ - W.negY x₀ y₀ ≠ 0) :
    (.some x₀ y₀ h₀ : W.Point) + .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  have hφ1 : Valued.v (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) = 1 := by
    rcases unit_deriv hW h₀ hx₀ hy₀ with hψ1 | hφ1
    · exact absurd hψsmall (by rw [hψ1, ← exp_zero, exp_le_exp]; lia)
    · exact hφ1
  have hψne : y₀ ≠ W.negY x₀ y₀ := fun hc ↦ hψ0 (sub_eq_zero.mpr hc)
  refine add_self_mem_filtration_of_slope hW h₀ hx₀ hψne ?_
  rw [W.slope_of_Y_ne rfl hψne, map_div₀]
  obtain ⟨dψ, hdψ⟩ : ∃ dψ : ℤ, Valued.v (y₀ - W.negY x₀ y₀) = exp dψ :=
    ⟨_, (exp_log (by simpa using hψ0)).symm⟩
  have hnumφ : Valued.v (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀) = 1 := by
    rw [show 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀
        = -(W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) by ring, Valuation.map_neg, hφ1]
  have hdψ' : dψ ≤ -1 := by rwa [hdψ, exp_le_exp] at hψsmall
  rw [hnumφ, hdψ, ← exp_zero, ← exp_sub, exp_le_exp]
  lia

include hW in

private lemma sub_mem_filtration_of_close_of_X_ne {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hy₀ : Valued.v y₀ ≤ 1)
    {x y : v.adicCompletion K} (h : W.Nonsingular x y) (hxx : x ≠ x₀)
    (hx : Valued.v (x - x₀) ≤ exp (-1 : ℤ)) (hy : Valued.v (y - y₀) ≤ exp (-1 : ℤ)) :
    (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  refine sub_mem_filtration_of_slope h₀ h hxx hx₀ (valued_le_one_of_sub hx hx₀) ?_
  rcases unit_deriv hW h₀ hx₀ hy₀ with hψ1 | hφ1
  ·
    have hnum : Valued.v (y - W.negY x₀ y₀) = 1 := by
      rw [show y - W.negY x₀ y₀ = (y₀ - W.negY x₀ y₀) + (y - y₀) by ring,
        Valuation.map_add_eq_of_lt_left, hψ1]
      refine lt_of_le_of_lt hy ?_
      rw [hψ1, ← exp_zero, exp_lt_exp]; lia
    obtain ⟨dx, hdx⟩ : ∃ dx : ℤ, Valued.v (x - x₀) = exp dx :=
      ⟨_, (exp_log (by simpa using sub_ne_zero.mpr hxx)).symm⟩
    have hdx' : dx ≤ -1 := by rwa [hdx, exp_le_exp] at hx
    rw [map_div₀, hnum, hdx, ← exp_zero, ← exp_sub, exp_le_exp]
    lia
  ·
    have hid : (y - W.negY x₀ y₀) * (y - y₀) = (x - x₀) *
        (x ^ 2 + x * x₀ + x₀ ^ 2 + W.a₂ * (x + x₀) + W.a₄ - W.a₁ * y) := by
      rw [Affine.negY]
      linear_combination (W.equation_iff x y).mp h.left - (W.equation_iff x₀ y₀).mp h₀.left
    have hval := congrArg Valued.v hid
    rw [map_mul, map_mul, valued_num_of_two_torsion hW hx₀ (hφ1.trans exp_zero.symm)
      (by norm_num) hx hy] at hval
    exact exp_one_le_valued_slope hxx (by norm_num) hy hval

include hW in

private lemma exists_level_one_sub_mem {x₀ y₀ : v.adicCompletion K} (h₀ : W.Nonsingular x₀ y₀)
    (hx₀ : Valued.v x₀ ≤ 1) (hy₀ : Valued.v y₀ ≤ 1) {x y : v.adicCompletion K}
    (h : W.Nonsingular x y) (hx : Valued.v (x - x₀) ≤ exp (-1 : ℤ))
    (hy : Valued.v (y - y₀) ≤ exp (-1 : ℤ)) :
    (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  rcases eq_or_ne x x₀ with heq | hxx
  ·
    subst x
    rcases W.Y_eq_of_X_eq h.left h₀.left rfl with hy' | hy'
    · exact sub_mem_filtration_of_eq hW h h₀ rfl hy'
    · have hψsmall : Valued.v (y₀ - W.negY x₀ y₀) ≤ exp (-1 : ℤ) := by
        rw [show y₀ - W.negY x₀ y₀ = -(y - y₀) by rw [hy']; ring, Valuation.map_neg]; exact hy
      rcases eq_or_ne (y₀ - W.negY x₀ y₀) 0 with hψ0 | hψ0
      · refine sub_mem_filtration_of_eq hW h h₀ rfl ?_
        rw [hy', ← sub_eq_zero, show W.negY x₀ y₀ - y₀ = -(y₀ - W.negY x₀ y₀) by ring,
          hψ0, neg_zero]
      ·
        have hP : (.some x₀ y h : W.Point) = -.some x₀ y₀ h₀ := by
          rw [Point.neg_some]; subst hy'; rfl
        rw [hP, show -(.some x₀ y₀ h₀ : W.Point) - .some x₀ y₀ h₀
            = -(.some x₀ y₀ h₀ + .some x₀ y₀ h₀) by abel]
        exact neg_mem (add_self_mem_filtration_of_sub_negY_small hW h₀ hx₀ hy₀ hψsmall hψ0)
  · exact sub_mem_filtration_of_close_of_X_ne hW h₀ hx₀ hy₀ h hxx hx hy

include hW in

lemma sub_mem_filtration_of_red_eq {P Q : W.Point} (hPQ : adicRed hW P = adicRed hW Q) :
    P - Q ∈ filtration hW 0 := by
  by_cases hQ0 : Q ∈ filtration hW 0
  · exact AddSubgroup.sub_mem _
      ((adicRed_eq_zero_iff hW).mp (hPQ.trans ((adicRed_eq_zero_iff hW).mpr hQ0))) hQ0
  · have hP0 : P ∉ filtration hW 0 := fun h ↦ hQ0
      ((adicRed_eq_zero_iff hW).mp (hPQ.symm.trans ((adicRed_eq_zero_iff hW).mpr h)))
    rcases P with _ | ⟨x, y, hxy⟩
    · exact absurd zero_mem_filtration hP0
    rcases Q with _ | ⟨x₀, y₀, h₀⟩
    · exact absurd zero_mem_filtration hQ0
    have hPm : ¬ exp (2 : ℤ) ≤ Valued.v x := fun hc ↦ hP0 (some_mem_filtration.mpr hc)
    have hQm : ¬ exp (2 : ℤ) ≤ Valued.v x₀ := fun hc ↦ hQ0 (some_mem_filtration.mpr hc)
    obtain ⟨hxi, hyi⟩ := integral_of_not_mem hW hxy.left hPm
    obtain ⟨hxi₀, hyi₀⟩ := integral_of_not_mem hW h₀.left hQm
    rw [adicRed_some_of_not_mem hW hPm, adicRed_some_of_not_mem hW hQm, Point.some.injEq] at hPQ
    refine exists_level_one_sub_mem hW h₀ hxi₀ hyi₀ hxy ?_ ?_
    · refine mem_maximalIdeal_iff (x := ⟨x - x₀, valued_sub_le hxi hxi₀⟩) |>.mp
        (residue_eq_zero_iff _ |>.mp ?_)
      rw [res_sub hxi hxi₀ (valued_sub_le hxi hxi₀), hPQ.1, sub_self]
    · refine mem_maximalIdeal_iff (x := ⟨y - y₀, valued_sub_le hyi hyi₀⟩) |>.mp
        (residue_eq_zero_iff _ |>.mp ?_)
      rw [res_sub hyi hyi₀ (valued_sub_le hyi hyi₀), hPQ.2, sub_self]

include hW in

lemma eq_zero_of_isOfFinAddOrder_of_adicRed_eq_zero {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1))
    {P : W.Point} (hP : IsOfFinAddOrder P) (h0 : adicRed hW P = 0) : P = 0 :=
  eq_zero_of_isOfFinAddOrder_of_mem_filtration hp hpmem hpram ((adicRed_eq_zero_iff hW).mp h0) hP

variable [DecidableEq (IsLocalRing.ResidueField (v.adicCompletionIntegers K))]

include hW in

private lemma adicRed_add_of_reduced_ne_neg {x₁ x₂ y₁ y₂ : v.adicCompletion K}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hP : ¬ exp (2 : ℤ) ≤ Valued.v x₁) (hQ : ¬ exp (2 : ℤ) ≤ Valued.v x₂)
    (hne : adicRed hW (.some x₁ y₁ h₁) ≠ -adicRed hW (.some x₂ y₂ h₂)) :
    ((.some x₁ y₁ h₁ : W.Point) + .some x₂ y₂ h₂ ∉ filtration hW 0) ∧
      adicRed hW (.some x₁ y₁ h₁ + .some x₂ y₂ h₂)
        = adicRed hW (.some x₁ y₁ h₁) + adicRed hW (.some x₂ y₂ h₂) := by
  obtain ⟨hx₁, hy₁⟩ := integral_of_not_mem hW h₁.left hP
  obtain ⟨hx₂, hy₂⟩ := integral_of_not_mem hW h₂.left hQ
  have hne_res : ¬ (IsLocalRing.residue (v.adicCompletionIntegers K)  (⟨x₁, hx₁⟩ : v.adicCompletionIntegers K) = IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, hx₂⟩ ∧
      IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₁, hy₁⟩ = (adicRedCurve W₀).negY (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨x₂, hx₂⟩) (IsLocalRing.residue (v.adicCompletionIntegers K)  ⟨y₂, hy₂⟩)) := fun ⟨e1, e2⟩ ↦
    hne (by rw [adicRed_some_of_not_mem hW hP, adicRed_some_of_not_mem hW hQ, Point.neg_some,
      Point.some.injEq]; exact ⟨e1, e2⟩)
  have hxy : ¬ (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := not_eq_and_eq_negY hW hx₁ hx₂ hy₁ hy₂ hne_res
  have hℓ : Valued.v (W.slope x₁ x₂ y₁ y₂) ≤ 1 :=
    valued_slope_le hW hx₁ hx₂ hy₁ hy₂ h₁.left h₂.left hne_res
  have haXint : Valued.v (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) ≤ 1 := by
    rw [coe_addX hW hx₁ hx₂ hℓ]; exact valued_coe_le_one _
  have haYint : Valued.v (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂)) ≤ 1 := by
    rw [coe_addY hW hx₁ hx₂ hy₁ hℓ]; exact valued_coe_le_one _
  have hsum : (.some x₁ y₁ h₁ : W.Point) + .some x₂ y₂ h₂
      = .some (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂))
        (nonsingular_add h₁ h₂ hxy) := Point.add_some hxy
  have hslope := red_slope hW hx₁ hx₂ hy₁ hy₂ h₁.left h₂.left hℓ hne_res
  have hgate := not_exp_two_le_of_le_one haXint
  refine ⟨by rw [hsum, some_mem_filtration]; exact hgate, ?_⟩
  rw [hsum, adicRed_some_of_not_mem hW hgate, adicRed_some_of_not_mem hW hP,
    adicRed_some_of_not_mem hW hQ, Point.add_some hne_res, Point.some.injEq]
  exact ⟨(redCoord_addX hW hx₁ hx₂ hℓ haXint).trans (by rw [hslope]),
    (redCoord_addY hW hx₁ hx₂ hy₁ hℓ haYint).trans (by rw [hslope])⟩

include hW in

private lemma adicRed_add_of_not_mem {P Q : W.Point} (hP : P ∉ filtration hW 0)
    (hQ : Q ∉ filtration hW 0) : adicRed hW (P + Q) = adicRed hW P + adicRed hW Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd zero_mem_filtration hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd zero_mem_filtration hQ
  have hPm : ¬ exp (2 : ℤ) ≤ Valued.v x₁ := fun hc ↦ hP (some_mem_filtration.mpr hc)
  have hQm : ¬ exp (2 : ℤ) ≤ Valued.v x₂ := fun hc ↦ hQ (some_mem_filtration.mpr hc)
  by_cases hop : adicRed hW (.some x₁ y₁ h₁) = - adicRed hW (.some x₂ y₂ h₂)
  · rw [hop, neg_add_cancel, adicRed_eq_zero_iff hW, ← sub_neg_eq_add]
    exact sub_mem_filtration_of_red_eq hW (hop.trans (adicRed_neg hW _).symm)
  · exact (adicRed_add_of_reduced_ne_neg hW h₁ h₂ hPm hQm hop).2

omit [DecidableEq (ResidueField (v.adicCompletionIntegers K))] in
include hW in

private lemma adicRed_add_of_mem_left {P : W.Point} (hP : P ∈ filtration hW 0) (Q : W.Point) :
    adicRed hW (P + Q) = adicRed hW Q := by
  classical
  by_cases hQ : Q ∈ filtration hW 0
  · rw [(adicRed_eq_zero_iff hW).mpr (add_mem hP hQ), (adicRed_eq_zero_iff hW).mpr hQ]
  · have hPQ : P + Q ∉ filtration hW 0 := fun h ↦ hQ (by simpa using AddSubgroup.sub_mem _ h hP)
    have hnQ : -Q ∉ filtration hW 0 := fun h ↦ hQ (by simpa using neg_mem h)
    have key := adicRed_add_of_not_mem hW hPQ hnQ
    rwa [show P + Q + -Q = P from by abel, adicRed_neg, (adicRed_eq_zero_iff hW).mpr hP, eq_comm, add_neg_eq_zero] at key

include hW in

lemma adicRed_add (P Q : W.Point) : adicRed hW (P + Q) = adicRed hW P + adicRed hW Q := by
  by_cases hP : P ∈ filtration hW 0
  · rw [adicRed_add_of_mem_left hW hP, (adicRed_eq_zero_iff hW).mpr hP, zero_add]
  · by_cases hQ : Q ∈ filtration hW 0
    · rw [add_comm P Q, adicRed_add_of_mem_left hW hQ, (adicRed_eq_zero_iff hW).mpr hQ, add_zero]
    · exact adicRed_add_of_not_mem hW hP hQ

include hW in

noncomputable def adicRedHom : W.Point →+ (adicRedCurve W₀).Point :=
  AddMonoidHom.mk' (adicRed hW) (adicRed_add hW)

@[simp] lemma coe_adicRedHom : ⇑(adicRedHom hW) = adicRed hW := rfl

include hW in

lemma nsmul_eq_zero_of_adicRed_nsmul_eq_zero {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1))
    {P : W.Point} (hP : IsOfFinAddOrder P) {m : ℕ} (h : m • adicRed hW P = 0) :
    m • P = 0 :=
  eq_zero_of_isOfFinAddOrder_of_adicRed_eq_zero hW hp hpmem hpram hP.nsmul
    (by simpa only [← coe_adicRedHom hW, map_nsmul] using h)

include hW in

lemma addOrderOf_adicRed {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1))
    {P : W.Point} (hP : IsOfFinAddOrder P) : addOrderOf (adicRed hW P) = addOrderOf P :=
  Nat.dvd_antisymm
    (addOrderOf_dvd_of_nsmul_eq_zero
      (by rw [← coe_adicRedHom hW, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]))
    (addOrderOf_dvd_of_nsmul_eq_zero
      (nsmul_eq_zero_of_adicRed_nsmul_eq_zero hW hp hpmem hpram hP (addOrderOf_nsmul_eq_zero _)))

end WeierstrassCurve.Affine

end
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D81 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D29 === -/
section
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source EllipticCurves/X18SelmerLocal.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

section

open Polynomial IsDedekindDomain

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)

section BaseChange

variable {L₀ : Type*} [Field L₀] (σ : K →+* L₀)

lemma map_f : (W.map σ).toAffine.f = W.f.map σ := by
  simp only [f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, map_a₂, map_a₄, map_a₆]

instance [W.IsCharNeTwoNF] : (W.map σ).IsCharNeTwoNF where
  a₁ := by simp [map_a₁]
  a₃ := by simp [map_a₃]

lemma eval_map_f (x : K) : (W.map σ).toAffine.f.eval (σ x) = σ (W.f.eval x) := by
  rw [map_f, Polynomial.eval_map, Polynomial.eval₂_at_apply]

lemma map_fCofactor (x : K) :
    (W.fCofactor x).map σ = (W.map σ).toAffine.fCofactor (σ x) := by
  simp only [fCofactor, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, map_a₂, map_a₄, map_add, map_mul, map_pow]

variable (L : Type*) [Field L] [Algebra K L]

instance [W.IsCharNeTwoNF] : (W⁄L).IsCharNeTwoNF :=
  inferInstanceAs (W.map (algebraMap K L)).IsCharNeTwoNF

lemma eval_baseChange_f (x : K) :
    (W⁄L).toAffine.f.eval (algebraMap K L x) = algebraMap K L (W.f.eval x) :=
  W.eval_map_f (algebraMap K L) x

lemma baseChange_fCofactor (x : K) :
    (W.fCofactor x).map (algebraMap K L) = (W⁄L).toAffine.fCofactor (algebraMap K L x) :=
  W.map_fCofactor (algebraMap K L) x

lemma baseChange_f : (W⁄L).toAffine.f = W.f.map (algebraMap K L) :=
  W.map_f (algebraMap K L)

lemma baseChange_discr_f : (W⁄L).toAffine.f.discr = algebraMap K L W.f.discr := by
  change (W.map (algebraMap K L)).toAffine.f.discr = _
  rw [discr_f, discr_f]
  simp only [map_a₂, map_a₄, map_a₆, map_sub, map_add, map_mul, map_pow, map_ofNat]

noncomputable def mapA : W.A →+* (W⁄L).toAffine.A :=
  AdjoinRoot.map (algebraMap K L) W.f (W⁄L).toAffine.f (W.baseChange_f L).dvd

@[simp]
lemma mapA_mk (p : K[X]) :
    W.mapA L (AdjoinRoot.mk W.f p) = AdjoinRoot.mk (W⁄L).toAffine.f (p.map (algebraMap K L)) :=
  AdjoinRoot.map_mk _ _ _

noncomputable def localRes : W.M →* Units.modPow (W⁄L).toAffine.A 2 :=
  Units.modPow.map (W.mapA L).toMonoidHom 2

@[simp]
lemma localRes_mk (u : W.Aˣ) :
    W.localRes L (QuotientGroup.mk u) =
      QuotientGroup.mk (Units.map (W.mapA L).toMonoidHom u) :=
  rfl

@[simp]
lemma localRes_unit {a : W.A} (ha : IsUnit a) :
    W.localRes L (ha.unit : W.M) =
      ((ha.map (W.mapA L).toMonoidHom).unit : Units.modPow (W⁄L).toAffine.A 2) := by
  rw [localRes, Units.modPow.map_unit]

lemma norm_mapA (a : W.A) :
    Algebra.norm L (W.mapA L a) = algebraMap K L (Algebra.norm K a) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [mapA_mk, AdjoinRoot.norm_mk_eq_resultant (W⁄L).toAffine.monic_f,
    AdjoinRoot.norm_mk_eq_resultant W.monic_f, W.baseChange_f,
    natDegree_map_eq_of_injective (algebraMap K L).injective,
    natDegree_map_eq_of_injective (algebraMap K L).injective, resultant_map_map]

lemma normM_localRes (a : W.M) :
    normM (W := (W⁄L).toAffine) (W.localRes L a) =
      Units.modPow.map (algebraMap K L).toMonoidHom 2 (W.normM a) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ a
  simp only [QuotientGroup.mk'_apply, localRes_mk, normM, Units.modPow.map_mk]
  exact congrArg _ (Units.ext (by simpa using W.norm_mapA L u))

variable [W.IsElliptic] [W.IsCharNeTwoNF]

instance : (W⁄L).IsElliptic := inferInstanceAs (W.map (algebraMap K L)).IsElliptic

variable [DecidableEq L]

noncomputable def localCondition : Subgroup W.M :=
  ((μ (W := (W⁄L).toAffine)).range).comap (W.localRes L)

lemma mem_localCondition_iff {a : W.M} :
    a ∈ W.localCondition L ↔ W.localRes L a ∈ (μ (W := (W⁄L).toAffine)).range :=
  Subgroup.mem_comap

variable [DecidableEq K]

theorem localRes_μX (x : K) :
    W.localRes L (W.μX x) = μX (W := (W⁄L).toAffine) (algebraMap K L x) := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · have hxL : (W⁄L).toAffine.f.eval (algebraMap K L x) = 0 := by
      rw [W.eval_baseChange_f, hx, map_zero]
    rw [μX_of_eval_f_eq_zero hxL, μX_of_eval_f_eq_zero hx, localRes_unit]
    refine congrArg _ (Units.ext ?_)
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, mapA_mk, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, W.baseChange_fCofactor]
  · have hxL : (W⁄L).toAffine.f.eval (algebraMap K L x) ≠ 0 := by
      rw [W.eval_baseChange_f]
      exact fun h0 ↦ hx ((map_eq_zero _).mp h0)
    rw [μX_of_eval_f_ne_zero hxL, μX_of_eval_f_ne_zero hx, localRes_unit]
    refine congrArg _ (Units.ext ?_)
    rw [IsUnit.unit_spec, IsUnit.unit_spec]
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, mapA_mk, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X]

theorem localRes_comp_μ :
    (W.localRes L).comp (μ (W := W)) =
      (μ (W := (W⁄L).toAffine)).comp (AddMonoidHom.toMultiplicative (W.pointMap L)) := by
  refine MonoidHom.ext fun P' ↦ ?_
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    μ_apply]
  cases P with
  | zero =>
      rw [show (Point.zero : W.Point) = 0 from rfl, μ₀_zero, map_one, W.pointMap_zero L,
        μ₀_zero (W := (W⁄L).toAffine)]
  | some x y hP =>
      rw [μ₀_some, W.pointMap_some L hP, μ₀_some (W := (W⁄L).toAffine), W.localRes_μX L x]

theorem range_μ_le_localCondition : (μ (W := W)).range ≤ W.localCondition L := by
  rw [localCondition, ← Subgroup.map_le_iff_le_comap, MonoidHom.map_range, localRes_comp_μ]
  rintro _ ⟨P, rfl⟩
  exact ⟨_, rfl⟩

end BaseChange

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine

open NumberField

variable {F : Type*} [Field F] [NumberField F] (W : Affine F)

instance instFiniteQuotientAsIdeal (v : HeightOneSpectrum (𝓞 F)) :
    Finite (𝓞 F ⧸ v.asIdeal) :=
  v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot

variable [W.IsElliptic] [W.IsCharNeTwoNF]

private lemma index_range_nsmul_two (v : HeightOneSpectrum (𝓞 F)) :
    (nsmulAddMonoidHom (α := (HeightOneSpectrum.adicCompletionIntegers F v)) 2).range.index =
      Nat.card (𝓞 F ⧸ v.asIdeal) ^
        (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors := by
  have h2v : Valued.v (algebraMap (HeightOneSpectrum.adicCompletionIntegers F v) (HeightOneSpectrum.adicCompletion F v) (2 : (HeightOneSpectrum.adicCompletionIntegers F v))) =
      WithZero.exp (-((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors : ℤ)) := by
    rw [map_ofNat, ← map_ofNat (algebraMap F (HeightOneSpectrum.adicCompletion F v)) 2,
      show Valued.v (algebraMap F (HeightOneSpectrum.adicCompletion F v) (2 : F)) = v.valuation F 2 from
        v.valuedAdicCompletion_eq_valuation' 2,
      ← map_ofNat (algebraMap (𝓞 F) F) 2, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_if_neg v two_ne_zero]
  rw [AddMonoidHom.range_nsmulAddMonoidHom, Nat.cast_ofNat]
  calc (Ideal.span {(2 : (HeightOneSpectrum.adicCompletionIntegers F v))}).toAddSubgroup.index
      = Nat.card ((HeightOneSpectrum.adicCompletionIntegers F v) ⧸ Ideal.span {(2 : (HeightOneSpectrum.adicCompletionIntegers F v))}) := rfl
    _ = Nat.card ((HeightOneSpectrum.adicCompletionIntegers F v) ⧸ IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers F v) ^ (Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors) :=
        Nat.card_congr (Ideal.quotEquivOfEq (v.span_singleton_eq_maximalIdeal_pow h2v)).toEquiv
    _ = Submodule.cardQuot (IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers F v) ^ (Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors) :=
        (Submodule.cardQuot_apply _).symm
    _ = Submodule.cardQuot (IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers F v)) ^ (Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors :=
        cardQuot_pow_of_prime (IsDiscreteValuationRing.not_a_field _)
    _ = Nat.card (𝓞 F ⧸ v.asIdeal) ^ (Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors := by
        rw [Submodule.cardQuot_apply,
          ← Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv]

theorem card_range_μ_adicCompletion (v : HeightOneSpectrum (𝓞 F)) [DecidableEq (HeightOneSpectrum.adicCompletion F v)] :
    Nat.card (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range =
      Nat.card (nsmulAddMonoidHom (α := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).Point) 2).ker *
        Nat.card (𝓞 F ⧸ v.asIdeal) ^
          (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors := by
  obtain ⟨U, hUfin, ⟨e⟩⟩ :=
    exists_finiteIndex_addSubgroup_equiv_adicCompletionIntegers v (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v)))))).toEquiv,
    ker_μ_eq, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
  have hczO : CharZero (HeightOneSpectrum.adicCompletionIntegers F v) :=
    charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective (𝓞 F) (HeightOneSpectrum.adicCompletionIntegers F v))
  have hker : Nat.card ((nsmulAddMonoidHom (α := U) 2)).ker = 1 := by
    have : IsAddTorsionFree U := Function.Injective.isAddTorsionFree e.toAddMonoidHom e.injective
    have hbot : (nsmulAddMonoidHom (α := U) 2).ker = ⊥ :=
      AddMonoidHom.ker_eq_bot _ fun a b hab ↦
        sub_eq_zero.mp ((nsmul_eq_zero_iff_right two_ne_zero).mp (by
          rw [smul_sub]; exact sub_eq_zero.mpr hab))
    rw [hbot]
    exact AddSubgroup.card_bot
  have hchi := AddSubgroup.index_range_nsmul_mul_card_ker U 2
  rw [hker, mul_one] at hchi
  rw [hchi]
  congr 1
  rw [e.index_range_nsmulAddMonoidHom 2, index_range_nsmul_two v]

theorem card_range_μ_adicCompletion_of_two_notMem {v : HeightOneSpectrum (𝓞 F)}
    [DecidableEq (HeightOneSpectrum.adicCompletion F v)] (hv : (2 : 𝓞 F) ∉ v.asIdeal) :
    Nat.card (μ (W := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))))).range =
      Nat.card (nsmulAddMonoidHom (α := (WeierstrassCurve.toAffine (W⁄(HeightOneSpectrum.adicCompletion F v))).Point) 2).ker := by
  have h0 : (Associates.mk v.asIdeal).count
      (Associates.mk (Ideal.span {(2 : 𝓞 F)})).factors = 0 := by
    by_contra h
    have h1 := (v.le_count_iff two_ne_zero 1).mp (Nat.one_le_iff_ne_zero.mpr h)
    rw [pow_one] at h1
    exact hv h1
  rw [W.card_range_μ_adicCompletion v, h0, pow_zero, mul_one]

end WeierstrassCurve.Affine

end
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D29 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalCubicReduction === -/
section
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
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.ExceptionalCubicReduction === -/
