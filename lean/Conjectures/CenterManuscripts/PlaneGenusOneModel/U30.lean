import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.NaiveHeightDescent
import Conjectures.CenterManuscripts.MazurCompositeExclusions.TwoIsogeny
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U15
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D25
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U60
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzVC

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB01.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.Locus49 === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes include combining sources, replacing imports, adapting to
   version 4.36, removing unused results and proving the final
   classification via a valuation argument on duplication.
-/

/- MazurTorsion/NumberTheory/RatNorthcott.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/


/-!
# Northcott's property for the rational logarithmic height

The logarithmic height of a rational number is the logarithm of the maximum of the absolute
value of its normalized numerator and its positive denominator. Consequently, a height bound
places the numerator and denominator in finite integer intervals. This file records that elementary
rational specialization of Northcott's theorem.
-/


namespace MazurTorsion

open Height

/-- The rational numbers of logarithmic height at most `B` form a finite set. -/
theorem finite_rat_logHeight₁_le (B : ℝ) :
    {q : ℚ | logHeight₁ q ≤ B}.Finite := by
  let N := Nat.ceil (Real.exp B)
  let encode : ℚ → ℤ × ℕ := fun q => (q.num, q.den)
  let box : Set (ℤ × ℕ) :=
    Set.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Set.Icc 0 N
  have hbox : box.Finite := by
    exact (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).prod (Set.finite_Icc 0 N)
  have himage : encode '' {q : ℚ | logHeight₁ q ≤ B} ⊆ box := by
    rintro p ⟨q, hq, rfl⟩
    have hmax_real : (max q.num.natAbs q.den : ℝ) ≤ Real.exp B := by
      apply Real.le_exp_of_log_le
      simpa only [Set.mem_ofPred_eq, Rat.logHeight₁_eq_log_max, Nat.cast_max] using hq
    have hmax_cast : (max q.num.natAbs q.den : ℝ) ≤ (N : ℝ) :=
      hmax_real.trans (Nat.le_ceil (Real.exp B))
    have hmax : max q.num.natAbs q.den ≤ N := by
      exact_mod_cast hmax_cast
    have hnum : q.num.natAbs ≤ N := le_trans (le_max_left _ _) hmax
    have hden : q.den ≤ N := le_trans (le_max_right _ _) hmax
    have hnum_upper : q.num ≤ (N : ℤ) := by
      exact Int.le_natAbs.trans (Int.ofNat_le.mpr hnum)
    have hnum_lower : -(N : ℤ) ≤ q.num := by
      have hneg : -q.num ≤ (N : ℤ) :=
        Int.le_natAbs.trans (by simpa only [Int.natAbs_neg] using Int.ofNat_le.mpr hnum)
      omega
    exact ⟨⟨hnum_lower, hnum_upper⟩, ⟨Nat.zero_le _, hden⟩⟩
  refine Set.Finite.of_finite_image (hbox.subset himage) ?_
  intro q _ r _ h
  exact Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The usual logarithmic height on `ℚ` has Northcott's property. -/
instance rationalLogHeightNorthcott : Northcott (logHeight₁ (K := ℚ)) where
  finite_le := finite_rat_logHeight₁_le

end MazurTorsion

/- MazurTorsion/NumberTheory/XZeroFortyNineDescent.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/


/-!
# The two-isogeny descent for the `X₀(49)` model

The modular curve `X₀(49)` is the conductor-`49` elliptic curve
`y² + xy = x³ - x² - 2x - 1`; completing the square and shifting gives the
model

`y² = x(x² + 21x + 112)`

used here.  The two-isogenous curve is `Y² = X(X² - 42X - 7)`.  The
original descent images are `{1, 7}`: negative classes die by positivity,
and the classes `2` and `14` die modulo eight.  The dual images are
`{1, -7}`: the classes `-1` and `7` die by a two-step seven-adic descent.
Consequently every rational point lies in one of the two cosets of
doubling represented by `0` and `(0,0)`, the group is finitely generated
of rank zero, and the duplication argument below shows the rational point group is exactly `{0, (0,0)}`.
-/

namespace MazurTorsion.XZeroFortyNine

/-- The split model of `X₀(49)` used for the descent. -/
def curve : WeierstrassCurve ℚ :=
  ⟨0, 21, 0, 112, 0⟩

instance : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private lemma curve_equation_of_nonsingular
    {U V : ℚ} (hP : curve.toAffine.Nonsingular U V) :
    V ^ 2 = U * (U ^ 2 + 21 * U + 112) := by
  have heq := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  norm_num [curve] at heq
  nlinarith [heq]

/-! ## The dual squareclasses `-1` and `7` are impossible -/

private lemma seven_dvd_of_seven_dvd_sq {c : ℤ}
    (h : (7 : ℤ) ∣ c ^ 2) : (7 : ℤ) ∣ c :=
  Int.Prime.dvd_pow' (by decide) h

private lemma seven_zmod_eq_zero : ((7 : ZMod 7)) = 0 := by decide

private lemma neg_one_leaf_mod_seven :
    ∀ m c : ZMod 7, m ≠ 0 → c ^ 2 ≠ -m ^ 4 := by
  decide

/-- The primitive integral quartic for the dual squareclass `-1` has no
solution: `c² = -m⁴ - 42m²n² + 7n⁴` is impossible for coprime `m, n`. -/
private lemma no_dual_neg_one_class_int
    {m n c : ℤ} (hmn : IsCoprime m n) :
    c ^ 2 ≠ -m ^ 4 - 42 * m ^ 2 * n ^ 2 + 7 * n ^ 4 := by
  intro hc
  have hm7 : (7 : ℤ) ∣ m := by
    by_contra hm
    apply neg_one_leaf_mod_seven (m : ZMod 7) (c : ZMod 7)
      (fun hz ↦ hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m 7).mp hz))
    have := congrArg (fun z : ℤ ↦ (z : ZMod 7)) hc
    push_cast at this
    linear_combination this +
      (-6 * (m : ZMod 7) ^ 2 * (n : ZMod 7) ^ 2 + (n : ZMod 7) ^ 4) *
        seven_zmod_eq_zero
  obtain ⟨μ, rfl⟩ := hm7
  have hc7 : (7 : ℤ) ∣ c := by
    apply seven_dvd_of_seven_dvd_sq
    refine ⟨-343 * μ ^ 4 - 42 * 7 * μ ^ 2 * n ^ 2 + n ^ 4, ?_⟩
    linear_combination hc
  obtain ⟨γ, rfl⟩ := hc7
  have hstep : 7 * γ ^ 2 = -343 * μ ^ 4 - 294 * μ ^ 2 * n ^ 2 + n ^ 4 := by
    have h7 : (7 : ℤ) *
        (7 * γ ^ 2 - (-343 * μ ^ 4 - 294 * μ ^ 2 * n ^ 2 + n ^ 4)) = 0 := by
      linear_combination hc
    rcases mul_eq_zero.mp h7 with h | h
    · norm_num at h
    · linarith
  have hn7 : (7 : ℤ) ∣ n := by
    have h4 : (7 : ℤ) ∣ n ^ 4 := by
      refine ⟨γ ^ 2 + 49 * μ ^ 4 + 42 * μ ^ 2 * n ^ 2, ?_⟩
      linear_combination -hstep
    exact seven_dvd_of_seven_dvd_sq
      (seven_dvd_of_seven_dvd_sq (by simpa [pow_succ, pow_two] using
        (by rwa [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul] at h4 :
          (7 : ℤ) ∣ (n ^ 2) ^ 2)))
  have : IsUnit (7 : ℤ) := hmn.isUnit_of_dvd' ⟨μ, rfl⟩ hn7
  norm_num [Int.isUnit_iff] at this

/-- The primitive integral quartic for the dual squareclass `7` has no
solution: `c² = 7m⁴ - 42m²n² - n⁴` is impossible for coprime `m, n`. -/
private lemma no_dual_seven_class_int
    {m n c : ℤ} (hmn : IsCoprime m n) :
    c ^ 2 ≠ 7 * m ^ 4 - 42 * m ^ 2 * n ^ 2 - n ^ 4 := by
  intro hc
  have hn7 : (7 : ℤ) ∣ n := by
    by_contra hn
    apply neg_one_leaf_mod_seven (n : ZMod 7) (c : ZMod 7)
      (fun hz ↦ hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n 7).mp hz))
    have := congrArg (fun z : ℤ ↦ (z : ZMod 7)) hc
    push_cast at this
    linear_combination this +
      ((m : ZMod 7) ^ 4 - 6 * (m : ZMod 7) ^ 2 * (n : ZMod 7) ^ 2) *
        seven_zmod_eq_zero
  obtain ⟨ν, rfl⟩ := hn7
  have hc7 : (7 : ℤ) ∣ c := by
    apply seven_dvd_of_seven_dvd_sq
    refine ⟨m ^ 4 - 42 * 7 * m ^ 2 * ν ^ 2 - 343 * ν ^ 4, ?_⟩
    linear_combination hc
  obtain ⟨γ, rfl⟩ := hc7
  have hstep : 7 * γ ^ 2 = m ^ 4 - 294 * m ^ 2 * ν ^ 2 - 343 * ν ^ 4 := by
    have h7 : (7 : ℤ) *
        (7 * γ ^ 2 - (m ^ 4 - 294 * m ^ 2 * ν ^ 2 - 343 * ν ^ 4)) = 0 := by
      linear_combination hc
    rcases mul_eq_zero.mp h7 with h | h
    · norm_num at h
    · linarith
  have hm7 : (7 : ℤ) ∣ m := by
    have h4 : (7 : ℤ) ∣ m ^ 4 := by
      refine ⟨γ ^ 2 + 42 * m ^ 2 * ν ^ 2 + 49 * ν ^ 4, ?_⟩
      linear_combination -hstep
    exact seven_dvd_of_seven_dvd_sq
      (seven_dvd_of_seven_dvd_sq (by simpa [pow_succ, pow_two] using
        (by rwa [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul] at h4 :
          (7 : ℤ) ∣ (m ^ 2) ^ 2)))
  have : IsUnit (7 : ℤ) := hmn.isUnit_of_dvd' hm7 ⟨ν, rfl⟩
  norm_num [Int.isUnit_iff] at this

/-- Rational form of the dual `-1` obstruction. -/
private lemma no_dual_neg_one_class_rat (z q : ℚ) :
    q ^ 2 ≠ -z ^ 4 - 42 * z ^ 2 + 7 := by
  intro hq
  let m : ℤ := z.num
  let n : ℤ := z.den
  have hn0 : (n : ℚ) ≠ 0 := by
    dsimp [n]
    exact_mod_cast z.den_ne_zero
  have hz : z = (m : ℚ) / (n : ℚ) := z.num_div_den.symm
  have hmn : IsCoprime m n := by
    simpa [m, n] using Rat.isCoprime_num_den z
  have hscaled :
      (q * (n : ℚ) ^ 2) ^ 2 =
        ((-m ^ 4 - 42 * m ^ 2 * n ^ 2 + 7 * n ^ 4 : ℤ) : ℚ) := by
    rw [hz] at hq
    push_cast
    field_simp at hq
    linear_combination hq
  have hsq :
      IsSquare ((-m ^ 4 - 42 * m ^ 2 * n ^ 2 + 7 * n ^ 4 : ℤ) : ℚ) :=
    ⟨q * (n : ℚ) ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨c, hcint⟩ := Rat.isSquare_intCast_iff.mp hsq
  exact no_dual_neg_one_class_int hmn
    (by simpa [pow_two] using hcint.symm)

/-- Rational form of the dual `7` obstruction. -/
private lemma no_dual_seven_class_rat (z q : ℚ) :
    q ^ 2 ≠ 7 * z ^ 4 - 42 * z ^ 2 - 1 := by
  intro hq
  let m : ℤ := z.num
  let n : ℤ := z.den
  have hn0 : (n : ℚ) ≠ 0 := by
    dsimp [n]
    exact_mod_cast z.den_ne_zero
  have hz : z = (m : ℚ) / (n : ℚ) := z.num_div_den.symm
  have hmn : IsCoprime m n := by
    simpa [m, n] using Rat.isCoprime_num_den z
  have hscaled :
      (q * (n : ℚ) ^ 2) ^ 2 =
        ((7 * m ^ 4 - 42 * m ^ 2 * n ^ 2 - n ^ 4 : ℤ) : ℚ) := by
    rw [hz] at hq
    push_cast
    field_simp at hq
    linear_combination hq
  have hsq :
      IsSquare ((7 * m ^ 4 - 42 * m ^ 2 * n ^ 2 - n ^ 4 : ℤ) : ℚ) :=
    ⟨q * (n : ℚ) ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨c, hcint⟩ := Rat.isSquare_intCast_iff.mp hsq
  exact no_dual_seven_class_int hmn
    (by simpa [pow_two] using hcint.symm)

/-! ## Dual abscissas have squareclass `1` or `-7` -/

private lemma common_divisor_dual_dvd_seven
    {m n d : ℤ} (hmn : IsCoprime m n)
    (hA : d ∣ m * n)
    (hB : d ∣ m ^ 2 - 42 * m * n - 7 * n ^ 2) :
    d ∣ 7 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hm3 : d ∣ m ^ 3 := by
    refine ⟨m * b + (42 * m + 7 * n) * a, ?_⟩
    linear_combination m * hb + (42 * m + 7 * n) * ha
  have h7n3 : d ∣ 7 * n ^ 3 := by
    refine ⟨-(n * b) + (m - 42 * n) * a, ?_⟩
    linear_combination -(n * hb) + (m - 42 * n) * ha
  have hd_coprime_n3 : IsCoprime d (n ^ 3) :=
    hmn.pow.of_isCoprime_of_dvd_left hm3
  exact hd_coprime_n3.dvd_of_dvd_mul_right
    (by simpa [mul_comm] using h7n3)

private lemma squareclass_of_gcd_dvd_seven
    {A B C : ℤ} (hA : A ≠ 0) (hAB : A * B = C ^ 2)
    (hgcd : GCDMonoid.gcd A B ∣ (7 : ℤ)) :
    ∃ z : ℤ,
      A = z ^ 2 ∨ A = -z ^ 2 ∨ A = 7 * z ^ 2 ∨ A = -(7 * z ^ 2) := by
  let g : ℤ := GCDMonoid.gcd A B
  have hgA : g ∣ A := GCDMonoid.gcd_dvd_left A B
  have hgB : g ∣ B := GCDMonoid.gcd_dvd_right A B
  have hg0 : g ≠ 0 := by
    intro hz
    rw [hz] at hgA
    exact hA (zero_dvd_iff.mp hgA)
  have hgpos : 0 < g :=
    lt_of_le_of_ne (Int.gcd_nonneg A B) (Ne.symm hg0)
  have hgC : g ∣ C := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (R := ℤ) (n := 2) (by norm_num)).mp
    simpa [pow_two, hAB] using mul_dvd_mul hgA hgB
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
      _ = C ^ 2 := hAB
      _ = g ^ 2 * c ^ 2 := by rw [← hgc]; ring
  have habcop : IsCoprime a b :=
    isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg0
  have hdivNat : g.natAbs ∣ 7 := by
    simpa using Int.natAbs_dvd_natAbs.mpr hgcd
  have hgleNat : g.natAbs ≤ 7 := Nat.le_of_dvd (by norm_num) hdivNat
  have hgle : g ≤ 7 := by
    have : (g.natAbs : ℤ) ≤ 7 := by exact_mod_cast hgleNat
    simpa [Int.natCast_natAbs, abs_of_pos hgpos] using this
  have hgval : g = 1 ∨ g = 7 := by
    interval_cases g <;> norm_num at hdivNat
    all_goals simp
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime habcop hab
  · have hAz : A = g * z ^ 2 := by rw [← hga, hz]
    rcases hgval with hg | hg
    · exact ⟨z, Or.inl (by rw [hAz, hg]; ring)⟩
    · exact ⟨z, Or.inr (Or.inr (Or.inl (by rw [hAz, hg])))⟩
  · have hAz : A = -(g * z ^ 2) := by rw [← hga, hz]; ring
    rcases hgval with hg | hg
    · exact ⟨z, Or.inr (Or.inl (by rw [hAz, hg]; ring))⟩
    · exact ⟨z, Or.inr (Or.inr (Or.inr (by rw [hAz, hg])))⟩

/-- On the dual curve `Y² = X(X² - 42X - 7)`, every nonzero rational
abscissa is a square or `-7` times a square. -/
theorem dual_abscissa_isSquare_or_negSeven
    {X Y : ℚ} (hX0 : X ≠ 0)
    (hdual : Y ^ 2 = X * (X ^ 2 - 42 * X - 7)) :
    IsSquare X ∨ ∃ z : ℚ, X = -(7 * z ^ 2) := by
  let m : ℤ := X.num
  let n : ℤ := X.den
  have hn0 : (n : ℚ) ≠ 0 := by
    dsimp [n]
    exact_mod_cast X.den_ne_zero
  have hX : X = (m : ℚ) / (n : ℚ) := X.num_div_den.symm
  have hmn : IsCoprime m n := by
    simpa [m, n] using Rat.isCoprime_num_den X
  have hm0 : m ≠ 0 := by
    dsimp [m]
    exact Rat.num_ne_zero.mpr hX0
  have hscaled :
      (Y * (n : ℚ) ^ 2) ^ 2 =
        (((m * n) * (m ^ 2 - 42 * m * n - 7 * n ^ 2) : ℤ) : ℚ) := by
    rw [hX] at hdual
    push_cast
    field_simp at hdual
    linear_combination (n : ℚ) * hdual
  have hsq :
      IsSquare
        (((m * n) * (m ^ 2 - 42 * m * n - 7 * n ^ 2) : ℤ) : ℚ) :=
    ⟨Y * (n : ℚ) ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨C, hC⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hAB : (m * n) * (m ^ 2 - 42 * m * n - 7 * n ^ 2) = C ^ 2 := by
    simpa [pow_two] using hC
  have hA0 : m * n ≠ 0 := by
    apply mul_ne_zero hm0
    dsimp [n]
    exact_mod_cast X.den_ne_zero
  have hgcd :
      GCDMonoid.gcd (m * n) (m ^ 2 - 42 * m * n - 7 * n ^ 2) ∣
        (7 : ℤ) :=
    common_divisor_dual_dvd_seven hmn
      (GCDMonoid.gcd_dvd_left _ _)
      (GCDMonoid.gcd_dvd_right _ _)
  have lift :
      ∀ {dd z : ℤ}, m * n = dd * z ^ 2 →
        X = (dd : ℚ) * ((z : ℚ) / n) ^ 2 := by
    intro dd z hd
    rw [hX]
    field_simp
    exact_mod_cast hd
  obtain ⟨z, hz | hz | hz | hz⟩ :=
    squareclass_of_gcd_dvd_seven hA0 hAB hgcd
  · -- squareclass 1
    left
    refine ⟨(z : ℚ) / n, ?_⟩
    have := lift (dd := 1) (by simpa using hz)
    rw [this]
    ring
  · -- squareclass -1 dies by the seven-adic quartic
    exfalso
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      norm_num at hz
      exact hA0 (mul_eq_zero.mpr hz)
    have hXval : X = -((z : ℚ) / n) ^ 2 :=
      by simpa using lift (dd := -1) (by linarith [hz])
    have hr0 : ((z : ℚ) / n) ≠ 0 :=
      div_ne_zero (by exact_mod_cast hz0) hn0
    set r : ℚ := (z : ℚ) / n with hrdef
    have hq : (Y / r) ^ 2 = -r ^ 4 - 42 * r ^ 2 + 7 := by
      rw [div_pow]
      rw [hXval] at hdual
      field_simp [hr0]
      linear_combination hdual
    exact no_dual_neg_one_class_rat r (Y / r) hq
  · -- squareclass 7 dies by the seven-adic quartic
    exfalso
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      norm_num at hz
      exact hA0 (mul_eq_zero.mpr hz)
    have hXval : X = 7 * ((z : ℚ) / n) ^ 2 := lift hz
    have hr0 : ((z : ℚ) / n) ≠ 0 :=
      div_ne_zero (by exact_mod_cast hz0) hn0
    set r : ℚ := (z : ℚ) / n with hrdef
    have hq : (Y / (7 * r)) ^ 2 = 7 * r ^ 4 - 42 * r ^ 2 - 1 := by
      rw [div_pow]
      rw [hXval] at hdual
      field_simp [hr0]
      linear_combination hdual
    exact no_dual_seven_class_rat r (Y / (7 * r)) hq
  · -- squareclass -7
    right
    refine ⟨(z : ℚ) / n, ?_⟩
    have := lift (dd := -7) (by linarith [hz])
    rw [this]
    ring

/-! ## Curve abscissas have squareclass `1`, `2`, `7`, or `14` -/

private abbrev reduceTwoOfEight : ZMod 8 →+* ZMod 2 :=
  ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2)

private lemma intCast_reduceTwoOfEight_ne_zero
    {m : ℤ} (hm : ¬ (2 : ℤ) ∣ m) :
    reduceTwoOfEight (m : ZMod 8) ≠ 0 := by
  intro h
  apply hm
  have : ((m : ZMod 2) : ZMod 2) = 0 := by
    simpa [reduceTwoOfEight] using h
  rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at this

private lemma two_dvd_of_two_dvd_sq {c : ℤ} (h : (2 : ℤ) ∣ c ^ 2) :
    (2 : ℤ) ∣ c :=
  Int.Prime.dvd_pow' (by decide) h

private lemma two_class_leaf_one :
    ∀ m n c : ZMod 8, reduceTwoOfEight m ≠ 0 →
      c ^ 2 ≠ 2 * m ^ 4 + 21 * m ^ 2 * n ^ 2 + 56 * n ^ 4 := by
  decide

private lemma two_class_leaf_two :
    ∀ μ n c : ZMod 8, reduceTwoOfEight n ≠ 0 →
      c ^ 2 ≠ 8 * μ ^ 4 + 21 * μ ^ 2 * n ^ 2 + 14 * n ^ 4 := by
  decide

/-- The primitive integral quartic for the curve squareclass `2` has no
solution. -/
private lemma no_curve_two_class_int
    {m n c : ℤ} (hmn : IsCoprime m n) :
    c ^ 2 ≠ 2 * m ^ 4 + 21 * m ^ 2 * n ^ 2 + 56 * n ^ 4 := by
  intro hc
  have hm2 : (2 : ℤ) ∣ m := by
    by_contra hm
    apply two_class_leaf_one (m : ZMod 8) (n : ZMod 8) (c : ZMod 8)
      (intCast_reduceTwoOfEight_ne_zero hm)
    have := congrArg (fun z : ℤ ↦ (z : ZMod 8)) hc
    push_cast at this
    linear_combination this
  obtain ⟨μ, rfl⟩ := hm2
  have hn2 : ¬ (2 : ℤ) ∣ n := by
    intro hn
    have : IsUnit (2 : ℤ) := hmn.isUnit_of_dvd' ⟨μ, rfl⟩ hn
    norm_num [Int.isUnit_iff] at this
  have hc2 : (2 : ℤ) ∣ c := by
    apply two_dvd_of_two_dvd_sq
    refine ⟨16 * μ ^ 4 + 42 * μ ^ 2 * n ^ 2 + 28 * n ^ 4, ?_⟩
    linear_combination hc
  obtain ⟨γ, rfl⟩ := hc2
  have hstep : γ ^ 2 = 8 * μ ^ 4 + 21 * μ ^ 2 * n ^ 2 + 14 * n ^ 4 := by
    have h4 : (4 : ℤ) *
        (γ ^ 2 - (8 * μ ^ 4 + 21 * μ ^ 2 * n ^ 2 + 14 * n ^ 4)) = 0 := by
      linear_combination hc
    rcases mul_eq_zero.mp h4 with h | h
    · norm_num at h
    · linarith
  apply two_class_leaf_two (μ : ZMod 8) (n : ZMod 8) (γ : ZMod 8)
    (intCast_reduceTwoOfEight_ne_zero hn2)
  have := congrArg (fun z : ℤ ↦ (z : ZMod 8)) hstep
  push_cast at this
  linear_combination this

private lemma fourteen_class_leaf_one :
    ∀ m n c : ZMod 8, reduceTwoOfEight m ≠ 0 →
      c ^ 2 ≠ 14 * m ^ 4 + 21 * m ^ 2 * n ^ 2 + 8 * n ^ 4 := by
  decide

private lemma fourteen_class_leaf_two :
    ∀ μ n c : ZMod 8, reduceTwoOfEight n ≠ 0 →
      c ^ 2 ≠ 56 * μ ^ 4 + 21 * μ ^ 2 * n ^ 2 + 2 * n ^ 4 := by
  decide

/-- The primitive integral quartic for the curve squareclass `14` has no
solution. -/
private lemma no_curve_fourteen_class_int
    {m n c : ℤ} (hmn : IsCoprime m n) :
    c ^ 2 ≠ 14 * m ^ 4 + 21 * m ^ 2 * n ^ 2 + 8 * n ^ 4 := by
  intro hc
  have hm2 : (2 : ℤ) ∣ m := by
    by_contra hm
    apply fourteen_class_leaf_one (m : ZMod 8) (n : ZMod 8) (c : ZMod 8)
      (intCast_reduceTwoOfEight_ne_zero hm)
    have := congrArg (fun z : ℤ ↦ (z : ZMod 8)) hc
    push_cast at this
    linear_combination this
  obtain ⟨μ, rfl⟩ := hm2
  have hn2 : ¬ (2 : ℤ) ∣ n := by
    intro hn
    have : IsUnit (2 : ℤ) := hmn.isUnit_of_dvd' ⟨μ, rfl⟩ hn
    norm_num [Int.isUnit_iff] at this
  have hc2 : (2 : ℤ) ∣ c := by
    apply two_dvd_of_two_dvd_sq
    refine ⟨112 * μ ^ 4 + 42 * μ ^ 2 * n ^ 2 + 4 * n ^ 4, ?_⟩
    linear_combination hc
  obtain ⟨γ, rfl⟩ := hc2
  have hstep : γ ^ 2 = 56 * μ ^ 4 + 21 * μ ^ 2 * n ^ 2 + 2 * n ^ 4 := by
    have h4 : (4 : ℤ) *
        (γ ^ 2 - (56 * μ ^ 4 + 21 * μ ^ 2 * n ^ 2 + 2 * n ^ 4)) = 0 := by
      linear_combination hc
    rcases mul_eq_zero.mp h4 with h | h
    · norm_num at h
    · linarith
  apply fourteen_class_leaf_two (μ : ZMod 8) (n : ZMod 8) (γ : ZMod 8)
    (intCast_reduceTwoOfEight_ne_zero hn2)
  have := congrArg (fun z : ℤ ↦ (z : ZMod 8)) hstep
  push_cast at this
  linear_combination this

/-- Rational form of the curve `2` obstruction. -/
private lemma no_curve_two_class_rat (z q : ℚ) :
    q ^ 2 ≠ 2 * z ^ 4 + 21 * z ^ 2 + 56 := by
  intro hq
  let m : ℤ := z.num
  let n : ℤ := z.den
  have hn0 : (n : ℚ) ≠ 0 := by
    dsimp [n]
    exact_mod_cast z.den_ne_zero
  have hz : z = (m : ℚ) / (n : ℚ) := z.num_div_den.symm
  have hmn : IsCoprime m n := by
    simpa [m, n] using Rat.isCoprime_num_den z
  have hscaled :
      (q * (n : ℚ) ^ 2) ^ 2 =
        ((2 * m ^ 4 + 21 * m ^ 2 * n ^ 2 + 56 * n ^ 4 : ℤ) : ℚ) := by
    rw [hz] at hq
    push_cast
    field_simp at hq
    linear_combination hq
  have hsq :
      IsSquare ((2 * m ^ 4 + 21 * m ^ 2 * n ^ 2 + 56 * n ^ 4 : ℤ) : ℚ) :=
    ⟨q * (n : ℚ) ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨c, hcint⟩ := Rat.isSquare_intCast_iff.mp hsq
  exact no_curve_two_class_int hmn
    (by simpa [pow_two] using hcint.symm)

/-- Rational form of the curve `14` obstruction. -/
private lemma no_curve_fourteen_class_rat (z q : ℚ) :
    q ^ 2 ≠ 14 * z ^ 4 + 21 * z ^ 2 + 8 := by
  intro hq
  let m : ℤ := z.num
  let n : ℤ := z.den
  have hn0 : (n : ℚ) ≠ 0 := by
    dsimp [n]
    exact_mod_cast z.den_ne_zero
  have hz : z = (m : ℚ) / (n : ℚ) := z.num_div_den.symm
  have hmn : IsCoprime m n := by
    simpa [m, n] using Rat.isCoprime_num_den z
  have hscaled :
      (q * (n : ℚ) ^ 2) ^ 2 =
        ((14 * m ^ 4 + 21 * m ^ 2 * n ^ 2 + 8 * n ^ 4 : ℤ) : ℚ) := by
    rw [hz] at hq
    push_cast
    field_simp at hq
    linear_combination hq
  have hsq :
      IsSquare ((14 * m ^ 4 + 21 * m ^ 2 * n ^ 2 + 8 * n ^ 4 : ℤ) : ℚ) :=
    ⟨q * (n : ℚ) ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨c, hcint⟩ := Rat.isSquare_intCast_iff.mp hsq
  exact no_curve_fourteen_class_int hmn
    (by simpa [pow_two] using hcint.symm)

private lemma common_divisor_curve_dvd_112
    {m n d : ℤ} (hmn : IsCoprime m n)
    (hA : d ∣ m * n)
    (hB : d ∣ m ^ 2 + 21 * m * n + 112 * n ^ 2) :
    d ∣ 112 := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hm3 : d ∣ m ^ 3 := by
    refine ⟨m * b - (21 * m + 112 * n) * a, ?_⟩
    linear_combination m * hb - (21 * m + 112 * n) * ha
  have h112n3 : d ∣ 112 * n ^ 3 := by
    refine ⟨n * b - (m + 21 * n) * a, ?_⟩
    linear_combination n * hb - (m + 21 * n) * ha
  have hd_coprime_n3 : IsCoprime d (n ^ 3) :=
    hmn.pow.of_isCoprime_of_dvd_left hm3
  exact hd_coprime_n3.dvd_of_dvd_mul_right
    (by simpa [mul_comm] using h112n3)

private lemma positive_squareclass_of_gcd_dvd_112
    {A B C : ℤ} (hApos : 0 < A) (hprod : A * B = C ^ 2)
    (hgcd : GCDMonoid.gcd A B ∣ (112 : ℤ)) :
    ∃ z : ℤ,
      A = z ^ 2 ∨ A = 2 * z ^ 2 ∨ A = 7 * z ^ 2 ∨ A = 14 * z ^ 2 := by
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
  have habcop : IsCoprime a b :=
    isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg0
  have hgabs : g.natAbs ∣ 112 := by
    simpa using Int.natAbs_dvd_natAbs.mpr hgcd
  have hgleNat : g.natAbs ≤ 112 := Nat.le_of_dvd (by norm_num) hgabs
  have hgle : g ≤ 112 := by
    have : (g.natAbs : ℤ) ≤ 112 := by exact_mod_cast hgleNat
    simpa [Int.natCast_natAbs, abs_of_pos hgpos] using this
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime habcop hab
  · have hAz : A = g * z ^ 2 := by rw [← hga, hz]
    have hgvals :
        g = 1 ∨ g = 2 ∨ g = 4 ∨ g = 7 ∨ g = 8 ∨ g = 14 ∨
          g = 16 ∨ g = 28 ∨ g = 56 ∨ g = 112 := by
      interval_cases g <;> norm_num at hgabs
      all_goals simp
    rcases hgvals with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg
    · exact ⟨z, Or.inl (by rw [hAz, hg]; ring)⟩
    · exact ⟨z, Or.inr (Or.inl (by rw [hAz, hg]))⟩
    · exact ⟨2 * z, Or.inl (by rw [hAz, hg]; ring)⟩
    · exact ⟨z, Or.inr (Or.inr (Or.inl (by rw [hAz, hg])))⟩
    · exact ⟨2 * z, Or.inr (Or.inl (by rw [hAz, hg]; ring))⟩
    · exact ⟨z, Or.inr (Or.inr (Or.inr (by rw [hAz, hg])))⟩
    · exact ⟨4 * z, Or.inl (by rw [hAz, hg]; ring)⟩
    · exact ⟨2 * z, Or.inr (Or.inr (Or.inl (by rw [hAz, hg]; ring)))⟩
    · exact ⟨2 * z, Or.inr (Or.inr (Or.inr (by rw [hAz, hg]; ring)))⟩
    · exact ⟨4 * z, Or.inr (Or.inr (Or.inl (by rw [hAz, hg]; ring)))⟩
  · exfalso
    have haNonpos : a ≤ 0 := by nlinarith [sq_nonneg z]
    have hAnonpos : A ≤ 0 := by
      rw [← hga]
      exact mul_nonpos_of_nonneg_of_nonpos hgpos.le haNonpos
    exact absurd hApos (not_lt_of_ge hAnonpos)

/-- Every nonzero abscissa on the `X₀(49)` model is a square or seven
times a square. -/
theorem curve_abscissa_isSquare_or_seven
    {U V : ℚ} (hU0 : U ≠ 0)
    (hcurve : V ^ 2 = U * (U ^ 2 + 21 * U + 112)) :
    IsSquare U ∨ ∃ z : ℚ, U = 7 * z ^ 2 := by
  have hquadratic : 0 < U ^ 2 + 21 * U + 112 := by
    nlinarith [sq_nonneg (2 * U + 21)]
  have hUpos : 0 < U := by
    rcases lt_or_gt_of_ne hU0 with hneg | hpos
    · exfalso
      nlinarith [sq_nonneg V]
    · exact hpos
  let m : ℤ := U.num
  let n : ℤ := U.den
  let A : ℤ := m * n
  let B : ℤ := m ^ 2 + 21 * m * n + 112 * n ^ 2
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
          ((m : ℚ) ^ 2 + 21 * m * n + 112 * n ^ 2) := by
        linear_combination n * hcurve
      _ = (((A * B : ℤ) : ℚ)) := by
        dsimp [A, B]
        push_cast
        ring
  have hsqAB : IsSquare (((A * B : ℤ) : ℚ)) :=
    ⟨V * n ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨C, hC⟩ := Rat.isSquare_intCast_iff.mp hsqAB
  have hprod : A * B = C ^ 2 := by
    simpa [pow_two] using hC
  have hApos : 0 < A := by
    have hmpos : 0 < m := by
      dsimp [m]
      exact Rat.num_pos.mpr hUpos
    exact mul_pos hmpos hnpos
  have hmnCoprime : IsCoprime m n := by
    simpa [m, n] using Rat.isCoprime_num_den U
  have hgcd : GCDMonoid.gcd A B ∣ (112 : ℤ) :=
    common_divisor_curve_dvd_112 hmnCoprime
      (GCDMonoid.gcd_dvd_left A B) (GCDMonoid.gcd_dvd_right A B)
  obtain ⟨z, hA | hA | hA | hA⟩ :=
    positive_squareclass_of_gcd_dvd_112 hApos hprod hgcd
  · left
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hU]
    simp only [A] at hA
    field_simp [hn0]
    exact_mod_cast hA
  · -- squareclass 2 dies
    exfalso
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hA
      norm_num at hA
      exact absurd hA (by
        simp only [A]
        exact mul_ne_zero (by dsimp [m]; exact Rat.num_ne_zero.mpr hU0)
          (by omega))
    have hUval : U = 2 * ((z : ℚ) / n) ^ 2 := by
      rw [hU]
      simp only [A] at hA
      field_simp [hn0]
      exact_mod_cast hA
    have hr0 : ((z : ℚ) / n) ≠ 0 :=
      div_ne_zero (by exact_mod_cast hz0) hn0
    set r : ℚ := (z : ℚ) / n with hrdef
    have hq : (V / (2 * r)) ^ 2 = 2 * r ^ 4 + 21 * r ^ 2 + 56 := by
      rw [div_pow]
      rw [hUval] at hcurve
      field_simp [hr0]
      linear_combination hcurve
    exact no_curve_two_class_rat r (V / (2 * r)) hq
  · right
    refine ⟨(z : ℚ) / n, ?_⟩
    rw [hU]
    simp only [A] at hA
    field_simp [hn0]
    exact_mod_cast hA
  · -- squareclass 14 dies
    exfalso
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hA
      norm_num at hA
      exact absurd hA (by
        simp only [A]
        exact mul_ne_zero (by dsimp [m]; exact Rat.num_ne_zero.mpr hU0)
          (by omega))
    have hUval : U = 14 * ((z : ℚ) / n) ^ 2 := by
      rw [hU]
      simp only [A] at hA
      field_simp [hn0]
      exact_mod_cast hA
    have hr0 : ((z : ℚ) / n) ≠ 0 :=
      div_ne_zero (by exact_mod_cast hz0) hn0
    set r : ℚ := (z : ℚ) / n with hrdef
    have hq : (V / (14 * r)) ^ 2 = 14 * r ^ 4 + 21 * r ^ 2 + 8 := by
      rw [div_pow]
      rw [hUval] at hcurve
      field_simp [hr0]
      linear_combination hcurve
    exact no_curve_fourteen_class_rat r (V / (14 * r)) hq

/-! ## Reverse doubling from a square abscissa -/

private lemma y_linear_of_reverse_definition
    {X Y q v : ℚ} (hq0 : q ≠ 0)
    (hv : v = -21 / 2 + X / 2 - Y / (2 * q)) :
    Y = q * (X - 21 - 2 * v) := by
  field_simp [hq0] at hv
  linear_combination hv

private lemma y_formula_of_reverse_linear
    {X Y q v : ℚ} (hv0 : v ≠ 0)
    (hlinear : Y = q * (X - 21 - 2 * v))
    (hXv : X * v = v ^ 2 + 21 * v + 112) :
    Y = -q * (v ^ 2 - 112) / v := by
  rw [hlinear]
  field_simp [hv0]
  linear_combination q * hXv

private lemma y_formula_squared
    {Y q v : ℚ} (hv0 : v ≠ 0)
    (hY : Y = -q * (v ^ 2 - 112) / v) :
    Y ^ 2 * v ^ 2 = q ^ 2 * (v ^ 2 - 112) ^ 2 := by
  rw [hY]
  field_simp [hv0]

/-- A nonzero rational point whose abscissa is a square is divisible by
two.  If the first auxiliary dual abscissa has squareclass `-7`, its
conjugate (their product is `-7`) is a square and gives the same doubling
abscissa. -/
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
    intro hz
    rw [hz] at hU
    norm_num at hU
    exact hU0 hU
  have hcurve : V ^ 2 = U * (U ^ 2 + 21 * U + 112) :=
    curve_equation_of_nonsingular hP
  let t : ℚ := V / s
  have ht : t ^ 2 = U ^ 2 + 21 * U + 112 := by
    dsimp [t]
    rw [div_pow]
    field_simp [hs0]
    nlinarith [hcurve, hU]
  let X₀ : ℚ := 2 * U + 21 - 2 * t
  let X₁ : ℚ := 2 * U + 21 + 2 * t
  have hXprod : X₀ * X₁ = -7 := by
    dsimp [X₀, X₁]
    nlinarith [ht]
  have hX₀0 : X₀ ≠ 0 := by
    intro h
    rw [h] at hXprod
    norm_num at hXprod
  let Y₀ : ℚ := 2 * s * X₀
  have hdualFactor :
      X₀ ^ 2 - 42 * X₀ - 7 = 4 * U * X₀ := by
    dsimp [X₀]
    nlinarith [ht]
  have hdual :
      Y₀ ^ 2 = X₀ * (X₀ ^ 2 - 42 * X₀ - 7) := by
    rw [hdualFactor]
    dsimp [Y₀]
    rw [hU]
    ring
  obtain ⟨τ, X, q, hτ, hXdef, hX0, hXq⟩ :
      ∃ τ X q : ℚ,
        τ ^ 2 = U ^ 2 + 21 * U + 112 ∧
        X = 2 * U + 21 - 2 * τ ∧
        X ≠ 0 ∧ X = q ^ 2 := by
    rcases dual_abscissa_isSquare_or_negSeven hX₀0 hdual with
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
      X ^ 2 - 42 * X - 7 = 4 * U * X := by
    rw [hXdef]
    nlinarith [hτ]
  have hdualChosen :
      Y ^ 2 = X * (X ^ 2 - 42 * X - 7) := by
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
      (Y / q) ^ 2 = X ^ 2 - 42 * X - 7 := by
    rw [div_pow]
    field_simp [hq0]
    nlinarith [hdualChosen, hXq]
  let v : ℚ := -21 / 2 + X / 2 - Y / (2 * q)
  let w : ℚ := q * v
  have hvdef : v = -21 / 2 + X / 2 - Y / (2 * q) := rfl
  have hwdef : w = q * v := rfl
  have hXv : X * v = v ^ 2 + 21 * v + 112 := by
    dsimp [v]
    field_simp [hq0] at hYq ⊢
    nlinarith [hYq, hXq]
  have hv0 : v ≠ 0 := by
    intro hv
    rw [hv] at hXv
    norm_num at hXv
  have hw0 : w ≠ 0 :=
    mul_ne_zero hq0 hv0
  have hcurveQ : w ^ 2 = v * (v ^ 2 + 21 * v + 112) := by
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
        (3 * v ^ 2 + 42 * v + 112) / (2 * w) := by
    simp [WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY, curve, hwneneg]
    ring
  have haddX :
      curve.toAffine.addX v v
          (curve.toAffine.slope v v w w) =
        (v ^ 2 - 112) ^ 2 / (4 * w ^ 2) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX]
    norm_num [curve]
    field_simp [hw0]
    rw [hcurveQ]
    ring
  have hYformula :
      Y = -q * (v ^ 2 - 112) / v :=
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
          q ^ 2 * (v ^ 2 - 112) ^ 2 :=
      y_formula_squared hv0 hYformula
    have hcancel :
        q ^ 2 * (v ^ 2 - 112) ^ 2 =
          q ^ 2 * (4 * U * q ^ 2 * v ^ 2) := by
      calc
        q ^ 2 * (v ^ 2 - 112) ^ 2 =
            Y ^ 2 * v ^ 2 := hYformulaCleared.symm
        _ = q ^ 2 * (4 * U * q ^ 2 * v ^ 2) := by
          rw [hYsq, hXq]
          ring
    have htarget :
        (v ^ 2 - 112) ^ 2 = 4 * w ^ 2 * U := by
      have hcancelled :=
        mul_left_cancel₀ (pow_ne_zero 2 hq0) hcancel
      calc
        (v ^ 2 - 112) ^ 2 =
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

/-! ## The two doubling cosets and rank zero -/

lemma nonsingular_zero_zero :
    curve.toAffine.Nonsingular 0 0 := by
  apply curve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff, curve]

/-- The unique nonzero rational point killed by two. -/
def T : curve.toAffine.Point :=
  .some 0 0 nonsingular_zero_zero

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

private lemma decompose_seven_class
    {U V z : ℚ} (hU0 : U ≠ 0)
    (hP : curve.toAffine.Nonsingular U V)
    (hU : U = 7 * z ^ 2) :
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
          (curve.toAffine.slope U 0 V 0) = 112 / U := by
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
    apply div_ne_zero (by norm_num)
    intro h
    rw [h] at hU
    exact hU0 hU
  · refine ⟨4 / z, ?_⟩
    rw [haddX, hU]
    field_simp [hz0]
    ring

/-- Every rational point lies in one of two explicit cosets of twice the
rational point group. -/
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
      · rcases curve_abscissa_isSquare_or_seven hU0 hcurve with
          hUsquare | ⟨z, hU⟩
        · left
          obtain ⟨Q, hQ⟩ :=
            double_of_square_abscissa hU0 hP hUsquare
          exact ⟨Q, hQ.symm⟩
        · right
          exact decompose_seven_class hU0 hP hU

/-- The image of multiplication by two on the rational point group. -/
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

/-- The image of multiplication by two has finite index. -/
theorem doubling_finiteIndex : doublingRange.FiniteIndex := by
  letI : Finite (curve.toAffine.Point ⧸ doublingRange) :=
    Finite.of_surjective _ doubling_quotient_surjective
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- The rational point group is finitely generated. -/
theorem point_fg : AddGroup.FG curve.toAffine.Point :=
  WeierstrassCurve.Affine.fg_point_of_finiteIndex_two curve
    doubling_finiteIndex

/-- The multiplication-by-two index is at most two. -/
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
      have hquadratic : 0 < U ^ 2 + 21 * U + 112 := by
        nlinarith [sq_nonneg (2 * U + 21)]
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

/-- A rational point killed by two is `0` or `(0,0)`. -/
theorem eq_zero_or_T_of_two_nsmul_eq_zero
    (P : curve.toAffine.Point) (h2 : (2 : ℕ) • P = 0) :
    P = 0 ∨ P = T := by
  obtain ⟨i, hi⟩ := twoToTwoTorsion_surjective ⟨P, h2⟩
  fin_cases i
  · left
    have := congrArg Subtype.val hi
    simpa [twoToTwoTorsion] using this.symm
  · right
    have := congrArg Subtype.val hi
    simpa [twoToTwoTorsion] using this.symm

/-- The `X₀(49)` model has exactly two rational points killed by two. -/
theorem two_torsion_card_eq_two :
    Nat.card
      {P : curve.toAffine.Point // (2 : ℕ) • P = 0} = 2 := by
  simpa using
    (Nat.card_congr
      (Equiv.ofBijective twoToTwoTorsion
        ⟨twoToTwoTorsion_injective,
          twoToTwoTorsion_surjective⟩)).symm

/-- The rational point group has Mordell--Weil rank zero. -/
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

/-- All rational points are torsion; the rational point group is
finite. -/
theorem point_finite : Finite curve.toAffine.Point := by
  letI : AddGroup.FG curve.toAffine.Point := point_fg
  letI : Module.Finite ℤ curve.toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr point_fg
  have hmoduleTorsion :
      Module.IsTorsion ℤ curve.toAffine.Point :=
    (Module.finrank_eq_zero_iff_isTorsion (R := ℤ)).mp
      point_rank_zero
  exact AddCommGroup.finite_of_fg_isAddTorsion curve.toAffine.Point
    (isAddTorsion_iff_isTorsion_int.mpr hmoduleTorsion)

private lemma sq_ne_oneHundredTwelve (x : ℚ) : x ^ 2 ≠ 112 := by
  intro hx
  have h7int : IsSquare (7 : ℤ) := by
    apply (Rat.isSquare_intCast_iff (z := 7)).mp
    refine ⟨x / 4, ?_⟩
    push_cast
    field_simp
    linear_combination -hx
  obtain ⟨k, hk⟩ := h7int
  have hk2 : k ^ 2 = 7 := by rw [hk]; ring
  have hub : k ≤ 3 := by nlinarith
  have hlb : -3 ≤ k := by nlinarith
  interval_cases k <;> omega

/- For a nonzero abscissa the valuation decreases under duplication
   unless it starts at two. In that case it first rises to at least four
   and then drops to at most zero. This contradicts minimality in the
   finite set of nonzero abscissas. -/
private lemma unit_sub_one {r : ℚ} (hr : r ≠ 0) (hu : padicValRat 2 r = 0)
    (he : r ≠ 1) : 0 < padicValRat 2 (r - 1) := by
  have h := Rat.num_or_den_zero_padicVal r Nat.prime_two
  rw [padicValRat_def] at hu
  have hm : padicValInt 2 r.num = 0 := by omega
  have hd : padicValInt 2 (r.den : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    omega
  have hn : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  have hk : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hne : r.num - (r.den : ℤ) ≠ 0 := by
    intro h0
    apply he
    rw [← r.num_div_den]
    apply (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)).mpr
    rw [one_mul]
    exact_mod_cast sub_eq_zero.mp h0
  have hpos : padicValInt 2 (r.num - (r.den : ℤ)) ≠ 0 := by
    unfold Ne
    rw [padicValInt.eq_zero_iff] at hm hd ⊢
    have hm2 : ¬ (2 : ℤ) ∣ r.num := (hm.resolve_left (by decide)).resolve_left hn
    have hd2 : ¬ (2 : ℤ) ∣ (r.den : ℤ) := (hd.resolve_left (by decide)).resolve_left hk
    have hboth : (2 : ℤ) ∣ (r.num - (r.den : ℤ)) := by
      rw [Int.dvd_iff_emod_eq_zero] at hm2 hd2 ⊢
      rw [Int.sub_emod]
      omega
    exact fun hzero => ((hzero.resolve_left (by decide)).resolve_left hne) hboth
  have hrepr : r - 1 = ((r.num - (r.den : ℤ) : ℤ) : ℚ) / ((r.den : ℤ) : ℚ) := by
    push_cast
    rw [sub_div, r.num_div_den, div_self (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)]
  rw [hrepr, padicValRat.div (by exact_mod_cast hne) (by exact_mod_cast hk),
    padicValRat.of_int, padicValRat.of_int, hd]
  omega

private lemma val21 : padicValRat 2 21 = 0 := by
  change padicValRat 2 ((21 : ℤ) : ℚ) = 0
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by norm_num)]
  rfl

private lemma val4 : padicValRat 2 4 = 2 := by
  rw [show (4 : ℚ) = ((2 : ℕ) : ℚ)^2 by norm_num, padicValRat.pow,
     padicValRat.self (by decide)]
  norm_num

private lemma val112 : padicValRat 2 112 = 4 := by
  have hv : padicValRat 2 ((7 : ℤ) : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by norm_num)]
    rfl
  rw [show (112 : ℚ) = 4^2 * ((7 : ℤ) : ℚ) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), hv,
    padicValRat.pow, val4]
  norm_num

private def xs : Set ℚ := {x | x ≠ 0 ∧ ∃ y, curve.toAffine.Nonsingular x y}
private def dup (x : ℚ) : ℚ :=
  (x^2 - 112)^2 / (4 * x * (x^2 + 21*x + 112))

private lemma dup_mem {x : ℚ} (hx : x ∈ xs) : dup x ∈ xs := by
  obtain ⟨hx, y, hp⟩ := hx
  have ht : 0 < x^2 + 21*x + 112 := by nlinarith [sq_nonneg (2*x + 21)]
  have hny : y ≠ curve.toAffine.negY x y := by
    norm_num [WeierstrassCurve.Affine.negY, curve]
    intro hy
    have hz : y = 0 := by linarith
    have heq := hp.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    norm_num [curve, hz] at heq
    exact (mul_ne_zero hx ht.ne') (by nlinarith)
  have he : curve.toAffine.addX x x (curve.toAffine.slope x x y y) = dup x := by
    rw [WeierstrassCurve.Affine.addX_self_of_Y_ne hp.1 hny]
    unfold dup
    norm_num [curve, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    congr 1 <;> ring
  refine ⟨div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (sq_ne_oneHundredTwelve x)))
    (mul_ne_zero (mul_ne_zero (by norm_num) hx) ht.ne'), ?_⟩
  rw [← he]
  exact ⟨_, WeierstrassCurve.Affine.nonsingular_add hp hp (fun hh => hny hh.2)⟩

private lemma dup_val {x : ℚ} (hx : x ∈ xs) :
    (padicValRat 2 x ≠ 2 ∧ padicValRat 2 (dup x) < padicValRat 2 x ∧
      padicValRat 2 (dup x) ≤ 0) ∨ (padicValRat 2 x = 2 ∧ 4 ≤ padicValRat 2 (dup x)) := by
  have hnx := hx.1
  have hx2 : x^2 ≠ 0 := pow_ne_zero 2 hnx
  have hd : x^2 - 112 ≠ 0 := sub_ne_zero.mpr (sq_ne_oneHundredTwelve x)
  have ht : 0 < x^2 + 21*x + 112 := by nlinarith [sq_nonneg (2*x + 21)]
  have h21 : 21*x ≠ 0 := mul_ne_zero (by norm_num) hnx
  have hu : 0 < x^2 + 112 := by positivity
  have hmin := padicValRat.min_le_padicValRat_add (p := 2) hu.ne'
  rw [padicValRat.pow, val112] at hmin
  have hs : 21*x + (x^2 + 112) ≠ 0 := by linarith
  have hsum := padicValRat.min_le_padicValRat_add (p := 2) hs
  rw [padicValRat.mul (by norm_num) hnx, val21] at hsum
  have hdup : padicValRat 2 (dup x) =
      2 * padicValRat 2 (x^2 - 112) -
      (2 + padicValRat 2 x + padicValRat 2 (21*x + (x^2 + 112))) := by
    unfold dup
    rw [padicValRat.div (pow_ne_zero 2 hd)
        (mul_ne_zero (mul_ne_zero (by norm_num) hnx) ht.ne'),
      padicValRat.pow, padicValRat.mul (mul_ne_zero (by norm_num) hnx) ht.ne',
      padicValRat.mul (by norm_num) hnx, val4,
      show x^2 + 21*x + 112 = 21*x + (x^2 + 112) by ring]
    norm_num
  by_cases hv : padicValRat 2 x = 2
  · have hvu : padicValRat 2 (21*x + (x^2 + 112)) = 2 := by
      rw [padicValRat.add_eq_of_lt hs h21 hu.ne', padicValRat.mul (by norm_num) hnx, val21]
      · omega
      · rw [padicValRat.mul (by norm_num) hnx, val21]
        norm_num at hmin
        omega
    have h0 : x^2 / 112 ≠ 0 := div_ne_zero hx2 (by norm_num)
    have hunit : padicValRat 2 (x^2 / 112) = 0 := by
      rw [padicValRat.div hx2 (by norm_num), padicValRat.pow, hv, val112]
      norm_num
    have hneq : x^2 / 112 ≠ 1 := by
      exact mt (div_eq_one_iff_eq (by norm_num : (112 : ℚ) ≠ 0)).mp (sq_ne_oneHundredTwelve x)
    have hval := unit_sub_one h0 hunit hneq
    rw [show x^2 / 112 - 1 = (x^2 - 112) / 112 by ring,
      padicValRat.div hd (by norm_num), val112] at hval
    right
    omega
  · have hvd : padicValRat 2 (x^2 - 112) = min (2 * padicValRat 2 x) 4 := by
      rw [sub_eq_add_neg] at hd ⊢
      rw [padicValRat.add_eq_min hd hx2 (by norm_num)] <;>
        rw [padicValRat.pow, padicValRat.neg, val112] <;> norm_num
      omega
    left
    norm_num at hmin
    omega


private lemma xs_empty (x : ℚ) (h : x ∈ xs) : False := by
  classical
  have : Finite curve.toAffine.Point := point_finite
  have hfinite : xs.Finite := by
    refine (Set.finite_range (fun P : curve.toAffine.Point ↦ P.xRep 0)).subset ?_
    rintro z ⟨_, w, hp⟩
    exact ⟨.some z w hp, rfl⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image hfinite.toFinset (padicValRat 2)
    ⟨x, hfinite.mem_toFinset.mpr h⟩
  have ha' := hfinite.mem_toFinset.mp ha
  have hb := dup_mem ha'
  have hbmin := hmin _ (hfinite.mem_toFinset.mpr hb)
  rcases dup_val ha' with ⟨_, hlt, _⟩ | ⟨hva, hvb⟩
  · exact hbmin.not_gt hlt
  have hcmin := hmin _ (hfinite.mem_toFinset.mpr (dup_mem hb))
  rcases dup_val hb with ⟨_, _, hle⟩ | ⟨heq, _⟩ <;> omega

end MazurTorsion.XZeroFortyNine

open MazurTorsion.XZeroFortyNine

theorem Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzRO_Locus49 : (by
  classical
  exact ∀ x y : ℚ, y^2 = x*(x^2+21*x+112) → x = 0) := by
  intro x y hxy
  by_contra hx
  apply xs_empty x
  refine ⟨hx, y, curve.toAffine.equation_iff_nonsingular.mp ?_⟩
  rw [WeierstrassCurve.Affine.equation_iff]
  norm_num [curve]
  nlinarith [hxy]
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.Locus49 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D28 === -/
section
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
/- Adapted from Vilin97/MazurTheorem 9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source EllipticCurves/WeierstrassFormalGroup/Filtration.lean
   Original EllipticCurves sources by Michael Stoll at
   3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f.
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port revises the dependencies, visibility, names and proofs for 4.36. -/

section

open ChabautyColeman IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

namespace WeierstrassCurve.Affine

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R} {W : Affine (v.adicCompletion K)}
  {W₀ : WeierstrassCurve (v.adicCompletionIntegers K)}
  (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)
  {t : v.adicCompletionIntegers K}

variable [W.IsElliptic]

include hW in

theorem formalPoint_nonsingular
    (ht : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (ht0 : t ≠ 0) :
    W.Nonsingular ((t : v.adicCompletion K) / (W₀.wEval t : v.adicCompletion K))
      (-1 / (W₀.wEval t : v.adicCompletion K)) := by
  exact W.chord_point_nonsingular (coe_wEval_eq hW ht) (coe_wEval_ne_zero ht ht0)
    W.isUnit_Δ.ne_zero

variable [DecidableEq (v.adicCompletion K)]

noncomputable def formalPoint (z : W₀.formalGroupLaw.Points) : W.Point :=
  if h0 : (z () : v.adicCompletionIntegers K) = 0 then 0
  else .some _ _ (formalPoint_nonsingular hW (z ()).2 h0)

@[simp]
lemma formalPoint_of_param_eq_zero {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) = 0) : formalPoint hW z = 0 :=
  dif_pos h0

lemma formalPoint_of_param_ne_zero {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0) :
    formalPoint hW z = .some _ _ (formalPoint_nonsingular hW (z ()).2 h0) :=
  dif_neg h0

theorem formalPoint_injective : Function.Injective (formalPoint hW) := by
  intro z z' h
  have key : (z () : v.adicCompletionIntegers K) = z' () := by
    rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0 <;>
      rcases eq_or_ne (z' () : v.adicCompletionIntegers K) 0 with h0' | h0'
    · rw [h0, h0']
    · rw [formalPoint_of_param_eq_zero hW h0, formalPoint_of_param_ne_zero hW h0'] at h
      exact absurd h.symm (by simp)
    · rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_eq_zero hW h0'] at h
      exact absurd h (by simp)
    · rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_ne_zero hW h0'] at h
      simp only [Point.some.injEq] at h
      obtain ⟨hX, hY⟩ := h
      have hw0 := coe_wEval_ne_zero (W₀ := W₀) (z ()).2 h0
      have hw0' := coe_wEval_ne_zero (W₀ := W₀) (z' ()).2 h0'
      have hw : ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
          ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) := by
        field_simp at hY
        exact (neg_injective hY).symm
      rw [hw, div_eq_div_iff hw0' hw0'] at hX
      exact_mod_cast mul_right_cancel₀ hw0' hX
  funext i
  exact Subtype.ext key

theorem exists_formalPoint_eq_some {x y : v.adicCompletion K} (h : W.Nonsingular x y)
    (hx : exp (2 : ℤ) ≤ Valued.v x) :
    ∃ z : W₀.formalGroupLaw.Points, formalPoint hW z = .some x y h := by
  obtain ⟨hy0, hs, hr⟩ := valued_of_mem hW h.left hx
  have hexp1 : (exp (-1 : ℤ) : ℤᵐ⁰) ≤ 1 := by
    rw [← exp_zero, exp_le_exp]
    lia
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    simp at hx
  set t : v.adicCompletionIntegers K :=
    ⟨-x / y, by rw [mem_adicCompletionIntegers]; exact hs.trans hexp1⟩ with htdef
  set r : v.adicCompletionIntegers K :=
    ⟨-1 / y, by rw [mem_adicCompletionIntegers]; exact hr.trans hexp1⟩ with hrdef
  have htm : t ∈ maximalIdeal (v.adicCompletionIntegers K) := mem_maximalIdeal_iff.mpr hs
  have hrm : r ∈ maximalIdeal (v.adicCompletionIntegers K) := mem_maximalIdeal_iff.mpr hr
  have ht0 : t ≠ 0 := by
    intro hteq
    have h0 : (-x / y : v.adicCompletion K) = 0 := congrArg Subtype.val hteq
    rw [div_eq_zero_iff, neg_eq_zero] at h0
    exact h0.elim hx0 hy0

  have hfixK : (-1 / y : v.adicCompletion K) =
      (-x / y) ^ 3 + W.a₁ * (-x / y) * (-1 / y) + W.a₂ * (-x / y) ^ 2 * (-1 / y) +
        W.a₃ * (-1 / y) ^ 2 + W.a₄ * (-x / y) * (-1 / y) ^ 2 + W.a₆ * (-1 / y) ^ 3 := by
    have heq := (W.equation_iff x y).mp h.left
    field_simp
    linear_combination -heq
  have hfixO : r = W₀.wPoly t r := by
    refine Subtype.coe_injective ?_
    rw [wPoly]
    push_cast
    rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW]
    exact hfixK
  have huniq : W₀.wEval t = r :=
    W₀.eq_of_wPoly_fixed htm (W₀.wEval_mem htm) hrm (W₀.wEval_eq htm) hfixO
  let z : W₀.formalGroupLaw.Points := fun _ ↦ ⟨t, htm⟩
  have hz : (z () : v.adicCompletionIntegers K) = t := rfl
  refine ⟨z, ?_⟩
  rw [formalPoint_of_param_ne_zero hW (hz.symm ▸ ht0)]
  simp only [Point.some.injEq]
  rw [hz]
  have hrcoe : ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) = -1 / y := by
    rw [huniq]
  constructor
  · rw [hrcoe]
    change (-x / y) / (-1 / y) = x
    field_simp
  · rw [hrcoe]
    show -1 / (-1 / y) = y
    field_simp

theorem formalPoint_eq_zero_iff {z : W₀.formalGroupLaw.Points} :
    formalPoint hW z = 0 ↔ (z () : v.adicCompletionIntegers K) = 0 := by
  refine ⟨fun h ↦ ?_, formalPoint_of_param_eq_zero hW⟩
  by_contra h0
  rw [formalPoint_of_param_ne_zero hW h0] at h
  exact absurd h (by simp)

include hW in

theorem formalPoint_negPoint (z : W₀.formalGroupLaw.Points) :
    formalPoint hW (W₀.negPoint z) = -formalPoint hW z := by
  rcases eq_or_ne ((z ()) : v.adicCompletionIntegers K) 0 with h0 | h0
  · rw [formalPoint_of_param_eq_zero hW h0, formalPoint_of_param_eq_zero hW
      (by rw [W₀.negPoint_apply_coe, h0, W₀.iotaEval_zero]), neg_zero]
  · have hm := (z ()).2
    have hι0 : W₀.iotaEval (z () : v.adicCompletionIntegers K) ≠ 0 :=
      W₀.iotaEval_ne_zero hm h0
    rw [formalPoint_of_param_ne_zero hW h0,
      formalPoint_of_param_ne_zero hW (by rw [W₀.negPoint_apply_coe]; exact hι0),
      Point.neg_some]
    simp only [Point.some.injEq, W₀.negPoint_apply_coe]
    have hWT0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
    have hDU0 := coe_duEval_ne_zero (W₀ := W₀) hm
    constructor
    · rw [coe_iotaEval_eq hm, coe_wEval_iotaEval hm]
      field_simp
    · rw [coe_wEval_iotaEval hm, Affine.negY]
      field_simp
      linear_combination -coe_uEval_mul_duEval hm +
        ((W₀.duEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) *
          coe_uEval_eq hW hm

include hW in

lemma paramPoint_add {t₁ t₂ : v.adicCompletionIntegers K}
    (hm : t₁ ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hm' : t₂ ∈ maximalIdeal (v.adicCompletionIntegers K))
    (h0 : t₁ ≠ 0) (h0' : t₂ ≠ 0)
    (hx : ((t₁ : v.adicCompletion K)) *
        ((W₀.wEval t₂ : v.adicCompletionIntegers K) : v.adicCompletion K) ≠
      ((t₂ : v.adicCompletion K)) *
        ((W₀.wEval t₁ : v.adicCompletionIntegers K) : v.adicCompletion K))
    (hT0 : W₀.thirdRootEval t₁ t₂ ≠ 0)
    (hιm : W₀.iotaEval (W₀.thirdRootEval t₁ t₂) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hι0 : W₀.iotaEval (W₀.thirdRootEval t₁ t₂) ≠ 0) :
    (.some _ _ (formalPoint_nonsingular hW hm h0) : W.Point) +
        .some _ _ (formalPoint_nonsingular hW hm' h0') =
      .some _ _ (formalPoint_nonsingular hW hιm hι0) := by
  have hTm : W₀.thirdRootEval t₁ t₂ ∈ maximalIdeal (v.adicCompletionIntegers K) :=
    W₀.thirdRootEval_mem hm hm'

  have hslope := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.slopeEval_mul_sub hm hm')
  have hNc := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.interceptEval_eq hm hm')
  have hT₃c := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.thirdRootEval_relation hm hm')
  have hwTc := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_thirdRootEval hm hm')
  push_cast at hslope hNc hT₃c hwTc
  rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW] at hT₃c
  have hAc := coe_chordCoeff_ne_zero hW (W₀.slopeEval_mem hm hm')
  have hw₁0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
  have hw₂0 := coe_wEval_ne_zero (W₀ := W₀) hm' h0'
  have hwT0 := coe_wEval_ne_zero (W₀ := W₀) hTm hT0
  obtain ⟨h₃, hsum⟩ := W.chord_point_add (coe_wEval_eq hW hm) (coe_wEval_eq hW hm')
    hslope hNc hT₃c hwTc hAc hw₁0 hw₂0 hwT0 (sub_ne_zero.mpr hx)
    (formalPoint_nonsingular hW hm h0) (formalPoint_nonsingular hW hm' h0')
  rw [hsum]
  simp only [Point.some.injEq]

  have hDU0 := coe_duEval_ne_zero (W₀ := W₀) hTm
  constructor
  · rw [coe_iotaEval_eq hTm, coe_wEval_iotaEval hTm]
    field_simp
  · rw [coe_wEval_iotaEval hTm]
    field_simp
    linear_combination coe_uEval_mul_duEval hTm -
      ((W₀.duEval (W₀.thirdRootEval t₁ t₂) : v.adicCompletionIntegers K) :
        v.adicCompletion K) * coe_uEval_eq hW hTm

include hW in

lemma formalPoint_add_of_x_ne {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hx : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) ≠
      ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  have hm := (z ()).2
  have hm' := (z' ()).2

  have hT0 : W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K) ≠ 0 :=
    W₀.thirdRootEval_ne_zero hm hm' fun hc ↦ hx (by
      have := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K)) hc
      push_cast at this
      exact this)
  have hTm := W₀.thirdRootEval_mem hm hm'
  have hιm : W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K)) ∈ maximalIdeal (v.adicCompletionIntegers K) :=
    W₀.iotaEval_mem hTm
  have hι0 : W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K)) ≠ 0 := W₀.iotaEval_ne_zero hTm hT0
  have hpcoe : ((z + z') () : v.adicCompletionIntegers K) =
      W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
        (z' () : v.adicCompletionIntegers K)) := by
    rw [W₀.add_apply_coe_eq_addEval, W₀.addEval_eq hm hm']
  have hp0 : ((z + z') () : v.adicCompletionIntegers K) ≠ 0 := by
    rw [hpcoe]
    exact hι0
  rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_ne_zero hW h0',
    formalPoint_of_param_ne_zero hW hp0,
    paramPoint_add hW hm hm' h0 h0' hx hT0 hιm hι0]
  simp only [hpcoe]

omit [DecidableEq (v.adicCompletion K)] in
include hW in

lemma eq_or_eq_negPoint_of_x_cond {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hx : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    z' = z ∨ z' = W₀.negPoint z := by
  classical
  have hm := (z ()).2
  have hm' := (z' ()).2
  have hWT0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
  have hWT0' := coe_wEval_ne_zero (W₀ := W₀) hm' h0'
  have hns := formalPoint_nonsingular hW hm h0
  have hns' := formalPoint_nonsingular hW hm' h0'
  have hxeq : ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) /
      ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) /
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) := by
    rw [div_eq_div_iff hWT0' hWT0]
    linear_combination -hx
  rcases W.Y_eq_of_X_eq hns'.left hns.left hxeq with hy | hy
  · left
    refine formalPoint_injective hW ?_
    rw [formalPoint_of_param_ne_zero hW h0', formalPoint_of_param_ne_zero hW h0]
    simp only [Point.some.injEq]
    exact ⟨hxeq, hy⟩
  · right
    refine formalPoint_injective hW ?_
    rw [formalPoint_negPoint hW, formalPoint_of_param_ne_zero hW h0',
      formalPoint_of_param_ne_zero hW h0, Point.neg_some]
    simp only [Point.some.injEq]
    exact ⟨hxeq, hy⟩

include hW in

lemma formalPoint_add_of_ne {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hne : z' ≠ z) (hnneg : z' ≠ W₀.negPoint z) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  refine formalPoint_add_of_x_ne hW h0 h0' fun hx ↦ ?_
  rcases eq_or_eq_negPoint_of_x_cond hW h0 h0' hx with h | h
  · exact hne h
  · exact hnneg h

include hW in

lemma add_param_ne_zero {z w : W₀.formalGroupLaw.Points}
    (hc : formalPoint hW (z + w) = formalPoint hW z + formalPoint hW w)
    (hne : w ≠ W₀.negPoint z) :
    ((z + w) () : v.adicCompletionIntegers K) ≠ 0 := by
  intro h
  rw [formalPoint_of_param_eq_zero hW h] at hc
  refine hne (formalPoint_injective hW ?_)
  rw [formalPoint_negPoint hW]
  exact eq_neg_of_add_eq_zero_right hc.symm

variable [CharZero K]

include hW in

lemma formalPoint_add_self {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h2t : (z () : v.adicCompletionIntegers K) ≠ W₀.iotaEval (z ())) :
    formalPoint hW (z + z) = formalPoint hW z + formalPoint hW z := by
  obtain ⟨u, hu0, hune, hunneg, hnune, hnunneg, huιu⟩ := exists_aux_point h0
  have hnu0 : ((W₀.negPoint u) () : v.adicCompletionIntegers K) ≠ 0 := by
    rw [W₀.negPoint_apply_coe]
    exact W₀.iotaEval_ne_zero (u ()).2 hu0
  have c1 : formalPoint hW (z + u) = formalPoint hW z + formalPoint hW u :=
    formalPoint_add_of_ne hW h0 hu0 hune hunneg
  have c2 : formalPoint hW (z + W₀.negPoint u) =
      formalPoint hW z + formalPoint hW (W₀.negPoint u) :=
    formalPoint_add_of_ne hW h0 hnu0 hnune hnunneg
  have hcne : z + W₀.negPoint u ≠ z + u := by
    intro h
    have h' := congrArg (formalPoint hW) h
    rw [c1, c2] at h'
    have h3 := congrArg (fun w ↦ (w () : v.adicCompletionIntegers K))
      (formalPoint_injective hW (add_left_cancel h'))
    rw [W₀.negPoint_apply_coe] at h3
    exact huιu h3.symm
  have hcnneg : z + W₀.negPoint u ≠ W₀.negPoint (z + u) := by
    intro h
    have h' := congrArg (formalPoint hW) h
    simp only [c1, c2, formalPoint_negPoint hW, neg_add] at h'
    have h'' := add_right_cancel h'
    rw [← formalPoint_negPoint hW] at h''
    exact h2t (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K))
      (formalPoint_injective hW h''))
  have c3 : formalPoint hW ((z + u) + (z + W₀.negPoint u)) =
      formalPoint hW (z + u) + formalPoint hW (z + W₀.negPoint u) :=
    formalPoint_add_of_ne hW (add_param_ne_zero hW c1 hunneg)
      (add_param_ne_zero hW c2 hnunneg) hcne hcnneg
  have hkey : (z + u) + (z + W₀.negPoint u) = z + z := by
    rw [add_add_add_comm, W₀.add_negPoint, add_zero]
  rw [← hkey, c3, c1, c2, formalPoint_negPoint hW]
  abel

include hW in

theorem formalPoint_add (z z' : W₀.formalGroupLaw.Points) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0
  · have hz : z = 0 := funext fun _ ↦ Subtype.ext h0
    rw [hz, zero_add, formalPoint_of_param_eq_zero hW (z := 0) (by simp), zero_add]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) 0 with h0' | h0'
  · have hz' : z' = 0 := funext fun _ ↦ Subtype.ext h0'
    rw [hz', add_zero, formalPoint_of_param_eq_zero hW (z := 0) (by simp), add_zero]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) (W₀.iotaEval (z ())) with hinv | hinv
  · have hz' : z' = W₀.negPoint z := funext fun _ ↦ Subtype.ext hinv
    rw [hz', W₀.add_negPoint, formalPoint_of_param_eq_zero hW (z := 0) (by simp),
      formalPoint_negPoint hW, add_neg_cancel]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) (z () : v.adicCompletionIntegers K)
    with heqp | hnep
  · have hz' : z' = z := funext fun _ ↦ Subtype.ext heqp
    rw [hz']
    exact formalPoint_add_self hW h0 fun h ↦ hinv (heqp.trans h)
  · exact formalPoint_add_of_ne hW h0 h0'
      (fun h ↦ hnep (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h))
      (fun h ↦ hinv (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h))

def filtration (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) (n : ℕ) : AddSubgroup W.Point := {
  carrier := {P | match P with
    | .zero => True
    | .some x _ _ => exp (2 * (n + 1) : ℤ) ≤ Valued.v x}
  zero_mem' := trivial
  neg_mem' {P} hP := by
    match P with
    | .zero => exact hP
    | .some x y h => rw [Set.mem_ofPred_eq, Point.neg_some]; exact hP
  , add_mem' {P Q} hP hQ := by
    match P, Q with
    | .zero, Q =>
      rw [show (Point.zero : W.Point) = 0 from rfl, zero_add]
      exact hQ
    | .some x₁ y₁ h₁, .zero =>
      rw [show (Point.zero : W.Point) = 0 from rfl, add_zero]
      exact hP
    | .some x₁ y₁ h₁, .some x₂ y₂ h₂ =>
      rw [Set.mem_ofPred_eq] at hP hQ
      obtain ⟨z, hz⟩ := exists_formalPoint_eq_some hW h₁
        (le_trans (exp_le_exp.mpr (by lia)) hP)
      obtain ⟨z', hz'⟩ := exists_formalPoint_eq_some hW h₂
        (le_trans (exp_le_exp.mpr (by lia)) hQ)
      have h0 : (z () : v.adicCompletionIntegers K) ≠ 0 := by
        intro h
        rw [formalPoint_of_param_eq_zero hW h] at hz
        exact absurd hz (by simp)
      have h0' : (z' () : v.adicCompletionIntegers K) ≠ 0 := by
        intro h
        rw [formalPoint_of_param_eq_zero hW h] at hz'
        exact absurd hz' (by simp)
      have hx₁ : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) /
          ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) = x₁ := by
        have hz2 := hz
        rw [formalPoint_of_param_ne_zero hW h0] at hz2
        simp only [Point.some.injEq] at hz2
        exact hz2.1
      have hx₂ : ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) /
          ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) = x₂ := by
        have hz2 := hz'
        rw [formalPoint_of_param_ne_zero hW h0'] at hz2
        simp only [Point.some.injEq] at hz2
        exact hz2.1
      have hzm : (z () : v.adicCompletionIntegers K) ∈
          maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) :=
        (param_pow_iff (z ()).2 h0 n).mpr (by rw [hx₁]; exact hP)
      have hzm' : (z' () : v.adicCompletionIntegers K) ∈
          maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) :=
        (param_pow_iff (z' ()).2 h0' n).mpr (by rw [hx₂]; exact hQ)
      have hsum : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = formalPoint hW (z + z') := by
        rw [formalPoint_add hW, hz, hz']
      have hsm := add_param_mem_pow hzm hzm'
      rcases eq_or_ne (((z + z') ()) : v.adicCompletionIntegers K) 0 with hs0 | hs0
      · rw [Set.mem_ofPred_eq, hsum, formalPoint_of_param_eq_zero hW hs0]
        trivial
      · rw [Set.mem_ofPred_eq, hsum, formalPoint_of_param_ne_zero hW hs0]
        exact (param_pow_iff ((z + z') ()).2 hs0 n).mp hsm
}

variable {hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W}
  {n : ℕ}

lemma zero_mem_filtration : (0 : W.Point) ∈ filtration hW n := trivial

@[simp]
lemma some_mem_filtration {x y : v.adicCompletion K} {h : W.Nonsingular x y} :
    (.some x y h : W.Point) ∈ filtration hW n ↔ exp (2 * (n + 1) : ℤ) ≤ Valued.v x := Iff.rfl

theorem mem_pow_iff_formalPoint_mem_filtration (z : W₀.formalGroupLaw.Points) (n : ℕ) :
    (z () : v.adicCompletionIntegers K) ∈
        maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
      formalPoint hW z ∈ filtration hW n := by
  rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0
  · simp [h0]
  · rw [formalPoint_of_param_ne_zero hW h0, some_mem_filtration]
    exact param_pow_iff (z ()).2 h0 n

theorem formalPoint_surjective {P : W.Point} (hP : P ∈ filtration hW 0) :
    ∃ z : W₀.formalGroupLaw.Points, formalPoint hW z = P := by
  match P with
  | .zero => exact ⟨0, formalPoint_of_param_eq_zero hW (z := 0) (by simp)⟩
  | .some x y h =>
    rw [some_mem_filtration] at hP
    exact exists_formalPoint_eq_some hW h (le_trans (exp_le_exp.mpr (by lia)) hP)

theorem exists_points_equiv_filtration :
    ∃ θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0,
      ∀ (z : W₀.formalGroupLaw.Points) (n : ℕ),
        ((z () : v.adicCompletionIntegers K) ∈
            maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
          ((θ z : filtration hW 0) : W.Point) ∈ filtration hW n) := by
  have hmap : ∀ z : W₀.formalGroupLaw.Points, formalPoint hW z ∈ filtration hW 0 :=
    fun z ↦ (mem_pow_iff_formalPoint_mem_filtration z 0).mp (by
      rw [pow_one]
      exact (z ()).2)
  let f : W₀.formalGroupLaw.Points →+ filtration hW 0 :=
    { toFun := fun z ↦ ⟨formalPoint hW z, hmap z⟩
      map_zero' := Subtype.ext (formalPoint_of_param_eq_zero hW (z := 0) (by simp))
      map_add' := fun z z' ↦ Subtype.ext (formalPoint_add hW z z') }
  refine ⟨AddEquiv.ofBijective f
    ⟨fun z z' h ↦ formalPoint_injective hW (congrArg Subtype.val h), fun P ↦ ?_⟩,
    fun z n ↦ ?_⟩
  · obtain ⟨z, hz⟩ := formalPoint_surjective P.2
    exact ⟨z, Subtype.ext hz⟩
  · exact mem_pow_iff_formalPoint_mem_filtration z n

theorem filtration_anti {m n : ℕ} (hmn : m ≤ n) : filtration hW n ≤ filtration hW m := by
  intro P hP
  match P with
  | .zero => trivial
  | .some x y h =>
    rw [some_mem_filtration] at hP ⊢
    refine le_trans (exp_le_exp.mpr ?_) hP
    lia

lemma sub_mem_filtration_of_slope {x₀ y₀ x y : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (h : W.Nonsingular x y) (hxx : x ≠ x₀)
    (hx₀ : Valued.v x₀ ≤ 1) (hxI : Valued.v x ≤ 1)
    (hs : exp (1 : ℤ) ≤ Valued.v ((y - W.negY x₀ y₀) / (x - x₀))) :
    (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  have ha₁ : Valued.v W.a₁ ≤ 1 := valued_a₁ hW
  have ha₂ : Valued.v W.a₂ ≤ 1 := valued_a₂ hW
  rw [sub_eq_add_neg, Point.neg_some,
    Point.add_some (fun hc ↦ hxx hc.1), some_mem_filtration]
  rw [Affine.slope_of_X_ne hxx, Affine.addX]
  set L : v.adicCompletion K := (y - W.negY x₀ y₀) / (x - x₀) with hL
  have hL1 : (1 : ℤᵐ⁰) < Valued.v L :=
    lt_of_lt_of_le (by rw [← exp_zero, exp_lt_exp]; lia) hs
  have hbig : ∀ c : ℤᵐ⁰, c ≤ 1 → c < Valued.v L ^ 2 := fun c hc ↦
    lt_of_le_of_lt hc (by
      calc (1 : ℤᵐ⁰) < Valued.v L := hL1
        _ = Valued.v L ^ 1 := (pow_one _).symm
        _ < Valued.v L ^ 2 := pow_lt_pow_right₀ hL1 (by lia))
  have hrest : Valued.v (W.a₁ * L - W.a₂ - x - x₀) < Valued.v L ^ 2 := by
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt ?_ (hbig _ ha₂))) (hbig _ hxI))) (hbig _ hx₀))
    rw [map_mul]
    calc Valued.v W.a₁ * Valued.v L ≤ 1 * Valued.v L := mul_le_mul' ha₁ le_rfl
      _ = Valued.v L ^ 1 := by rw [one_mul, pow_one]
      _ < Valued.v L ^ 2 := pow_lt_pow_right₀ hL1 (by lia)
  rw [show L ^ 2 + W.a₁ * L - W.a₂ - x - x₀ = L ^ 2 + (W.a₁ * L - W.a₂ - x - x₀) by ring,
    Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact hrest), map_pow]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left' hs 2)
  rw [← exp_nsmul, nsmul_eq_mul]
  norm_num

lemma exists_level_sub_mem_of_two_torsion {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hψ0 : y₀ - W.negY x₀ y₀ = 0) :
    ∃ s : ℕ, ∀ {x y : v.adicCompletion K} (h : W.Nonsingular x y),
      Valued.v (x - x₀) ≤ exp (-(s : ℤ)) → Valued.v (y - y₀) ≤ exp (-(s : ℤ)) →
      (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  have hφ0 : W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄) ≠ 0 := by
    refine ((W.nonsingular_iff' x₀ y₀).mp h₀).2.resolve_right fun hc ↦ hc ?_
    rw [Affine.negY] at hψ0
    linear_combination hψ0
  obtain ⟨c, hc⟩ : ∃ c : ℤ,
      Valued.v (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) = exp c :=
    ⟨_, (exp_log (by simpa using hφ0)).symm⟩
  set s : ℕ := (1 - c).toNat
  refine ⟨s, fun {x y} h hx hy ↦ ?_⟩
  have hsc : 1 - c ≤ (s : ℤ) := Int.self_le_toNat _
  rcases eq_or_ne x x₀ with heq | hxx
  ·
    have hy0 : y = y₀ := by
      rcases W.Y_eq_of_X_eq h.left h₀.left heq with hy' | hy'
      · exact hy'
      · rw [hy', ← sub_eq_zero, show W.negY x₀ y₀ - y₀ = -(y₀ - W.negY x₀ y₀) by ring,
          hψ0, neg_zero]
    have hPQ : (.some x y h : W.Point) = .some x₀ y₀ h₀ := by subst heq hy0; rfl
    rw [hPQ, sub_self]
    exact zero_mem _
  ·
    have hid : (y - W.negY x₀ y₀) * (y - y₀) = (x - x₀) *
        (x ^ 2 + x * x₀ + x₀ ^ 2 + W.a₂ * (x + x₀) + W.a₄ - W.a₁ * y) := by
      rw [Affine.negY]
      linear_combination (W.equation_iff x y).mp h.left - (W.equation_iff x₀ y₀).mp h₀.left
    have hval := congrArg Valued.v hid
    rw [map_mul, map_mul, valued_num_of_two_torsion hW hx₀ hc hsc hx hy] at hval
    exact sub_mem_filtration_of_slope h₀ h hxx hx₀ (valued_le_one_of_sub hx hx₀)
      (exp_one_le_valued_slope hxx hsc hy hval)

lemma exists_level_sub_mem_of_ne_negY {x₀ y₀ : v.adicCompletion K}
    (h₀ : W.Nonsingular x₀ y₀) (hx₀ : Valued.v x₀ ≤ 1) (hψ0 : y₀ - W.negY x₀ y₀ ≠ 0) :
    ∃ s : ℕ, ∀ {x y : v.adicCompletion K} (h : W.Nonsingular x y),
      Valued.v (x - x₀) ≤ exp (-(s : ℤ)) → Valued.v (y - y₀) ≤ exp (-(s : ℤ)) →
      (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, Valued.v (y₀ - W.negY x₀ y₀) = exp c :=
    ⟨_, (exp_log (by simpa using hψ0)).symm⟩
  set s : ℕ := (1 - c).toNat
  refine ⟨s, fun {x y} h hx hy ↦ ?_⟩
  have hsc : 1 - c ≤ (s : ℤ) := Int.self_le_toNat _
  rcases eq_or_ne x x₀ with heq | hxx
  · rcases W.Y_eq_of_X_eq h.left h₀.left heq with hy' | hy'
    · have hPQ : (.some x y h : W.Point) = .some x₀ y₀ h₀ := by subst heq hy'; rfl
      rw [hPQ, sub_self]
      exact zero_mem _
    ·
      exfalso
      rw [hy', show W.negY x₀ y₀ - y₀ = -(y₀ - W.negY x₀ y₀) by ring, Valuation.map_neg,
        hc, exp_le_exp] at hy
      lia
  ·
    have hnum : Valued.v (y - W.negY x₀ y₀) = exp c := by
      rw [show y - W.negY x₀ y₀ = (y₀ - W.negY x₀ y₀) + (y - y₀) by ring,
        Valuation.map_add_eq_of_lt_left, hc]
      refine lt_of_le_of_lt hy ?_
      rw [hc, exp_lt_exp]
      lia
    refine sub_mem_filtration_of_slope h₀ h hxx hx₀ (valued_le_one_of_sub hx hx₀) ?_
    obtain ⟨dx, hdx⟩ : ∃ dx : ℤ, Valued.v (x - x₀) = exp dx :=
      ⟨_, (exp_log (by simpa using sub_ne_zero.mpr hxx)).symm⟩
    rw [map_div₀, hnum, hdx, ← exp_sub, exp_le_exp]
    have hdx' : dx ≤ -(s : ℤ) := by rwa [hdx, exp_le_exp] at hx
    lia

lemma exists_level_sub_mem {x₀ y₀ : v.adicCompletion K} (h₀ : W.Nonsingular x₀ y₀)
    (hx₀ : Valued.v x₀ ≤ 1) :
    ∃ s : ℕ, ∀ {x y : v.adicCompletion K} (h : W.Nonsingular x y),
      Valued.v (x - x₀) ≤ exp (-(s : ℤ)) → Valued.v (y - y₀) ≤ exp (-(s : ℤ)) →
      (.some x y h : W.Point) - .some x₀ y₀ h₀ ∈ filtration hW 0 := by
  rcases eq_or_ne (y₀ - W.negY x₀ y₀) 0 with hψ0 | hψ0
  · exact exists_level_sub_mem_of_two_torsion h₀ hx₀ hψ0
  · exact exists_level_sub_mem_of_ne_negY h₀ hx₀ hψ0

lemma sfun_add {n : ℕ} {π : v.adicCompletionIntegers K} (hπ0 : π ≠ 0)
    (θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0) {sfun : filtration hW n →
      v.adicCompletionIntegers K}
    (hsmem : ∀ P, sfun P ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hseq : ∀ P, (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P) () :
      v.adicCompletionIntegers K) = π ^ n * sfun P) (P Q : filtration hW n) :
    sfun (P + Q) = MvPSeries.eval (Sum.elim (fun _ : Unit ↦ sfun P) fun _ : Unit ↦ sfun Q)
      (W₀.formalGroupLaw.scaledFC (π ^ n) ()) := by
  refine mul_left_cancel₀ (pow_ne_zero n hπ0) ?_
  calc π ^ n * sfun (P + Q)
      = (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) (P + Q)) () :
          v.adicCompletionIntegers K) := (hseq _).symm
    _ = W₀.addEval (π ^ n * sfun P) (π ^ n * sfun Q) := by
        rw [map_add, map_add, W₀.add_apply_coe_eq_addEval, hseq, hseq]
    _ = π ^ n * MvPSeries.eval (Sum.elim (fun _ : Unit ↦ sfun P) fun _ : Unit ↦ sfun Q)
          (W₀.formalGroupLaw.scaledFC (π ^ n) ()) :=
        ChabautyColeman.eval_F_eq_mul_eval_scaledFC W₀.formalGroupLaw (π ^ n)
          (hsmem P) (hsmem Q)

lemma sfun_eval_injective {n : ℕ} {π : v.adicCompletionIntegers K}
    (θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0)
    {lhat ehat : MvPowerSeries Unit (v.adicCompletionIntegers K)}
    (hl0 : MvPowerSeries.constantCoeff lhat = 0)
    (hel : MvPowerSeries.subst (fun _ : Unit ↦ lhat) ehat = MvPowerSeries.X ())
    {sfun : filtration hW n → v.adicCompletionIntegers K}
    (hsmem : ∀ P, sfun P ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hseq : ∀ P, (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P) () :
      v.adicCompletionIntegers K) = π ^ n * sfun P) {P Q : filtration hW n}
    (h : MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat
      = MvPSeries.eval (fun _ : Unit ↦ sfun Q) lhat) : P = Q := by
  have h1 := congrArg (fun x ↦ MvPSeries.eval (fun _ : Unit ↦ x) ehat) h
  rw [ChabautyColeman.eval_eval_of_subst_eq_X (hsmem P) hl0 hel,
    ChabautyColeman.eval_eval_of_subst_eq_X (hsmem Q) hl0 hel] at h1
  have h2 : θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P)
      = θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) Q) := by
    funext i
    cases i
    exact Subtype.ext (by rw [hseq P, hseq Q, h1])
  exact AddSubgroup.inclusion_injective _ (θ.symm.injective h2)

lemma exists_sfun_eval_eq {n : ℕ} {π : v.adicCompletionIntegers K} (hπ0 : π ≠ 0)
    (hmax : maximalIdeal (v.adicCompletionIntegers K) = Ideal.span {π})
    (θ : W₀.formalGroupLaw.Points ≃+ filtration hW 0)
    (hθ : ∀ (z : W₀.formalGroupLaw.Points) (m : ℕ),
      ((z () : v.adicCompletionIntegers K) ∈
          maximalIdeal (v.adicCompletionIntegers K) ^ (m + 1) ↔
        ((θ z : filtration hW 0) : W.Point) ∈ filtration hW m))
    {lhat ehat : MvPowerSeries Unit (v.adicCompletionIntegers K)}
    (he0 : MvPowerSeries.constantCoeff ehat = 0)
    (hle : MvPowerSeries.subst (fun _ : Unit ↦ ehat) lhat = MvPowerSeries.X ())
    {sfun : filtration hW n → v.adicCompletionIntegers K}
    (hseq : ∀ P, (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P) () :
      v.adicCompletionIntegers K) = π ^ n * sfun P)
    {w : v.adicCompletionIntegers K} (hw : w ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ∃ P : filtration hW n, MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat = w := by
  have hsw : MvPSeries.eval (fun _ : Unit ↦ w) ehat ∈
      maximalIdeal (v.adicCompletionIntegers K) := ChabautyColeman.eval_unit_mem hw he0
  obtain ⟨z, hzdef⟩ : ∃ z : W₀.formalGroupLaw.Points, z = fun _ ↦
    ⟨π ^ n * MvPSeries.eval (fun _ : Unit ↦ w) ehat, Ideal.mul_mem_left _ _ hsw⟩ := ⟨_, rfl⟩
  have hzpow : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) := by
    have hz : (z () : v.adicCompletionIntegers K)
        = π ^ n * MvPSeries.eval (fun _ : Unit ↦ w) ehat := by rw [hzdef]
    rw [hz, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hmax ▸ hsw)
    exact ⟨u, by rw [hu, pow_succ]; ring⟩
  refine ⟨⟨((θ z : filtration hW 0) : W.Point), (hθ z n).mp hzpow⟩, ?_⟩
  have hP : θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le)
      ⟨((θ z : filtration hW 0) : W.Point), (hθ z n).mp hzpow⟩) = z := by
    rw [show AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le)
      ⟨((θ z : filtration hW 0) : W.Point), (hθ z n).mp hzpow⟩ = θ z from
        Subtype.ext rfl, θ.symm_apply_apply]
  have hsfun : sfun ⟨((θ z : filtration hW 0) : W.Point), (hθ z n).mp hzpow⟩
      = MvPSeries.eval (fun _ : Unit ↦ w) ehat := by
    refine mul_left_cancel₀ (pow_ne_zero n hπ0) ?_
    rw [← hseq, hP, hzdef]
  rw [hsfun]
  exact ChabautyColeman.eval_eval_of_subst_eq_X hw he0 hle

theorem eq_zero_of_isOfFinAddOrder_of_mem_filtration {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1))
    {P : W.Point} (hP : P ∈ filtration hW 0) (hord : IsOfFinAddOrder P) : P = 0 := by
  by_contra hP0
  obtain ⟨q, hq, hqdvd⟩ := (addOrderOf P).exists_prime_and_dvd
    fun h1 ↦ hP0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have hQmem : (addOrderOf P / q) • P ∈ filtration hW 0 :=
    AddSubgroup.nsmul_mem _ hP _
  have hQq : q • ((addOrderOf P / q) • P) = 0 := by
    rw [← mul_nsmul, Nat.div_mul_cancel hqdvd]
    exact addOrderOf_nsmul_eq_zero P
  have hQ0 : (addOrderOf P / q) • P ≠ 0 := by
    intro h
    have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    have hnpos : 0 < addOrderOf P := hord.addOrderOf_pos
    have hmul : addOrderOf P = q * (addOrderOf P / q) := (Nat.mul_div_cancel' hqdvd).symm
    have hm0 : addOrderOf P / q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
    have h2m := Nat.mul_le_mul_right (addOrderOf P / q) hq.two_le
    omega
  obtain ⟨θ, hθ⟩ := exists_points_equiv_filtration (hW := hW)
  have hz : q • θ.symm ⟨(addOrderOf P / q) • P, hQmem⟩ = 0 := by
    rw [← map_nsmul, show q • (⟨(addOrderOf P / q) • P, hQmem⟩ : filtration hW 0) = 0 from
      Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hQq), map_zero]
  have hzz : θ.symm ⟨(addOrderOf P / q) • P, hQmem⟩ = 0 := by
    rcases eq_or_ne q p with rfl | hqp
    · exact points_eq_zero_of_nsmul_residueChar hp hpmem hpram hz
    · exact points_eq_zero_of_nsmul_prime_ne hp hq hpmem hqp hz
  refine hQ0 ?_
  have h1 := congrArg θ hzz
  rw [θ.apply_symm_apply, map_zero] at h1
  simpa using congrArg Subtype.val h1

theorem isOfFinAddOrder.eq_of_sub_mem_filtration {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hpram : (p : v.adicCompletionIntegers K) ∉
      maximalIdeal (v.adicCompletionIntegers K) ^ (p - 1))
    {P Q : W.Point} (hP : IsOfFinAddOrder P) (hQ : IsOfFinAddOrder Q)
    (h : P - Q ∈ filtration hW 0) : P = Q :=
  sub_eq_zero.mp (eq_zero_of_isOfFinAddOrder_of_mem_filtration hp hpmem hpram h
    (sub_eq_add_neg P Q ▸ hP.add hQ.neg))

variable [Finite (R ⧸ v.asIdeal)]

lemma relIndex_filtration_succ_ne_zero (k : ℕ) :
    (filtration hW (k + 1)).relIndex (filtration hW k) ≠ 0 := by
  obtain ⟨θ, hθ⟩ := exists_points_equiv_filtration (hW := hW)

  obtain ⟨par, hpar⟩ : ∃ par : filtration hW k → W₀.formalGroupLaw.Points,
      par = fun P ↦ θ.symm ⟨P.1, filtration_anti (Nat.zero_le k) P.2⟩ := ⟨_, rfl⟩
  have hθpar (P : filtration hW k) : ((θ (par P) : filtration hW 0) : W.Point) = P.1 := by
    rw [hpar, θ.apply_symm_apply]
  have hparam (P : filtration hW k) : ((par P) () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (k + 1) :=
    (hθ _ k).mpr (by rw [hθpar]; exact P.2)
  have hpar_add (P Q : filtration hW k) : par (P + Q) = par P + par Q := by
    simp only [hpar]
    rw [← map_add]
    exact congrArg θ.symm (Subtype.ext rfl)

  have hadd (P Q : filtration hW k) :
      Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2))
          ((par (P + Q)) ()) =
        Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2))
          ((par P) ()) +
        Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2))
          ((par Q) ()) := by
    rw [hpar_add]
    exact mk_add_param (hparam P) (hparam Q)
  obtain ⟨f, hf⟩ : ∃ f : filtration hW k →+ v.adicCompletionIntegers K ⧸
      (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2)),
      f = AddMonoidHom.mk'
        (fun P ↦ Ideal.Quotient.mk _ (((par P) ()) : v.adicCompletionIntegers K)) hadd :=
    ⟨_, rfl⟩
  have hker : f.ker = (filtration hW (k + 1)).addSubgroupOf (filtration hW k) := by
    ext P
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hf, AddMonoidHom.mk'_apply,
      Ideal.Quotient.eq_zero_iff_mem, hθ _ (k + 1), hθpar]
  have hfin : Finite (v.adicCompletionIntegers K ⧸
      (maximalIdeal (v.adicCompletionIntegers K) ^ (k + 2))) := finite_quotient_pow (k + 2)
  have hrel : (filtration hW (k + 1)).relIndex (filtration hW k) = f.ker.index :=
    congrArg AddSubgroup.index hker.symm
  rw [hrel, AddSubgroup.index_ker, Nat.card_ne_zero]
  exact ⟨⟨0, 0, map_zero f⟩, Set.Finite.to_subtype (Set.toFinite _)⟩

lemma exists_finite_integral_cover :
    ∃ P : Set W.Point, P.Finite ∧ ∀ {x y : v.adicCompletion K}
      (h : W.Nonsingular x y), Valued.v x ≤ 1 → Valued.v y ≤ 1 →
      ∃ p ∈ P, (.some x y h : W.Point) - p ∈ filtration hW 0 := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : Set ((v.adicCompletion K) × (v.adicCompletion K)),
      Z = {p | W.Equation p.1 p.2 ∧ Valued.v p.1 ≤ 1 ∧ Valued.v p.2 ≤ 1} := ⟨_, rfl⟩
  have hZcpt : IsCompact Z := by
    rw [hZdef]
    exact isCompact_integralPoints
  have hns : ∀ p : ↥Z, W.Nonsingular p.1.1 p.1.2 := fun ⟨q, hq⟩ ↦
    (W.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp (by
      rw [hZdef] at hq
      exact hq.1)
  have hint : ∀ p : ↥Z, Valued.v p.1.1 ≤ 1 := fun ⟨q, hq⟩ ↦ by
    rw [hZdef] at hq
    exact hq.2.1
  choose sfun hsfun using fun p : ↥Z ↦ exists_level_sub_mem (hns p) (hint p)
  obtain ⟨t, ht⟩ := hZcpt.elim_finite_subcover
    (fun p : ↥Z ↦ {b : v.adicCompletion K | Valued.v (b - p.1.1) ≤ exp (-(sfun p : ℤ))} ×ˢ
      {b : v.adicCompletion K | Valued.v (b - p.1.2) ≤ exp (-(sfun p : ℤ))})
    (fun p ↦ (isOpen_le_ball _ _).prod (isOpen_le_ball _ _))
    (fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, by
      refine Set.mem_prod.mpr ⟨?_, ?_⟩ <;>
        · rw [Set.mem_ofPred, sub_self, map_zero]
          exact zero_le⟩)
  refine ⟨(fun p : ↥Z ↦ (.some p.1.1 p.1.2 (hns p) : W.Point)) '' t,
    t.finite_toSet.image _, fun {x y} h hxI hyI ↦ ?_⟩
  have hqZ : (x, y) ∈ Z := by
    rw [hZdef]
    exact ⟨h.left, hxI, hyI⟩
  obtain ⟨p, hpt, hpU⟩ := Set.mem_iUnion₂.mp (ht hqZ)
  exact ⟨_, Set.mem_image_of_mem _ hpt,
    hsfun p h (Set.mem_prod.mp hpU).1 (Set.mem_prod.mp hpU).2⟩

theorem filtration_zero_finiteIndex (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) : (filtration hW 0).FiniteIndex := by
  rw [AddSubgroup.finiteIndex_iff_finite_quotient]
  obtain ⟨P, hPfin, hP⟩ := exists_finite_integral_cover (hW := hW)
  have := hPfin.to_subtype
  refine Finite.of_surjective (α := Option ↥P)
    (fun o ↦ o.elim (0 : W.Point ⧸ filtration hW 0) fun p ↦ QuotientAddGroup.mk p.1)
    fun c ↦ ?_
  obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk_surjective c
  match Q with
  | .zero => exact ⟨none, rfl⟩
  | .some x y h =>
    by_cases hmem : (.some x y h : W.Point) ∈ filtration hW 0
    · exact ⟨none, ((QuotientAddGroup.eq_zero_iff _).mpr hmem).symm⟩
    · have hxpole : ¬ exp (2 : ℤ) ≤ Valued.v x := fun hc ↦ hmem
        ((some_mem_filtration (hW := hW)).mpr (le_trans (exp_le_exp.mpr (by lia)) hc))
      obtain ⟨hxI, hyI⟩ := integral_of_not_mem hW h.left hxpole
      obtain ⟨p, hpP, hd⟩ := hP h hxI hyI
      exact ⟨some ⟨p, hpP⟩, ((QuotientAddGroup.eq_iff_sub_mem).mpr hd).symm⟩

theorem filtration_finiteIndex (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) (n : ℕ) : (filtration hW n).FiniteIndex := by
  induction n with
  | zero => exact filtration_zero_finiteIndex hW
  | succ k ih =>
    have h1 : (filtration hW (k + 1)).index ≠ 0 := by
      rw [← AddSubgroup.relIndex_mul_index (filtration_anti (hW := hW) (Nat.le_succ k))]
      exact Nat.mul_ne_zero (relIndex_filtration_succ_ne_zero k) ih.index_ne_zero
    exact ⟨h1⟩

theorem exists_filtration_equiv (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) :
    ∃ n, Nonempty (filtration hW n ≃+ v.adicCompletionIntegers K) := by
  obtain ⟨n, π, lhat, ehat, -, hπ0, hmax, hl0, he0, hle, hel, hadd⟩ :=
    exists_scaledLog (v := v) (K := K) W₀.formalGroupLaw
  obtain ⟨θ, hθ⟩ := exists_points_equiv_filtration (hW := hW)

  have hs (P : filtration hW n) : ∃ s ∈ maximalIdeal (v.adicCompletionIntegers K),
      (θ.symm (AddSubgroup.inclusion (filtration_anti (hW := hW) n.zero_le) P) () :
        v.adicCompletionIntegers K) = π ^ n * s := by
    refine exists_pi_pow_factor hmax ((hθ _ n).mpr ?_)
    rw [θ.apply_symm_apply, AddSubgroup.coe_inclusion]
    exact P.2
  choose sfun hsmem hseq using hs
  have hℓmem (P : filtration hW n) : MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat ∈
      maximalIdeal (v.adicCompletionIntegers K) :=
    ChabautyColeman.eval_unit_mem (hsmem P) hl0
  have hbij : Function.Bijective (fun P : filtration hW n ↦
      (⟨MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat, hℓmem P⟩ :
        maximalIdeal (v.adicCompletionIntegers K))) := by
    refine ⟨fun P Q h ↦ sfun_eval_injective θ hl0 hel hsmem hseq ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · rwa [Subtype.mk.injEq] at h
    · obtain ⟨P, hP⟩ := exists_sfun_eval_eq hπ0 hmax θ hθ he0 hle hseq hw
      exact ⟨P, Subtype.ext hP⟩
  obtain ⟨E2⟩ := maximalIdeal_addEquiv hπ0 hmax
  refine ⟨n, ⟨(AddEquiv.ofBijective (AddMonoidHom.mk' _ fun P Q ↦ Subtype.ext ?_)
    hbij).trans E2⟩⟩
  change MvPSeries.eval (fun _ : Unit ↦ sfun (P + Q)) lhat
    = MvPSeries.eval (fun _ : Unit ↦ sfun P) lhat + MvPSeries.eval (fun _ : Unit ↦ sfun Q) lhat
  rw [sfun_add hπ0 θ hsmem hseq P Q]
  exact ChabautyColeman.eval_scaledFC_add W₀.formalGroupLaw hadd (hsmem P) (hsmem Q)

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R) [DecidableEq (v.adicCompletion K)] [CharZero K]
  [Finite (R ⧸ v.asIdeal)] (W : Affine (v.adicCompletion K)) [W.IsElliptic]

open scoped Classical in

theorem exists_finiteIndex_addSubgroup_equiv_adicCompletionIntegers :
    ∃ U : AddSubgroup W.Point, U.FiniteIndex ∧ Nonempty (U ≃+ (v.adicCompletionIntegers K)) := by
  obtain ⟨C, W₀, hW⟩ := exists_variableChange_map_eq v W
  obtain ⟨n, ⟨e⟩⟩ := exists_filtration_equiv hW
  refine ⟨(filtration hW n).map (Point.equivVariableChange_noE W C : _ →+ _), ⟨?_⟩, ?_⟩
  · rw [AddSubgroup.index_map_equiv]
    exact (filtration_finiteIndex hW n).index_ne_zero
  · exact ⟨((AddEquiv.addSubgroupMap (Point.equivVariableChange_noE W C) _).symm.trans e)⟩

end WeierstrassCurve.Affine

end
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D28 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.TwoTorsionNormalization === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.TwoTorsionNormalization

open WeierstrassCurve

structure Data (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (T : E.toAffine.Point) where

  change : WeierstrassCurve.VariableChange ℚ

  a : ℚ

  b : ℚ
  originNonsingular :
    (change • E).toAffine.Nonsingular 0 0
  curve_eq :
    change • E = MazurTorsion.TwoIsogeny.sourceCurve a b
  map_origin :
    WeierstrassCurve.Affine.Point.equivVariableChange_noE E change
        (.some 0 0 originNonsingular) = T

namespace Data

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {T : E.toAffine.Point}

noncomputable def equiv (D : Data E T) :
    (D.change • E).toAffine.Point ≃+ E.toAffine.Point :=
  WeierstrassCurve.Affine.Point.equivVariableChange_noE E D.change

def origin (D : Data E T) :
    (D.change • E).toAffine.Point :=
  .some 0 0 D.originNonsingular

@[simp] theorem equiv_origin (D : Data E T) :
    D.equiv D.origin = T :=
  D.map_origin

noncomputable def pullback (D : Data E T)
    (P : E.toAffine.Point) :
    (D.change • E).toAffine.Point :=
  D.equiv.symm P

@[simp] theorem equiv_pullback (D : Data E T)
    (P : E.toAffine.Point) :
    D.equiv (D.pullback P) = P :=
  D.equiv.apply_symm_apply P

theorem addOrderOf_pullback (D : Data E T)
    (P : E.toAffine.Point) :
    addOrderOf (D.pullback P) = addOrderOf P := by
  rw [← AddEquiv.addOrderOf_eq D.equiv]
  exact congrArg addOrderOf (D.equiv_pullback P)

theorem nsmul_pullback_eq_origin (D : Data E T)
    (P : E.toAffine.Point) (n : ℕ)
    (h : n • P = T) :
    n • D.pullback P = D.origin := by
  apply D.equiv.injective
  rw [map_nsmul, D.equiv_pullback, D.equiv_origin]
  exact h

theorem source_isElliptic (D : Data E T) :
    (MazurTorsion.TwoIsogeny.sourceCurve D.a D.b).IsElliptic := by
  rw [← D.curve_eq]
  infer_instance

noncomputable def sourceEquiv (D : Data E T) :
    letI := D.source_isElliptic
    (MazurTorsion.TwoIsogeny.sourceCurve D.a D.b).toAffine.Point ≃+
      E.toAffine.Point :=
  (WeierstrassCurve.Affine.Point.equivOfEq D.curve_eq.symm).trans
    D.equiv

noncomputable def sourcePullback (D : Data E T)
    (P : E.toAffine.Point) :
    letI := D.source_isElliptic
    (MazurTorsion.TwoIsogeny.sourceCurve D.a D.b).toAffine.Point :=
  D.sourceEquiv.symm P

@[simp] theorem sourceEquiv_sourcePullback (D : Data E T)
    (P : E.toAffine.Point) :
    letI := D.source_isElliptic
    D.sourceEquiv (D.sourcePullback P) = P :=
  D.sourceEquiv.apply_symm_apply P

theorem addOrderOf_sourcePullback (D : Data E T)
    (P : E.toAffine.Point) :
    letI := D.source_isElliptic
    addOrderOf (D.sourcePullback P) = addOrderOf P := by
  letI := D.source_isElliptic
  rw [← AddEquiv.addOrderOf_eq D.sourceEquiv]
  exact congrArg addOrderOf (D.sourceEquiv_sourcePullback P)

theorem nsmul_sourcePullback_eq_sourceOrigin
    (D : Data E T) (P : E.toAffine.Point) (n : ℕ)
    (h : n • P = T) :
    letI := D.source_isElliptic
    n • D.sourcePullback P =
      MazurTorsion.TwoIsogeny.sourceOrigin D.a D.b := by
  letI := D.source_isElliptic
  apply D.sourceEquiv.injective
  rw [map_nsmul, D.sourceEquiv_sourcePullback]
  calc
    n • P = T := h
    _ = D.equiv D.origin := D.equiv_origin.symm
    _ = D.equiv
        (WeierstrassCurve.Affine.Point.equivOfEq D.curve_eq.symm
          (MazurTorsion.TwoIsogeny.sourceOrigin D.a D.b)) := by
      apply congrArg D.equiv
      simp [Data.origin, MazurTorsion.TwoIsogeny.sourceOrigin,
        WeierstrassCurve.Affine.Point.equivOfEq_some]

end Data

theorem exists_data_of_order_two
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (T : E.toAffine.Point) (hTorder : addOrderOf T = 2) :
    Nonempty (Data E T) := by
  have hT0 : T ≠ 0 := by
    intro hT0
    rw [hT0, addOrderOf_zero] at hTorder
    norm_num at hTorder
  have hTdouble : (2 : ℕ) • T = 0 := by
    rw [← hTorder]
    exact addOrderOf_nsmul_eq_zero T
  obtain ⟨theta, yT, hTns, hTxy⟩ :
      ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
        T = WeierstrassCurve.Affine.Point.some x y h := by
    cases hcase : T with
    | zero => exact (hT0 hcase).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hvertical : yT = E.toAffine.negY theta yT := by
    by_contra hne
    have hnonzero :
        WeierstrassCurve.Affine.Point.some theta yT hTns +
            WeierstrassCurve.Affine.Point.some theta yT hTns ≠ 0 := by
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne]
      exact WeierstrassCurve.Affine.Point.some_ne_zero _
    apply hnonzero
    rw [← two_nsmul, ← hTxy]
    exact hTdouble
  have hvertical' :
      E.a₃ + theta * E.a₁ + 2 * yT = 0 := by
    rw [WeierstrassCurve.Affine.negY] at hvertical
    linear_combination hvertical
  let C : WeierstrassCurve.VariableChange ℚ :=
    ⟨1, theta, -E.a₁ / 2, yT⟩
  let W : WeierstrassCurve ℚ := C • E
  have hWa₁ : W.a₁ = 0 := by
    dsimp [W, C]
    rw [WeierstrassCurve.variableChange_a₁]
    simp
    ring
  have hWa₃ : W.a₃ = 0 := by
    dsimp [W, C]
    rw [WeierstrassCurve.variableChange_a₃]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination hvertical'
  have hWa₆ : W.a₆ = 0 := by
    have heq := hTns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    dsimp [W, C]
    rw [WeierstrassCurve.variableChange_a₆]
    simp only [inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -heq
  have h00 : W.toAffine.Nonsingular 0 0 := by
    apply W.toAffine.equation_iff_nonsingular.mp
    rw [WeierstrassCurve.Affine.equation_zero]
    exact hWa₆
  let a : ℚ := W.a₂
  let b : ℚ := W.a₄
  have hWsource :
      W = MazurTorsion.TwoIsogeny.sourceCurve a b := by
    ext <;>
      simp [MazurTorsion.TwoIsogeny.sourceCurve,
        a, b, hWa₁, hWa₃, hWa₆]
  have hmapOrigin :
      WeierstrassCurve.Affine.Point.equivVariableChange_noE E C
          (WeierstrassCurve.Affine.Point.some 0 0 h00) = T := by
    rw [WeierstrassCurve.Affine.Point.equivVariableChange_noE_some,
      hTxy]
    exact WeierstrassCurve.Affine.Point.some_eq_some E
      (by simp [C]) (by simp [C])
  refine ⟨{
    change := C
    a := a
    b := b
    originNonsingular := ?_
    curve_eq := ?_
    map_origin := ?_ }⟩
  · simpa only [W] using h00
  · simpa only [W] using hWsource
  · simpa only [Data.origin] using hmapOrigin

end MazurTorsion.TwoTorsionNormalization
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.TwoTorsionNormalization === -/
