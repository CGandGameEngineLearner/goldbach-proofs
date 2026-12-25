import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.NaiveHeightDescent
import Conjectures.CenterManuscripts.MazurCompositeExclusions.RatNorthcott
import Conjectures.CenterManuscripts.MazurCompositeExclusions.TwoTorsion
import Conjectures.CenterManuscripts.MazurCompositeExclusions.XZeroTwentyOneDescent
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U08
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U60
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzVC

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB03.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.XZeroTwentyOneRankZero === -/
section
namespace MazurTorsion.XZeroTwentyOne

lemma fullTwoCurve_equation_of_nonsingular
    {U V : ℚ} (hP : fullTwoCurve.toAffine.Nonsingular U V) :
    V ^ 2 = U * (U ^ 2 - 2 * U - 63) := by
  have heq := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  norm_num [fullTwoCurve] at heq
  nlinarith [heq]

lemma onFullTwoCurve_of_nonsingular
    {U V : ℚ} (hP : fullTwoCurve.toAffine.Nonsingular U V) :
    OnFullTwoCurve U V := by
  have h := fullTwoCurve_equation_of_nonsingular hP
  unfold OnFullTwoCurve
  linear_combination h

lemma nonsingular_of_onFullTwoCurve
    {U V : ℚ} (h : OnFullTwoCurve U V) :
    fullTwoCurve.toAffine.Nonsingular U V := by
  apply fullTwoCurve.toAffine.equation_iff_nonsingular.mp
  rw [WeierstrassCurve.Affine.equation_iff]
  unfold OnFullTwoCurve at h
  norm_num [fullTwoCurve]
  linear_combination h

private abbrev reduceTwoOfFour : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)

private lemma odd_leaf_obstruction :
    ∀ μ n c : ZMod 4,
      reduceTwoOfFour μ ≠ 0 → reduceTwoOfFour n ≠ 0 →
      c ^ 2 ≠ 2 * μ ^ 4 + μ ^ 2 * n ^ 2 + 8 * n ^ 4 := by
  decide

private lemma even_leaf_obstruction :
    ∀ ν n c : ZMod 4,
      reduceTwoOfFour n ≠ 0 →
      c ^ 2 ≠ 8 * ν ^ 4 + ν ^ 2 * n ^ 2 + 2 * n ^ 4 := by
  decide

private lemma intCast_reduceTwoOfFour_ne_zero
    {m : ℤ} (hm : ¬ (2 : ℤ) ∣ m) :
    reduceTwoOfFour (m : ZMod 4) ≠ 0 := by
  intro h
  apply hm
  have : ((m : ZMod 2) : ZMod 2) = 0 := by
    simpa [reduceTwoOfFour] using h
  rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at this

private lemma two_dvd_of_two_dvd_sq {c : ℤ} (h : (2 : ℤ) ∣ c ^ 2) :
    (2 : ℤ) ∣ c :=
  (Int.Prime.dvd_pow' (by norm_num) h)

private lemma no_dual_two_class_int
    {m n c : ℤ} (hmn : IsCoprime m n) :
    c ^ 2 ≠ 2 * (m ^ 4 + 2 * m ^ 2 * n ^ 2 + 64 * n ^ 4) := by
  intro hc
  have hc2 : (2 : ℤ) ∣ c := by
    apply two_dvd_of_two_dvd_sq
    exact ⟨m ^ 4 + 2 * m ^ 2 * n ^ 2 + 64 * n ^ 4, hc⟩
  obtain ⟨c₁, rfl⟩ := hc2
  have hc₁ : 2 * c₁ ^ 2 = m ^ 4 + 2 * m ^ 2 * n ^ 2 + 64 * n ^ 4 := by
    nlinarith [hc]
  have hm2 : (2 : ℤ) ∣ m := by
    by_contra hodd
    have h1 : (m : ZMod 4) ^ 4 + 2 * (m : ZMod 4) ^ 2 * (n : ZMod 4) ^ 2 +
        64 * (n : ZMod 4) ^ 4 = 2 * (c₁ : ZMod 4) ^ 2 := by
      have := congrArg (fun z : ℤ ↦ (z : ZMod 4)) hc₁
      push_cast at this
      linear_combination -this
    have hmu : reduceTwoOfFour (m : ZMod 4) ≠ 0 :=
      intCast_reduceTwoOfFour_ne_zero hodd

    revert h1
    have : ∀ M N C : ZMod 4, reduceTwoOfFour M ≠ 0 →
        M ^ 4 + 2 * M ^ 2 * N ^ 2 + 64 * N ^ 4 ≠ 2 * C ^ 2 := by
      decide
    exact this _ _ _ hmu
  obtain ⟨μ, rfl⟩ := hm2
  have hn_odd : ¬ (2 : ℤ) ∣ n := by
    intro hn
    have : IsUnit (2 : ℤ) := hmn.isUnit_of_dvd' ⟨μ, rfl⟩ hn
    norm_num [Int.isUnit_iff] at this
  have hc₂eq : c₁ ^ 2 = 8 * μ ^ 4 + 4 * μ ^ 2 * n ^ 2 + 32 * n ^ 4 := by
    nlinarith [hc₁]
  have hc₁2 : (2 : ℤ) ∣ c₁ := by
    apply two_dvd_of_two_dvd_sq
    exact ⟨4 * μ ^ 4 + 2 * μ ^ 2 * n ^ 2 + 16 * n ^ 4, by linarith [hc₂eq]⟩
  obtain ⟨c₂, rfl⟩ := hc₁2
  have hc₂ : c₂ ^ 2 = 2 * μ ^ 4 + μ ^ 2 * n ^ 2 + 8 * n ^ 4 := by
    nlinarith [hc₂eq]
  by_cases hμ : (2 : ℤ) ∣ μ
  · obtain ⟨ν, rfl⟩ := hμ
    have hc₃eq : c₂ ^ 2 = 32 * ν ^ 4 + 4 * ν ^ 2 * n ^ 2 + 8 * n ^ 4 := by
      nlinarith [hc₂]
    have hc₂2 : (2 : ℤ) ∣ c₂ := by
      apply two_dvd_of_two_dvd_sq
      exact ⟨16 * ν ^ 4 + 2 * ν ^ 2 * n ^ 2 + 4 * n ^ 4, by linarith [hc₃eq]⟩
    obtain ⟨c₃, rfl⟩ := hc₂2
    have hc₃ : c₃ ^ 2 = 8 * ν ^ 4 + ν ^ 2 * n ^ 2 + 2 * n ^ 4 := by
      nlinarith [hc₃eq]
    apply even_leaf_obstruction (ν : ZMod 4) (n : ZMod 4) (c₃ : ZMod 4)
      (intCast_reduceTwoOfFour_ne_zero hn_odd)
    have := congrArg (fun z : ℤ ↦ (z : ZMod 4)) hc₃
    push_cast at this
    linear_combination this
  · apply odd_leaf_obstruction (μ : ZMod 4) (n : ZMod 4) (c₂ : ZMod 4)
      (intCast_reduceTwoOfFour_ne_zero hμ)
      (intCast_reduceTwoOfFour_ne_zero hn_odd)
    have := congrArg (fun z : ℤ ↦ (z : ZMod 4)) hc₂
    push_cast at this
    linear_combination this

private lemma no_dual_two_class_rat (z q : ℚ) :
    q ^ 2 ≠ 2 * (z ^ 4 + 2 * z ^ 2 + 64) := by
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
        ((2 * (m ^ 4 + 2 * m ^ 2 * n ^ 2 + 64 * n ^ 4) : ℤ) : ℚ) := by
    rw [hz] at hq
    push_cast
    field_simp at hq
    nlinarith [hq]
  have hsq :
      IsSquare ((2 * (m ^ 4 + 2 * m ^ 2 * n ^ 2 + 64 * n ^ 4) : ℤ) : ℚ) :=
    ⟨q * (n : ℚ) ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨c, hc⟩ := Rat.isSquare_intCast_iff.mp hsq
  exact no_dual_two_class_int hmn (by simpa [pow_two] using hc.symm)

private lemma common_divisor_dual_dvd_256
    {m n d : ℤ} (hmn : IsCoprime m n)
    (hA : d ∣ m * n)
    (hB : d ∣ m ^ 2 + 4 * m * n + 256 * n ^ 2) :
    d ∣ 256 := by
  have hm3 : d ∣ m ^ 3 := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨m * b - (4 * m + 256 * n) * a, ?_⟩
    linear_combination m * hb - (4 * m + 256 * n) * ha
  have h256n3 : d ∣ 256 * n ^ 3 := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨n * b - (m + 4 * n) * a, ?_⟩
    linear_combination n * hb - (m + 4 * n) * ha
  have hd_coprime_n3 : IsCoprime d (n ^ 3) :=
    hmn.pow.of_isCoprime_of_dvd_left hm3
  exact hd_coprime_n3.dvd_of_dvd_mul_right
    (by simpa [mul_comm] using h256n3)

private lemma squareclass_of_gcd_dvd_256
    {A B C : ℤ} (hA : A ≠ 0) (hAB : A * B = C ^ 2)
    (hgcd : GCDMonoid.gcd A B ∣ (256 : ℤ)) :
    ∃ z : ℤ,
      A = z ^ 2 ∨ A = -z ^ 2 ∨
      A = 2 * z ^ 2 ∨ A = -(2 * z ^ 2) := by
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
  have hdivNat : g.natAbs ∣ 256 := by
    simpa using Int.natAbs_dvd_natAbs.mpr hgcd
  have hdivNat' : g.natAbs ∣ 2 ^ 8 := by
    have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
    rwa [h256] at hdivNat
  obtain ⟨k, hk_le, hk⟩ :=
    (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).mp hdivNat'
  have hgk : g = 2 ^ k := by
    have : (g.natAbs : ℤ) = ((2 : ℕ) ^ k : ℕ) := by exact_mod_cast hk
    rw [Int.natCast_natAbs, abs_of_pos hgpos] at this
    simpa using this
  obtain ⟨z, hz | hz⟩ := Int.sq_of_isCoprime habcop hab
  ·
    have hAz : A = 2 ^ k * z ^ 2 := by rw [← hga, hz, hgk]
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨2 ^ j * z, Or.inl ?_⟩
      rw [hAz, hj]
      ring
    · refine ⟨2 ^ j * z, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [hAz, hj]
      ring
  · have hAz : A = -(2 ^ k * z ^ 2) := by rw [← hga, hz, hgk]; ring
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨2 ^ j * z, Or.inr (Or.inl ?_)⟩
      rw [hAz, hj]
      ring
    · refine ⟨2 ^ j * z, Or.inr (Or.inr (Or.inr ?_))⟩
      rw [hAz, hj]
      ring

theorem dual_abscissa_isSquare
    {X Y : ℚ} (hX0 : X ≠ 0)
    (hdual : Y ^ 2 = X * (X ^ 2 + 4 * X + 256)) :
    IsSquare X := by

  have hXpos : 0 < X := by
    rcases lt_or_gt_of_ne hX0 with hneg | hpos
    · exfalso
      nlinarith [sq_nonneg Y, sq_nonneg (X + 2), hdual]
    · exact hpos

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
        (((m * n) * (m ^ 2 + 4 * m * n + 256 * n ^ 2) : ℤ) : ℚ) := by
    rw [hX] at hdual
    push_cast
    field_simp at hdual
    linear_combination (n : ℚ) * hdual
  have hsq :
      IsSquare
        (((m * n) * (m ^ 2 + 4 * m * n + 256 * n ^ 2) : ℤ) : ℚ) :=
    ⟨Y * (n : ℚ) ^ 2, by simpa [pow_two] using hscaled.symm⟩
  obtain ⟨C, hC⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hAB : (m * n) * (m ^ 2 + 4 * m * n + 256 * n ^ 2) = C ^ 2 := by
    simpa [pow_two] using hC
  have hA0 : m * n ≠ 0 := by
    apply mul_ne_zero hm0
    dsimp [n]
    exact_mod_cast X.den_ne_zero
  have hgcd : GCDMonoid.gcd (m * n) (m ^ 2 + 4 * m * n + 256 * n ^ 2) ∣
      (256 : ℤ) :=
    common_divisor_dual_dvd_256 hmn
      (GCDMonoid.gcd_dvd_left _ _)
      (GCDMonoid.gcd_dvd_right _ _)
  obtain ⟨z, hz | hz | hz | hz⟩ :=
    squareclass_of_gcd_dvd_256 hA0 hAB hgcd
  ·
    refine ⟨(z : ℚ) / (n : ℚ), ?_⟩
    rw [hX]
    have hzQ : ((m : ℚ) * n) = (z : ℚ) ^ 2 := by exact_mod_cast hz
    field_simp
    nlinarith [hzQ]
  ·
    exfalso
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      norm_num at hz
      exact hA0 (mul_eq_zero.mpr hz)
    have hz2 : 0 < z ^ 2 :=
      lt_of_le_of_ne (sq_nonneg z) (Ne.symm (pow_ne_zero 2 hz0))
    have hmnneg : m * n < 0 := by
      rw [hz]
      linarith
    have hnposZ : (0 : ℤ) < n := by
      dsimp [n]
      exact_mod_cast X.den_pos
    have hmneg : m < 0 := by nlinarith [hmnneg, hnposZ]
    have hXneg : X < 0 := by
      rw [hX]
      apply div_neg_of_neg_of_pos
      · exact_mod_cast hmneg
      · exact_mod_cast hnposZ
    linarith
  ·
    exfalso
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      norm_num at hz
      exact hA0 (mul_eq_zero.mpr hz)
    have hXval : X = 2 * ((z : ℚ) / n) ^ 2 := by
      rw [hX]
      have hzQ : ((m : ℚ) * n) = 2 * (z : ℚ) ^ 2 := by exact_mod_cast hz
      field_simp
      nlinarith [hzQ]
    have hr0 : ((z : ℚ) / n) ≠ 0 :=
      div_ne_zero (by exact_mod_cast hz0) hn0
    set r : ℚ := (z : ℚ) / n with hrdef
    have hq : (Y / (2 * r)) ^ 2 = 2 * (r ^ 4 + 2 * r ^ 2 + 64) := by
      rw [div_pow]
      rw [hXval] at hdual
      field_simp [hr0]
      nlinarith [hdual]
    exact no_dual_two_class_rat r (Y / (2 * r)) hq
  ·
    exfalso
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hz
      norm_num at hz
      exact hA0 (mul_eq_zero.mpr hz)
    have hz2 : 0 < z ^ 2 :=
      lt_of_le_of_ne (sq_nonneg z) (Ne.symm (pow_ne_zero 2 hz0))
    have hmnneg : m * n < 0 := by
      rw [hz]
      linarith
    have hnposZ : (0 : ℤ) < n := by
      dsimp [n]
      exact_mod_cast X.den_pos
    have hmneg : m < 0 := by nlinarith [hmnneg, hnposZ]
    have hXneg : X < 0 := by
      rw [hX]
      apply div_neg_of_neg_of_pos
      · exact_mod_cast hmneg
      · exact_mod_cast hnposZ
    linarith

private lemma y_linear_of_reverse_definition
    {X Y q v : ℚ} (hq0 : q ≠ 0)
    (hv : v = 1 + X / 2 - Y / (2 * q)) :
    Y = q * (X + 2 - 2 * v) := by
  field_simp [hq0] at hv
  linear_combination hv

private lemma y_formula_of_reverse_linear
    {X Y q v : ℚ} (hv0 : v ≠ 0)
    (hlinear : Y = q * (X + 2 - 2 * v))
    (hXv : X * v = v ^ 2 - 2 * v - 63) :
    Y = -q * (v ^ 2 + 63) / v := by
  rw [hlinear]
  field_simp [hv0]
  linear_combination q * hXv

private lemma y_formula_squared
    {Y q v : ℚ} (hv0 : v ≠ 0)
    (hY : Y = -q * (v ^ 2 + 63) / v) :
    Y ^ 2 * v ^ 2 = q ^ 2 * (v ^ 2 + 63) ^ 2 := by
  rw [hY]
  field_simp [hv0]

theorem double_of_square_abscissa
    {U V : ℚ} (hU0 : U ≠ 0)
    (hP : fullTwoCurve.toAffine.Nonsingular U V)
    (hUSquare : IsSquare U) :
    ∃ Q : fullTwoCurve.toAffine.Point,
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
  have hcurve : V ^ 2 = U * (U ^ 2 - 2 * U - 63) :=
    fullTwoCurve_equation_of_nonsingular hP
  let t : ℚ := V / s
  have ht : t ^ 2 = U ^ 2 - 2 * U - 63 := by
    dsimp [t]
    rw [div_pow]
    field_simp [hs0]
    nlinarith [hcurve, hU]
  let X : ℚ := 2 * U - 2 - 2 * t
  let X' : ℚ := 2 * U - 2 + 2 * t
  have hXprod : X * X' = 256 := by
    dsimp [X, X']
    nlinarith [ht]
  have hX0 : X ≠ 0 := by
    intro h
    rw [h] at hXprod
    norm_num at hXprod
  have hdualFactor :
      X ^ 2 + 4 * X + 256 = 4 * U * X := by
    dsimp [X]
    nlinarith [ht]
  let Y : ℚ := 2 * s * X
  have hdual :
      Y ^ 2 = X * (X ^ 2 + 4 * X + 256) := by
    rw [hdualFactor]
    dsimp [Y]
    rw [hU]
    ring
  obtain ⟨q, hq⟩ := dual_abscissa_isSquare hX0 hdual
  have hXq : X = q ^ 2 := by
    simpa [pow_two] using hq
  have hq0 : q ≠ 0 := by
    intro h
    rw [h] at hXq
    norm_num at hXq
    exact hX0 hXq
  have hYq :
      (Y / q) ^ 2 = X ^ 2 + 4 * X + 256 := by
    rw [div_pow]
    field_simp [hq0]
    nlinarith [hdual, hXq]
  let v : ℚ := 1 + X / 2 - Y / (2 * q)
  let w : ℚ := q * v
  have hvdef : v = 1 + X / 2 - Y / (2 * q) := rfl
  have hwdef : w = q * v := rfl
  have hXv : X * v = v ^ 2 - 2 * v - 63 := by
    dsimp [v]
    field_simp [hq0] at hYq ⊢
    nlinarith [hYq, hXq]
  have hv0 : v ≠ 0 := by
    intro hv
    rw [hv] at hXv
    norm_num at hXv
  have hw0 : w ≠ 0 :=
    mul_ne_zero hq0 hv0
  have hcurveQ : w ^ 2 = v * (v ^ 2 - 2 * v - 63) := by
    rw [hwdef, ← hXv, hXq]
    ring
  have hQ : fullTwoCurve.toAffine.Nonsingular v w := by
    apply fullTwoCurve.toAffine.equation_iff_nonsingular.mp
    rw [WeierstrassCurve.Affine.equation_iff]
    norm_num [fullTwoCurve]
    linear_combination hcurveQ
  have hwneneg : w ≠ -w := by
    intro h
    apply hw0
    linarith
  have hneg : w ≠ fullTwoCurve.toAffine.negY v w := by
    simp only [WeierstrassCurve.Affine.negY]
    norm_num [fullTwoCurve]
    exact hwneneg
  let Q : fullTwoCurve.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some v w hQ
  have hdouble :=
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne
      (h₁ := hQ) hneg
  have hslope :
      fullTwoCurve.toAffine.slope v v w w =
        (3 * v ^ 2 - 4 * v - 63) / (2 * w) := by
    simp [WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY, fullTwoCurve, hwneneg]
    ring
  have haddX :
      fullTwoCurve.toAffine.addX v v
          (fullTwoCurve.toAffine.slope v v w w) =
        (v ^ 2 + 63) ^ 2 / (4 * w ^ 2) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX]
    norm_num [fullTwoCurve]
    field_simp [hw0]
    rw [hcurveQ]
    ring
  have hYformula :
      Y = -q * (v ^ 2 + 63) / v :=
    y_formula_of_reverse_linear hv0
      (y_linear_of_reverse_definition hq0 hvdef) hXv
  have haddXeq :
      fullTwoCurve.toAffine.addX v v
          (fullTwoCurve.toAffine.slope v v w w) = U := by
    rw [haddX]
    have hYsq : Y ^ 2 = 4 * U * X ^ 2 := by
      dsimp [Y]
      rw [hU]
      ring
    have hYformulaCleared :
        Y ^ 2 * v ^ 2 =
          q ^ 2 * (v ^ 2 + 63) ^ 2 :=
      y_formula_squared hv0 hYformula
    have hcancel :
        q ^ 2 * (v ^ 2 + 63) ^ 2 =
          q ^ 2 * (4 * U * q ^ 2 * v ^ 2) := by
      calc
        q ^ 2 * (v ^ 2 + 63) ^ 2 =
            Y ^ 2 * v ^ 2 := hYformulaCleared.symm
        _ = q ^ 2 * (4 * U * q ^ 2 * v ^ 2) := by
          rw [hYsq, hXq]
          ring
    have htarget :
        (v ^ 2 + 63) ^ 2 = 4 * w ^ 2 * U := by
      have hcancelled :=
        mul_left_cancel₀ (pow_ne_zero 2 hq0) hcancel
      calc
        (v ^ 2 + 63) ^ 2 =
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

theorem abscissa_class_of_ne_zero
    {V W : ℚ} (hV0 : V ≠ 0) (hcurve : OnFullTwoCurve V W) :
    (∃ r : ℚ, r ≠ 0 ∧ V = r ^ 2) ∨
    (∃ r : ℚ, r ≠ 0 ∧ V = -(3 * r ^ 2)) ∨
    (∃ r : ℚ, r ≠ 0 ∧ V = -(7 * r ^ 2)) ∨
    (∃ r : ℚ, r ≠ 0 ∧ V = 21 * r ^ 2) := by
  have hinv := translate_by_zero_twoTorsion hV0 hcurve
  rcases abscissa_squareClass hV0 hcurve with
      ⟨r, hc⟩ | ⟨r, hc⟩ | ⟨r, hc⟩ | ⟨r, hc⟩ |
      ⟨r, hc⟩ | ⟨r, hc⟩ | ⟨r, hc⟩ | ⟨r, hc⟩
  all_goals
    have hr : r ≠ 0 := by
      intro hz
      rw [hz] at hc
      norm_num at hc
      exact hV0 hc
  · exact Or.inl ⟨r, hr, hc⟩
  · exact (no_negativeOne_squareClass hr hc hcurve).elim
  · exact (no_three_squareClass hr hc hcurve).elim
  · exact Or.inr (Or.inl ⟨r, hr, hc⟩)
  ·
    exfalso
    have hr' : (3 / r : ℚ) ≠ 0 := div_ne_zero (by norm_num) hr
    have hc' : -63 / V = -(3 / r) ^ 2 := by
      rw [hc]
      field_simp
      ring
    exact no_negativeOne_squareClass hr' hc' hinv
  · exact Or.inr (Or.inr (Or.inl ⟨r, hr, hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r, hr, hc⟩))
  ·
    exfalso
    have hr' : (1 / r : ℚ) ≠ 0 := div_ne_zero (by norm_num) hr
    have hc' : -63 / V = 3 * (1 / r) ^ 2 := by
      rw [hc]
      field_simp
      ring
    exact no_three_squareClass hr' hc' hinv

private lemma nonsingular_zero_zero :
    fullTwoCurve.toAffine.Nonsingular 0 0 :=
  nonsingular_of_onFullTwoCurve (by norm_num [OnFullTwoCurve])

private lemma nonsingular_nine_zero :
    fullTwoCurve.toAffine.Nonsingular 9 0 :=
  nonsingular_of_onFullTwoCurve (by norm_num [OnFullTwoCurve])

private lemma nonsingular_negSeven_zero :
    fullTwoCurve.toAffine.Nonsingular (-7) 0 :=
  nonsingular_of_onFullTwoCurve (by norm_num [OnFullTwoCurve])

private lemma nonsingular_negThree_twelve :
    fullTwoCurve.toAffine.Nonsingular (-3) 12 :=
  nonsingular_of_onFullTwoCurve (by norm_num [OnFullTwoCurve])

private lemma nonsingular_negThree_negTwelve :
    fullTwoCurve.toAffine.Nonsingular (-3) (-12) :=
  nonsingular_of_onFullTwoCurve (by norm_num [OnFullTwoCurve])

private lemma nonsingular_twentyOne_eightyFour :
    fullTwoCurve.toAffine.Nonsingular 21 84 :=
  nonsingular_of_onFullTwoCurve (by norm_num [OnFullTwoCurve])

private lemma nonsingular_twentyOne_negEightyFour :
    fullTwoCurve.toAffine.Nonsingular 21 (-84) :=
  nonsingular_of_onFullTwoCurve (by norm_num [OnFullTwoCurve])

def T : fullTwoCurve.toAffine.Point :=
  .some 0 0 nonsingular_zero_zero

def T₉ : fullTwoCurve.toAffine.Point :=
  .some 9 0 nonsingular_nine_zero

def T₇ : fullTwoCurve.toAffine.Point :=
  .some (-7) 0 nonsingular_negSeven_zero

def P₃ : fullTwoCurve.toAffine.Point :=
  .some (-3) 12 nonsingular_negThree_twelve

def P₃neg : fullTwoCurve.toAffine.Point :=
  .some (-3) (-12) nonsingular_negThree_negTwelve

def P₂₁ : fullTwoCurve.toAffine.Point :=
  .some 21 84 nonsingular_twentyOne_eightyFour

def P₂₁neg : fullTwoCurve.toAffine.Point :=
  .some 21 (-84) nonsingular_twentyOne_negEightyFour

private lemma negY_eq {x y : ℚ} :
    fullTwoCurve.toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, fullTwoCurve]

private lemma neg_T : -T = T := by
  rw [T, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [WeierstrassCurve.Affine.negY, fullTwoCurve]

private lemma neg_P₃ : -P₃ = P₃neg := by
  rw [P₃, P₃neg, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [WeierstrassCurve.Affine.negY, fullTwoCurve]

private lemma neg_P₂₁ : -P₂₁ = P₂₁neg := by
  rw [P₂₁, P₂₁neg, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  norm_num [WeierstrassCurve.Affine.negY, fullTwoCurve]

theorem P₃_add_T : P₃ + T = P₂₁ := by
  rw [P₃, T, P₂₁]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne
    (by norm_num : (-3 : ℚ) ≠ 0)]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · norm_num [WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope, fullTwoCurve]
  · norm_num [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.slope, fullTwoCurve]

theorem P₂₁_add_T : P₂₁ + T = P₃ := by
  rw [P₃, T, P₂₁]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne
    (by norm_num : (21 : ℚ) ≠ 0)]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · norm_num [WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope, fullTwoCurve]
  · norm_num [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.slope, fullTwoCurve]

private lemma decompose_of_sub_eq_some
    {P R : fullTwoCurve.toAffine.Point} {x y : ℚ}
    {hxy : fullTwoCurve.toAffine.Nonsingular x y}
    (hsub : P - R = .some x y hxy)
    (hx0 : x ≠ 0) (hxSquare : IsSquare x) :
    ∃ Q : fullTwoCurve.toAffine.Point, P = R + (2 : ℕ) • Q := by
  obtain ⟨Q, hQ⟩ :=
    double_of_square_abscissa hx0 hxy hxSquare
  refine ⟨Q, ?_⟩
  calc
    P = R + (P - R) := by abel
    _ = R + (2 : ℕ) • Q := by rw [hsub, hQ]

private lemma decompose_negSeven_class
    {U V z : ℚ} (hU0 : U ≠ 0)
    (hP : fullTwoCurve.toAffine.Nonsingular U V)
    (hU : U = -(7 * z ^ 2)) :
    ∃ Q : fullTwoCurve.toAffine.Point,
      .some U V hP = T + (2 : ℕ) • Q := by
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz] at hU
    norm_num at hU
    exact hU0 hU
  have hcurve := fullTwoCurve_equation_of_nonsingular hP
  have hslope :
      fullTwoCurve.toAffine.slope U 0 V 0 = V / U := by
    simp [WeierstrassCurve.Affine.slope, hU0]
  have haddX :
      fullTwoCurve.toAffine.addX U 0
          (fullTwoCurve.toAffine.slope U 0 V 0) = -63 / U := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX]
    norm_num [fullTwoCurve]
    field_simp [hU0]
    nlinarith [hcurve]
  let hsum : fullTwoCurve.toAffine.Nonsingular
      (fullTwoCurve.toAffine.addX U 0
        (fullTwoCurve.toAffine.slope U 0 V 0))
      (fullTwoCurve.toAffine.addY U 0 V
        (fullTwoCurve.toAffine.slope U 0 V 0)) :=
    WeierstrassCurve.Affine.nonsingular_add
      hP nonsingular_zero_zero (fun h ↦ hU0 h.1)
  have hsub :
      (.some U V hP : fullTwoCurve.toAffine.Point) - T =
        .some
          (fullTwoCurve.toAffine.addX U 0
            (fullTwoCurve.toAffine.slope U 0 V 0))
          (fullTwoCurve.toAffine.addY U 0 V
            (fullTwoCurve.toAffine.slope U 0 V 0)) hsum := by
    rw [sub_eq_add_neg, neg_T]
    change (.some U V hP : fullTwoCurve.toAffine.Point) +
        .some 0 0 nonsingular_zero_zero = _
    exact WeierstrassCurve.Affine.Point.add_of_X_ne hU0
  apply decompose_of_sub_eq_some hsub
  · rw [haddX, hU]
    apply div_ne_zero (by norm_num)
    intro h
    rw [h] at hU
    exact hU0 hU
  · refine ⟨3 / z, ?_⟩
    rw [haddX, hU]
    field_simp [hz0]
    ring

private lemma decompose_affine_rep
    {U V xR yR : ℚ}
    (hP : fullTwoCurve.toAffine.Nonsingular U V)
    (hR : fullTwoCurve.toAffine.Nonsingular xR yR)
    (hRneg : fullTwoCurve.toAffine.Nonsingular xR (-yR))
    (hU0 : U ≠ 0) (hxR0 : xR ≠ 0) (hne : U ≠ xR)
    {ρ : ℚ} (hρ0 : ρ ≠ 0) (hprod : U * xR = ρ ^ 2) :
    (∃ Q : fullTwoCurve.toAffine.Point,
      .some U V hP = .some xR yR hR + (2 : ℕ) • Q) ∨
    .some U V hP = .some xR yR hR + T := by
  have hcurveP := fullTwoCurve_equation_of_nonsingular hP
  have hcurveR := fullTwoCurve_equation_of_nonsingular hR
  have hnesub : U - xR ≠ 0 := sub_ne_zero.mpr hne
  have hnegR :
      -(.some xR yR hR : fullTwoCurve.toAffine.Point) =
        .some xR (-yR) hRneg := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨trivial, negY_eq⟩
  set L : ℚ := fullTwoCurve.toAffine.slope U xR V (-yR) with hLdef
  have hL : L * (U - xR) = V + yR := by
    rw [hLdef, WeierstrassCurve.Affine.slope_of_X_ne hne]
    field_simp [hnesub]
    ring
  have haddX :
      fullTwoCurve.toAffine.addX U xR L = L ^ 2 + 2 - U - xR := by
    simp only [WeierstrassCurve.Affine.addX]
    norm_num [fullTwoCurve]
  have hkey :
      fullTwoCurve.toAffine.addX U xR L * (U * xR) =
        (V - L * U) ^ 2 := by
    have hA2 : L ^ 2 * (U - xR) ^ 2 = (V + yR) ^ 2 := by
      linear_combination (L * (U - xR) + (V + yR)) * hL
    have hVL2 :
        (V - L * U) ^ 2 * (U - xR) ^ 2 =
          (V * (U - xR) - (V + yR) * U) ^ 2 := by
      linear_combination
        (((V - L * U) * (U - xR) +
            (V * (U - xR) - (V + yR) * U)) * (-U)) * hL
    have hcleared :
        (fullTwoCurve.toAffine.addX U xR L * (U * xR) -
            (V - L * U) ^ 2) * (U - xR) ^ 2 = 0 := by
      rw [haddX]
      linear_combination
        (U * xR) * hA2 - hVL2 + (xR * (U - xR)) * hcurveP -
          (U * (U - xR)) * hcurveR
    have hne2 : (U - xR) ^ 2 ≠ 0 := pow_ne_zero 2 hnesub
    rcases mul_eq_zero.mp hcleared with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne2
  let hsum : fullTwoCurve.toAffine.Nonsingular
      (fullTwoCurve.toAffine.addX U xR L)
      (fullTwoCurve.toAffine.addY U xR V L) :=
    WeierstrassCurve.Affine.nonsingular_add
      hP hRneg (fun h ↦ (hne h.1).elim)
  have hsub :
      (.some U V hP : fullTwoCurve.toAffine.Point) -
          .some xR yR hR =
        .some
          (fullTwoCurve.toAffine.addX U xR L)
          (fullTwoCurve.toAffine.addY U xR V L) hsum := by
    rw [sub_eq_add_neg, hnegR]
    exact WeierstrassCurve.Affine.Point.add_of_X_ne hne
  have hUxR : U * xR ≠ 0 := mul_ne_zero hU0 hxR0
  by_cases hc0 : V - L * U = 0
  ·
    right
    have haddX0 : fullTwoCurve.toAffine.addX U xR L = 0 := by
      have h0 : fullTwoCurve.toAffine.addX U xR L * (U * xR) = 0 := by
        rw [hkey, hc0]
        norm_num
      exact (mul_eq_zero.mp h0).resolve_right hUxR
    have haddY0 :
        fullTwoCurve.toAffine.addY U xR V L = 0 := by
      have hOn := onFullTwoCurve_of_nonsingular hsum
      rw [haddX0] at hOn
      unfold OnFullTwoCurve at hOn
      norm_num at hOn
      exact hOn
    have hsubT :
        (.some U V hP : fullTwoCurve.toAffine.Point) -
            .some xR yR hR = T := by
      rw [hsub, T]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨haddX0, haddY0⟩
    calc
      (.some U V hP : fullTwoCurve.toAffine.Point) =
          .some xR yR hR +
            ((.some U V hP : fullTwoCurve.toAffine.Point) -
              .some xR yR hR) := by abel
      _ = .some xR yR hR + T := by rw [hsubT]
  · left
    apply decompose_of_sub_eq_some hsub
    · intro h
      rw [h] at hkey
      norm_num at hkey
      exact hc0 ((pow_eq_zero_iff (two_ne_zero)).mp hkey.symm)
    · refine ⟨(V - L * U) / ρ, ?_⟩
      have haddXval : fullTwoCurve.toAffine.addX U xR L =
          (V - L * U) ^ 2 / (U * xR) := by
        rw [eq_div_iff hUxR]
        exact hkey
      rw [haddXval, hprod]
      field_simp [hρ0]

theorem four_doubling_cosets (P : fullTwoCurve.toAffine.Point) :
    (∃ Q : fullTwoCurve.toAffine.Point, P = (2 : ℕ) • Q) ∨
    (∃ Q : fullTwoCurve.toAffine.Point, P = T + (2 : ℕ) • Q) ∨
    (∃ Q : fullTwoCurve.toAffine.Point, P = P₃ + (2 : ℕ) • Q) ∨
    (∃ Q : fullTwoCurve.toAffine.Point, P = P₂₁ + (2 : ℕ) • Q) := by
  cases P with
  | zero =>
      left
      exact ⟨0, rfl⟩
  | some U V hP =>
      have hcurve := fullTwoCurve_equation_of_nonsingular hP
      rcases eq_or_ne U 0 with rfl | hU0
      · have hV : V = 0 := by
          norm_num at hcurve
          nlinarith [sq_nonneg V]
        subst V
        right; left
        refine ⟨0, ?_⟩
        simp [T]
      · have hOn : OnFullTwoCurve U V :=
          onFullTwoCurve_of_nonsingular hP
        rcases abscissa_class_of_ne_zero hU0 hOn with
            ⟨r, hr, hU⟩ | ⟨r, hr, hU⟩ | ⟨r, hr, hU⟩ | ⟨r, hr, hU⟩
        ·
          left
          obtain ⟨Q, hQ⟩ :=
            double_of_square_abscissa hU0 hP ⟨r, by rw [hU]; ring⟩
          exact ⟨Q, hQ.symm⟩
        ·
          rcases eq_or_ne U (-3) with rfl | hne
          · have hV : V = 12 ∨ V = -12 := by
              norm_num at hcurve
              have : (V - 12) * (V + 12) = 0 := by nlinarith [hcurve]
              rcases mul_eq_zero.mp this with h | h
              · exact Or.inl (by linarith)
              · exact Or.inr (by linarith)
            rcases hV with rfl | rfl
            · right; right; left
              exact ⟨0, by simp [P₃]⟩
            · right; right; left
              refine ⟨P₃neg, ?_⟩
              rw [← neg_P₃]
              have : (.some (-3) (-12)
                  nonsingular_negThree_negTwelve :
                    fullTwoCurve.toAffine.Point) = -P₃ := by
                rw [neg_P₃]
                rfl
              rw [this]
              simp only [two_nsmul]
              abel
          · have hρ : U * (-3) = (3 * r) ^ 2 := by
              rw [hU]
              ring
            rcases decompose_affine_rep hP
                nonsingular_negThree_twelve
                nonsingular_negThree_negTwelve
                hU0 (by norm_num) hne
                (by positivity : (3 : ℚ) * r ≠ 0) hρ with
                ⟨Q, hQ⟩ | hQ
            · right; right; left
              exact ⟨Q, by rw [hQ]; rfl⟩
            · right; right; right
              refine ⟨0, ?_⟩
              have hPT : (.some (-3) 12
                  nonsingular_negThree_twelve :
                    fullTwoCurve.toAffine.Point) + T = P₂₁ := P₃_add_T
              rw [hQ, hPT]
              simp
        ·
          right; left
          exact decompose_negSeven_class hU0 hP hU
        ·
          rcases eq_or_ne U 21 with rfl | hne
          · have hV : V = 84 ∨ V = -84 := by
              norm_num at hcurve
              have : (V - 84) * (V + 84) = 0 := by nlinarith [hcurve]
              rcases mul_eq_zero.mp this with h | h
              · exact Or.inl (by linarith)
              · exact Or.inr (by linarith)
            rcases hV with rfl | rfl
            · right; right; right
              exact ⟨0, by simp [P₂₁]⟩
            · right; right; right
              refine ⟨P₂₁neg, ?_⟩
              rw [← neg_P₂₁]
              have : (.some 21 (-84)
                  nonsingular_twentyOne_negEightyFour :
                    fullTwoCurve.toAffine.Point) = -P₂₁ := by
                rw [neg_P₂₁]
                rfl
              rw [this]
              simp only [two_nsmul]
              abel
          · have hρ : U * 21 = (21 * r) ^ 2 := by
              rw [hU]
              ring
            rcases decompose_affine_rep hP
                nonsingular_twentyOne_eightyFour
                nonsingular_twentyOne_negEightyFour
                hU0 (by norm_num) hne
                (by positivity : (21 : ℚ) * r ≠ 0) hρ with
                ⟨Q, hQ⟩ | hQ
            · right; right; right
              exact ⟨Q, by rw [hQ]; rfl⟩
            · right; right; left
              refine ⟨0, ?_⟩
              have hPT : (.some 21 84
                  nonsingular_twentyOne_eightyFour :
                    fullTwoCurve.toAffine.Point) + T = P₃ := P₂₁_add_T
              rw [hQ, hPT]
              simp

abbrev doublingRange : AddSubgroup fullTwoCurve.toAffine.Point :=
  (nsmulAddMonoidHom (α := fullTwoCurve.toAffine.Point) 2).range

private def doublingRepresentative :
    Fin 4 → fullTwoCurve.toAffine.Point
  | 0 => 0
  | 1 => T
  | 2 => P₃
  | 3 => P₂₁

private lemma doubling_quotient_surjective :
    Function.Surjective
      (fun i : Fin 4 ↦
        QuotientAddGroup.mk' doublingRange
          (doublingRepresentative i)) := by
  intro c
  obtain ⟨P, rfl⟩ :=
    QuotientAddGroup.mk'_surjective doublingRange c
  rcases four_doubling_cosets P with
      ⟨Q, hQ⟩ | ⟨Q, hQ⟩ | ⟨Q, hQ⟩ | ⟨Q, hQ⟩
  · refine
      ⟨0, (QuotientAddGroup.mk'_eq_mk' doublingRange).mpr ?_⟩
    refine ⟨(2 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
    simpa [doublingRepresentative] using hQ.symm
  · refine
      ⟨1, (QuotientAddGroup.mk'_eq_mk' doublingRange).mpr ?_⟩
    refine ⟨(2 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
    simpa [doublingRepresentative] using hQ.symm
  · refine
      ⟨2, (QuotientAddGroup.mk'_eq_mk' doublingRange).mpr ?_⟩
    refine ⟨(2 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
    simpa [doublingRepresentative] using hQ.symm
  · refine
      ⟨3, (QuotientAddGroup.mk'_eq_mk' doublingRange).mpr ?_⟩
    refine ⟨(2 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
    simpa [doublingRepresentative] using hQ.symm

theorem doubling_finiteIndex : doublingRange.FiniteIndex := by
  letI : Finite (fullTwoCurve.toAffine.Point ⧸ doublingRange) :=
    Finite.of_surjective _ doubling_quotient_surjective
  exact AddSubgroup.finiteIndex_of_finite_quotient

theorem point_fg : AddGroup.FG fullTwoCurve.toAffine.Point :=
  WeierstrassCurve.Affine.fg_point_of_finiteIndex_two fullTwoCurve
    doubling_finiteIndex

theorem doubling_index_le_four : doublingRange.index ≤ 4 := by
  rw [AddSubgroup.index_eq_card]
  exact
    (Nat.card_le_card_of_surjective _
      doubling_quotient_surjective).trans_eq (by simp)

private lemma double_T : (2 : ℕ) • T = 0 := by
  simp only [two_nsmul]
  rw [T]
  apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
  norm_num [WeierstrassCurve.Affine.negY, fullTwoCurve]

private lemma double_T₉ : (2 : ℕ) • T₉ = 0 := by
  simp only [two_nsmul]
  rw [T₉]
  apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
  norm_num [WeierstrassCurve.Affine.negY, fullTwoCurve]

private lemma double_T₇ : (2 : ℕ) • T₇ = 0 := by
  simp only [two_nsmul]
  rw [T₇]
  apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
  norm_num [WeierstrassCurve.Affine.negY, fullTwoCurve]

private def fourToTwoTorsion :
    Fin 4 → {P : fullTwoCurve.toAffine.Point // (2 : ℕ) • P = 0}
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨T, double_T⟩
  | 2 => ⟨T₉, double_T₉⟩
  | 3 => ⟨T₇, double_T₇⟩

private lemma fourToTwoTorsion_injective :
    Function.Injective fourToTwoTorsion := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [fourToTwoTorsion, T, T₉, T₇] at hij ⊢
  all_goals norm_num at hij

private lemma fourToTwoTorsion_surjective :
    Function.Surjective fourToTwoTorsion := by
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
        norm_num [WeierstrassCurve.Affine.negY, fullTwoCurve] at hself
        linarith
      have hcurve := fullTwoCurve_equation_of_nonsingular hP
      rw [hV] at hcurve
      norm_num at hcurve
      have hU : U = 0 ∨ U = 9 ∨ U = -7 := by
        rcases hcurve with h | h
        · exact Or.inl h
        · have hfac : (U - 9) * (U + 7) = 0 := by
            linear_combination h
          rcases mul_eq_zero.mp hfac with h' | h'
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (by linarith))
      subst hV
      rcases hU with rfl | rfl | rfl
      · exact ⟨1, by apply Subtype.ext; rfl⟩
      · exact ⟨2, by apply Subtype.ext; rfl⟩
      · exact ⟨3, by apply Subtype.ext; rfl⟩

theorem two_torsion_card_eq_four :
    Nat.card
      {P : fullTwoCurve.toAffine.Point // (2 : ℕ) • P = 0} = 4 := by
  letI : Finite
      {P : fullTwoCurve.toAffine.Point // (2 : ℕ) • P = 0} :=
    MazurTorsion.finite_two_torsion fullTwoCurve
  simpa using
    (Nat.card_congr
      (Equiv.ofBijective fourToTwoTorsion
        ⟨fourToTwoTorsion_injective,
          fourToTwoTorsion_surjective⟩)).symm

theorem point_rank_zero :
    Module.finrank ℤ fullTwoCurve.toAffine.Point = 0 := by
  letI : AddGroup.FG fullTwoCurve.toAffine.Point := point_fg
  have hker :
      Nat.card
          (nsmulAddMonoidHom
            (α := fullTwoCurve.toAffine.Point) 2).ker = 4 := by
    change Nat.card
      {P : fullTwoCurve.toAffine.Point // (2 : ℕ) • P = 0} = 4
    exact two_torsion_card_eq_four
  have hformula :=
    AddSubgroup.index_range_nsmul_of_fg fullTwoCurve.toAffine.Point
      (by norm_num : (2 : ℕ) ≠ 0)
  rw [hker] at hformula
  have hpow :
      2 ^ Module.finrank ℤ fullTwoCurve.toAffine.Point ≤ 1 := by
    have hindex := doubling_index_le_four
    change
      (nsmulAddMonoidHom
        (α := fullTwoCurve.toAffine.Point) 2).range.index ≤ 4
      at hindex
    omega
  have hpowequal :
      2 ^ Module.finrank ℤ fullTwoCurve.toAffine.Point = 1 :=
    le_antisymm hpow
      (Nat.one_le_pow _ _ (by norm_num))
  simpa using hpowequal

theorem point_finite : Finite fullTwoCurve.toAffine.Point := by
  letI : AddGroup.FG fullTwoCurve.toAffine.Point := point_fg
  letI : Module.Finite ℤ fullTwoCurve.toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr point_fg
  have hmoduleTorsion :
      Module.IsTorsion ℤ fullTwoCurve.toAffine.Point :=
    (Module.finrank_eq_zero_iff_isTorsion (R := ℤ)).mp
      point_rank_zero
  exact AddCommGroup.finite_of_fg_torsion fullTwoCurve.toAffine.Point
    (AddMonoid.isTorsion_iff_isTorsion_int.mpr hmoduleTorsion)

def eightVisiblePoints : Fin 8 → fullTwoCurve.toAffine.Point
  | 0 => 0
  | 1 => T
  | 2 => T₉
  | 3 => T₇
  | 4 => P₃
  | 5 => P₃neg
  | 6 => P₂₁
  | 7 => P₂₁neg

theorem eightVisiblePoints_injective :
    Function.Injective eightVisiblePoints := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [eightVisiblePoints, T, T₉, T₇, P₃, P₃neg,
      P₂₁, P₂₁neg] at hij ⊢
  all_goals norm_num at hij

end MazurTorsion.XZeroTwentyOne
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.XZeroTwentyOneRankZero === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.TateNormalForm === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def tateNormalCurve (b c : ℚ) : WeierstrassCurve ℚ :=
  ⟨1 - c, -b, -b, 0, 0⟩

@[simp] lemma tateNormalCurve_a₁ (b c : ℚ) : (tateNormalCurve b c).a₁ = 1 - c := rfl
@[simp] lemma tateNormalCurve_a₂ (b c : ℚ) : (tateNormalCurve b c).a₂ = -b := rfl
@[simp] lemma tateNormalCurve_a₃ (b c : ℚ) : (tateNormalCurve b c).a₃ = -b := rfl
@[simp] lemma tateNormalCurve_a₄ (b c : ℚ) : (tateNormalCurve b c).a₄ = 0 := rfl
@[simp] lemma tateNormalCurve_a₆ (b c : ℚ) : (tateNormalCurve b c).a₆ = 0 := rfl

def pointTateBeta (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  W.a₃ + x * W.a₁ + 2 * y

def pointTateLambda (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  (W.a₄ + 2 * x * W.a₂ - y * W.a₁ + 3 * x ^ 2) /
    pointTateBeta W x y

def pointTateAlpha (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  W.a₂ - W.a₁ * pointTateLambda W x y + 3 * x -
    pointTateLambda W x y ^ 2

def pointTateB (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  -pointTateAlpha W x y ^ 3 / pointTateBeta W x y ^ 2

def pointTateC (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  (pointTateBeta W x y - pointTateAlpha W x y *
      (W.a₁ + 2 * pointTateLambda W x y)) /
    pointTateBeta W x y

def pointTateParameter (W : WeierstrassCurve ℚ) (x y : ℚ) : ℚ :=
  -pointTateAlpha W x y ^ 3 /
    (pointTateBeta W x y *
      (pointTateBeta W x y - pointTateAlpha W x y *
        (W.a₁ + 2 * pointTateLambda W x y)))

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

end MazurTorsion.Kubert

namespace MazurTorsion.ExceptionalTwoTen

export MazurTorsion.Kubert
  (tateNormalCurve three_nsmul_origin_eq_zero exists_tateNormalCurve_scaled
    two_mul_origin_coordinates three_mul_origin_coordinates
    two_nsmul_origin_coordinates three_nsmul_origin_coordinates
    four_mul_origin_coordinates)

end MazurTorsion.ExceptionalTwoTen
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.TateNormalForm === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D66 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenUnitSquareclasses.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open NumberField NumberField.InfinitePlace

namespace MazurTorsion.XOneEighteenDescent

noncomputable section

variable (L : Type*) [Field L] [NumberField L]

private theorem unitRank_eq_five
    (hdegree : Module.finrank ℚ L = 9)
    (hreal : nrRealPlaces L = 3) :
    NumberField.Units.rank L = 5 := by
  have hsignature := card_add_two_mul_card_eq_rank L
  have hcomplex : nrComplexPlaces L = 3 := by
    rw [hdegree, hreal] at hsignature
    omega
  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
    hreal, hcomplex]

private theorem unitTorsionOrder_eq_two
    (hdegree : Module.finrank ℚ L = 9) :
    NumberField.Units.torsionOrder L = 2 := by
  apply NumberField.Units.torsionOrder_eq_two_of_odd_finrank
  rw [hdegree]
  norm_num

private theorem natCard_ker_two_units_eq_two
    (hdegree : Module.finrank ℚ L = 9) :
    Nat.card
        (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker = 2 := by
  have htorsion : NumberField.Units.torsionOrder L = 2 :=
    unitTorsionOrder_eq_two L hdegree
  have hker :
      (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker =
        (NumberField.Units.torsion L).toAddSubgroup := by
    ext x
    change x.toMul ^ 2 = 1 ↔ x.toMul ∈ NumberField.Units.torsion L
    rw [← NumberField.Units.rootsOfUnity_eq_torsion]
    simp [htorsion]
  rw [hker]
  change Nat.card (NumberField.Units.torsion L) = 2
  exact htorsion

theorem natCard_unitsModSq_of_degree_nine_of_nrRealPlaces_eq_three
    (hdegree : Module.finrank ℚ L = 9)
    (hreal : nrRealPlaces L = 3) :
    Nat.card (Units.modPow (𝓞 L) 2) = 64 := by
  have hrank : NumberField.Units.rank L = 5 :=
    unitRank_eq_five L hdegree hreal
  letI : Group.FG (𝓞 L)ˣ :=
    Group.fg_iff_monoid_fg.mpr inferInstance
  have hindex := AddSubgroup.index_range_nsmul_of_fg
    (Additive (𝓞 L)ˣ) (by norm_num : (2 : ℕ) ≠ 0)
  rw [NumberField.Units.finrank_eq, hrank,
    natCard_ker_two_units_eq_two L hdegree] at hindex
  change
    (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).range.index = 64
  norm_num at hindex ⊢
  exact hindex

private theorem unitRank_eq_two
    (hdegree : Module.finrank ℚ L = 3)
    (hreal : nrRealPlaces L = 3) :
    NumberField.Units.rank L = 2 := by
  have hsignature := card_add_two_mul_card_eq_rank L
  have hcomplex : nrComplexPlaces L = 0 := by
    rw [hdegree, hreal] at hsignature
    omega
  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
    hreal, hcomplex]

private theorem unitTorsionOrder_eq_two_of_degree_three
    (hdegree : Module.finrank ℚ L = 3) :
    NumberField.Units.torsionOrder L = 2 := by
  apply NumberField.Units.torsionOrder_eq_two_of_odd_finrank
  rw [hdegree]
  norm_num

private theorem natCard_ker_two_units_eq_two_of_degree_three
    (hdegree : Module.finrank ℚ L = 3) :
    Nat.card
        (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker = 2 := by
  have htorsion : NumberField.Units.torsionOrder L = 2 :=
    unitTorsionOrder_eq_two_of_degree_three L hdegree
  have hker :
      (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker =
        (NumberField.Units.torsion L).toAddSubgroup := by
    ext x
    change x.toMul ^ 2 = 1 ↔ x.toMul ∈ NumberField.Units.torsion L
    rw [← NumberField.Units.rootsOfUnity_eq_torsion]
    simp [htorsion]
  rw [hker]
  change Nat.card (NumberField.Units.torsion L) = 2
  exact htorsion

theorem natCard_unitsModSq_of_degree_three_of_nrRealPlaces_eq_three
    (hdegree : Module.finrank ℚ L = 3)
    (hreal : nrRealPlaces L = 3) :
    Nat.card (Units.modPow (𝓞 L) 2) = 8 := by
  have hrank : NumberField.Units.rank L = 2 :=
    unitRank_eq_two L hdegree hreal
  letI : Group.FG (𝓞 L)ˣ :=
    Group.fg_iff_monoid_fg.mpr inferInstance
  have hindex := AddSubgroup.index_range_nsmul_of_fg
    (Additive (𝓞 L)ˣ) (by norm_num : (2 : ℕ) ≠ 0)
  rw [NumberField.Units.finrank_eq, hrank,
    natCard_ker_two_units_eq_two_of_degree_three L hdegree] at hindex
  change
    (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).range.index = 8
  norm_num at hindex ⊢
  exact hindex

end

end MazurTorsion.XOneEighteenDescent
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D66 === -/
