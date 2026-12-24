import Mathlib

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

-- Adapted from Vasily Ilin, https://github.com/Vilin97/MazurTheorem/tree/9327963d4e
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Combined NumberTheory/QuarticDifferenceDescent and the arithmetic section of
-- Kubert/OrderSixteenReduction; omitted elliptic curve parts and added the locus theorem.


/-!
# Fermat's quartic-difference descent

This file proves that a nonzero square cannot be the difference of two nonzero
fourth powers:

`x ^ 4 - y ^ 4 ≠ z ^ 2` when `x`, `y`, and `z` are all nonzero integers.

The hypothesis on `z` is essential: when `z = 0`, the choices `x = y ≠ 0`
give a degenerate family of solutions.

The proof is the classical infinite descent.  A least solution is primitive.
The equation makes `(y², z, x²)` a primitive Pythagorean triple.  When `y` is
odd, its parametrization immediately produces a smaller quartic-difference
solution.  When `y` is even, parametrizing twice and extracting squares from
coprime products produces the smaller solution.
-/


namespace MazurTorsion.QuarticDifference

/-- A nondegenerate integral solution of `x⁴ - y⁴ = z²`. -/
private def IsSolution (x y z : ℤ) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 4 - y ^ 4 = z ^ 2

private theorem IsSolution.mul {x y z k : ℤ} (hk : k ≠ 0) :
    IsSolution x y z ↔ IsSolution (k * x) (k * y) (k ^ 2 * z) := by
  unfold IsSolution
  constructor
  · rintro ⟨hx, hy, hz, h⟩
    refine ⟨mul_ne_zero hk hx, mul_ne_zero hk hy, mul_ne_zero (pow_ne_zero 2 hk) hz, ?_⟩
    linear_combination k ^ 4 * h
  · rintro ⟨hx, hy, hz, h⟩
    refine ⟨right_ne_zero_of_mul hx, right_ne_zero_of_mul hy,
      right_ne_zero_of_mul hz, ?_⟩
    apply (mul_left_inj' (pow_ne_zero 4 hk)).mp
    linear_combination h

/-- A solution is minimal when the square of the absolute value of its first
coordinate is least among all nondegenerate solutions. -/
private def IsMinimal (x y z : ℤ) : Prop :=
  IsSolution x y z ∧
    ∀ x' y' z' : ℤ, IsSolution x' y' z' →
      Int.natAbs (x ^ 2) ≤ Int.natAbs (x' ^ 2)

private theorem exists_minimal {x y z : ℤ} (h : IsSolution x y z) :
    ∃ x₀ y₀ z₀ : ℤ, IsMinimal x₀ y₀ z₀ := by
  classical
  let S : Set ℕ :=
    {n | ∃ s : ℤ × ℤ × ℤ, IsSolution s.1 s.2.1 s.2.2 ∧
      n = Int.natAbs (s.1 ^ 2)}
  have hS : S.Nonempty := by
    refine ⟨Int.natAbs (x ^ 2), ?_⟩
    exact ⟨(x, y, z), h, rfl⟩
  let m := Nat.find hS
  obtain ⟨s, hs, hm⟩ := Nat.find_spec hS
  refine ⟨s.1, s.2.1, s.2.2, hs, ?_⟩
  intro x' y' z' h'
  rw [← hm]
  apply Nat.find_min'
  exact ⟨(x', y', z'), h', rfl⟩

private theorem coprime_of_minimal {x y z : ℤ} (h : IsMinimal x y z) :
    IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hxy
  obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hxy
  obtain ⟨x₁, hx₁⟩ := Int.natCast_dvd.mpr hpx
  obtain ⟨y₁, hy₁⟩ := Int.natCast_dvd.mpr hpy
  have hpz : (p : ℤ) ^ 2 ∣ z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← h.1.2.2.2]
    refine ⟨x₁ ^ 4 - y₁ ^ 4, ?_⟩
    rw [hx₁, hy₁]
    ring
  obtain ⟨z₁, hz₁⟩ := hpz
  have h₁ : IsSolution x₁ y₁ z₁ := by
    apply (IsSolution.mul (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    simpa only [hx₁, hy₁, hz₁]
      using h.1
  have hle := h.2 x₁ y₁ z₁ h₁
  have hlt : Int.natAbs (x₁ ^ 2) < Int.natAbs (x ^ 2) := by
    rw [hx₁, show ((p : ℤ) * x₁) ^ 2 = (p : ℤ) ^ 2 * x₁ ^ 2 by ring,
      Int.natAbs_mul, lt_mul_iff_one_lt_left, Int.natAbs_pow,
      Int.natAbs_natCast]
    · exact Nat.one_lt_pow two_ne_zero hp.one_lt
    · exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (pow_ne_zero 2 h₁.1))
  omega

private theorem square_and_third_coprime
    {x y z : ℤ} (hcop : IsCoprime x y)
    (hcurve : x ^ 4 - y ^ 4 = z ^ 2) :
    IsCoprime (y ^ 2) z := by
  rw [Int.isCoprime_iff_gcd_eq_one] at hcop ⊢
  by_contra hnot
  obtain ⟨p, hp, hpy, hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  rw [← Int.natCast_dvd] at hpy hpz
  have hpxpow : (p : ℤ) ∣ x ^ 4 := by
    have hrewrite : x ^ 4 = y ^ 4 + z ^ 2 := by
      linear_combination hcurve
    rw [hrewrite]
    exact dvd_add (by
      rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring]
      exact hpy.mul_right _) (by
      rw [show z ^ 2 = z * z by ring]
      exact hpz.mul_right _)
  have hpx : p ∣ Int.natAbs x :=
    Int.Prime.dvd_pow hp hpxpow
  have hpy' : p ∣ Int.natAbs y :=
    Int.Prime.dvd_pow hp hpy
  apply hp.not_dvd_one
  rw [← hcop]
  exact Nat.dvd_gcd hpx hpy'

private theorem square_measure_lt_of_sq_add_sq
    {a b x : ℤ} (hb : b ≠ 0) (h : x ^ 2 = a ^ 2 + b ^ 2) :
    Int.natAbs (a ^ 2) < Int.natAbs (x ^ 2) := by
  apply Int.ofNat_lt.mp
  rw [Int.natAbs_of_nonneg (sq_nonneg a),
    Int.natAbs_of_nonneg (sq_nonneg x), h]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero hb)

private theorem positive_coprime_factors_of_square
    {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hcop : IsCoprime a b)
    (hmul : a * b = c ^ 2) :
    ∃ r s : ℤ, a = r ^ 2 ∧ b = s ^ 2 ∧ r ≠ 0 ∧ s ≠ 0 := by
  obtain ⟨r, hr⟩ := Int.sq_of_isCoprime hcop hmul
  have hr' : a = r ^ 2 := Or.resolve_right hr (by
    intro hneg
    have := sq_nonneg r
    nlinarith)
  have hmul' : b * a = c ^ 2 := by simpa only [mul_comm] using hmul
  obtain ⟨s, hs⟩ := Int.sq_of_isCoprime hcop.symm hmul'
  have hs' : b = s ^ 2 := Or.resolve_right hs (by
    intro hneg
    have := sq_nonneg s
    nlinarith)
  exact ⟨r, s, hr', hs',
    fun hr0 ↦ by rw [hr0, zero_pow two_ne_zero] at hr'; omega,
    fun hs0 ↦ by rw [hs0, zero_pow two_ne_zero] at hs'; omega⟩

private theorem even_factor_of_twice_product_square
    {a b q : ℤ} (ha : 0 < a) (hb : 0 < b) (hcop : IsCoprime a b)
    (haeven : a % 2 = 0) (hsq : q ^ 2 = 2 * a * b) :
    ∃ r s : ℤ, a = 2 * r ^ 2 ∧ b = s ^ 2 ∧ r ≠ 0 ∧ s ≠ 0 := by
  have htwoa : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero haeven
  obtain ⟨a', ha'⟩ := htwoa
  have htwoq : (2 : ℤ) ∣ q := by
    apply Int.Prime.dvd_pow' Nat.prime_two
    rw [hsq]
    exact ⟨a * b, by ring⟩
  obtain ⟨q', hq'⟩ := htwoq
  have hcop' : IsCoprime a' b := by
    rw [ha'] at hcop
    exact hcop.of_mul_left_right
  have ha'pos : 0 < a' := by nlinarith
  have hsq' : a' * b = q' ^ 2 := by
    rw [hq', ha'] at hsq
    nlinarith
  obtain ⟨r, s, hr, hs, hr0, hs0⟩ :=
    positive_coprime_factors_of_square ha'pos hb hcop' hsq'
  exact ⟨r, s, by rw [ha', hr], hs, hr0, hs0⟩

private theorem descend_from_even_parameter
    {x evenParam oddParam r s : ℤ}
    (hx : x ≠ 0) (hcop : IsCoprime oddParam evenParam)
    (hoddParity : oddParam % 2 = 1)
    (heven : evenParam = 2 * r ^ 2) (hodd : oddParam = s ^ 2)
    (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (hxsum : x ^ 2 = evenParam ^ 2 + oddParam ^ 2) :
    ∃ x' y' z' : ℤ, IsSolution x' y' z' ∧
      Int.natAbs (x' ^ 2) < Int.natAbs (x ^ 2) := by
  have ht : PythagoreanTriple oddParam evenParam |x| := by
    unfold PythagoreanTriple
    rw [show oddParam * oddParam = oddParam ^ 2 by ring,
      show evenParam * evenParam = evenParam ^ 2 by ring,
      show |x| * |x| = x ^ 2 by rw [← sq, sq_abs]]
    rw [add_comm, ← hxsum]
  have hcopGcd : Int.gcd oddParam evenParam = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp hcop
  obtain ⟨u, v, hodduv, hevenuv, hxuv, huvcop, _, hunonneg⟩ :=
    ht.coprime_classification' hcopGcd hoddParity (abs_pos.mpr hx)
  have huv : u * v = r ^ 2 := by
    rw [heven] at hevenuv
    nlinarith
  have huvpos : 0 < u * v := by
    rw [huv]
    exact sq_pos_of_ne_zero hr0
  have hvpos : 0 < v :=
    pos_of_mul_pos_right huvpos hunonneg
  have hupos : 0 < u :=
    pos_of_mul_pos_left huvpos (le_of_lt hvpos)
  obtain ⟨a, b, hua, hvb, ha0, hb0⟩ :=
    positive_coprime_factors_of_square hupos hvpos
      (Int.isCoprime_iff_gcd_eq_one.mpr huvcop) huv
  have hnew : IsSolution a b s := by
    refine ⟨ha0, hb0, hs0, ?_⟩
    calc
      a ^ 4 - b ^ 4 = u ^ 2 - v ^ 2 := by rw [hua, hvb]; ring
      _ = oddParam := hodduv.symm
      _ = s ^ 2 := hodd
  have hux : u < x ^ 2 := by
    have huabs : u < |x| := by
      rw [hxuv]
      exact lt_of_le_of_lt (Int.le_self_sq u)
        (lt_add_of_pos_right _ (sq_pos_of_ne_zero (ne_of_gt hvpos)))
    have habsx : |x| ≤ x ^ 2 := by
      simpa only [Int.natCast_natAbs] using Int.natAbs_le_self_sq x
    exact huabs.trans_le habsx
  have hmeasure : Int.natAbs (a ^ 2) < Int.natAbs (x ^ 2) := by
    apply Int.ofNat_lt.mp
    rw [Int.natAbs_of_nonneg (sq_nonneg a),
      Int.natAbs_of_nonneg (sq_nonneg x), ← hua]
    exact hux
  exact ⟨a, b, s, hnew, hmeasure⟩

private theorem descend_of_odd
    {x y z : ℤ} (h : IsSolution x y z) (hcop : IsCoprime x y)
    (hyodd : y % 2 = 1) :
    ∃ x' y' z' : ℤ, IsSolution x' y' z' ∧
      Int.natAbs (x' ^ 2) < Int.natAbs (x ^ 2) := by
  have ht : PythagoreanTriple (y ^ 2) z (x ^ 2) := by
    unfold PythagoreanTriple
    rw [show y ^ 2 * y ^ 2 = y ^ 4 by ring,
      show z * z = z ^ 2 by ring, show x ^ 2 * x ^ 2 = x ^ 4 by ring]
    linear_combination -h.2.2.2
  have hlegs : Int.gcd (y ^ 2) z = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp
      (square_and_third_coprime hcop h.2.2.2)
  have hypar : y ^ 2 % 2 = 1 := by
    rw [sq, Int.mul_emod, hyodd]
    decide
  obtain ⟨m, n, hymn, hzmn, hxmn, hmncop, _, hmnonneg⟩ :=
    ht.coprime_classification' hlegs hypar (sq_pos_of_ne_zero h.1)
  have hm0 : m ≠ 0 := by
    intro hm
    apply h.2.2.1
    rw [hzmn, hm]
    ring
  have hn0 : n ≠ 0 := by
    intro hn
    apply h.2.2.1
    rw [hzmn, hn]
    ring
  have hnew : IsSolution m n (x * y) := by
    refine ⟨hm0, hn0, mul_ne_zero h.1 h.2.1, ?_⟩
    calc
      m ^ 4 - n ^ 4 = (m ^ 2 - n ^ 2) * (m ^ 2 + n ^ 2) := by ring
      _ = y ^ 2 * x ^ 2 := by rw [← hymn, ← hxmn]
      _ = (x * y) ^ 2 := by ring
  exact ⟨m, n, x * y, hnew,
    square_measure_lt_of_sq_add_sq hn0 hxmn⟩

private theorem descend_of_even
    {x y z : ℤ} (h : IsSolution x y z) (hcop : IsCoprime x y)
    (hyeven : y % 2 = 0) :
    ∃ x' y' z' : ℤ, IsSolution x' y' z' ∧
      Int.natAbs (x' ^ 2) < Int.natAbs (x ^ 2) := by
  have ht : PythagoreanTriple (y ^ 2) z (x ^ 2) := by
    unfold PythagoreanTriple
    rw [show y ^ 2 * y ^ 2 = y ^ 4 by ring,
      show z * z = z ^ 2 by ring, show x ^ 2 * x ^ 2 = x ^ 4 by ring]
    linear_combination -h.2.2.2
  have hlegs : Int.gcd (y ^ 2) z = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp
      (square_and_third_coprime hcop h.2.2.2)
  have hypar : y ^ 2 % 2 = 0 := by
    rw [sq, Int.mul_emod, hyeven]
    decide
  have hzodd : z % 2 = 1 := by
    rcases ht.even_odd_of_coprime hlegs with hpar | hpar
    · exact hpar.2
    · rw [hypar] at hpar
      exact (zero_ne_one hpar.1).elim
  have hlegs' : Int.gcd z (y ^ 2) = 1 := by
    rw [Int.gcd_comm]
    exact hlegs
  obtain ⟨m, n, hzmn, hymn, hxmn, hmncop, hmnpar, hmnonneg⟩ :=
    ht.symm.coprime_classification' hlegs' hzodd (sq_pos_of_ne_zero h.1)
  have hm0 : m ≠ 0 := by
    intro hm
    apply h.2.1
    apply sq_eq_zero_iff.mp
    rw [hymn, hm]
    ring
  have hmpos : 0 < m :=
    lt_of_le_of_ne hmnonneg (Ne.symm hm0)
  have hmnpos : 0 < m * n := by
    have hypos : 0 < y ^ 2 := sq_pos_of_ne_zero h.2.1
    nlinarith [hymn]
  have hnpos : 0 < n :=
    pos_of_mul_pos_right hmnpos hmnonneg
  have hmncop' : IsCoprime m n :=
    Int.isCoprime_iff_gcd_eq_one.mpr hmncop
  rcases hmnpar with hpar | hpar
  · obtain ⟨r, s, hm, hn, hr0, hs0⟩ :=
      even_factor_of_twice_product_square hmpos hnpos hmncop'
        hpar.1 hymn
    exact descend_from_even_parameter h.1 hmncop'.symm hpar.2
      hm hn hr0 hs0 hxmn
  · have hymn' : y ^ 2 = 2 * n * m := by
      simpa only [mul_comm, mul_left_comm] using hymn
    obtain ⟨r, s, hn, hm, hr0, hs0⟩ :=
      even_factor_of_twice_product_square hnpos hmpos hmncop'.symm
        hpar.2 hymn'
    have hxmn' : x ^ 2 = n ^ 2 + m ^ 2 := by
      simpa only [add_comm] using hxmn
    exact descend_from_even_parameter h.1 hmncop' hpar.1
      hn hm hr0 hs0 hxmn'

/--
Fermat's quartic-difference theorem: a nonzero square is not the difference
of two nonzero fourth powers.

The assumption `hz` is necessary.  Without it, `x = y ≠ 0` gives the
degenerate identity `x⁴ - y⁴ = 0²`.
-/
theorem sq_ne_quartic_sub_quartic
    {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro hcurve
  obtain ⟨x₀, y₀, z₀, hmin⟩ :=
    exists_minimal (show IsSolution x y z from ⟨hx, hy, hz, hcurve⟩)
  have hcop : IsCoprime x₀ y₀ :=
    coprime_of_minimal hmin
  obtain hyeven | hyodd := Int.emod_two_eq_zero_or_one y₀
  · obtain ⟨x', y', z', hnew, hlt⟩ :=
      descend_of_even hmin.1 hcop hyeven
    exact (not_lt_of_ge (hmin.2 x' y' z' hnew)) hlt
  · obtain ⟨x', y', z', hnew, hlt⟩ :=
      descend_of_odd hmin.1 hcop hyodd
    exact (not_lt_of_ge (hmin.2 x' y' z' hnew)) hlt

end MazurTorsion.QuarticDifference

namespace MazurTorsion.Kubert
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

/-- Clearing denominators on the `X₁(16)` sextic gives the integral
three-factor certificate used by both parity branches. -/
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

/-- The noncuspidal part of the rational `X₁(16)` sextic has no points.

The excluded equality `u² = 1` is exactly the degenerate numerator factor.
It is the nondegeneracy condition supplied by the order-eight and order-four
members of the duplication chain. -/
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

end MazurTorsion.Kubert


theorem Conjectures.CenterManuscripts.MazurSixteenRationalLocus : (by
  classical
  exact ∀ x y : ℚ, y^2 = (x^2-1)*(x^2+1)*(x^2+2*x-1) → x = 0 ∨ x^2 = 1) := by
  intro x y h
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr (Classical.byContradiction fun hn =>
      MazurTorsion.Kubert.no_nondegenerate_sextic_solution hx hn h)
