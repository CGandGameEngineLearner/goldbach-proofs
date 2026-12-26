/-
Copyright (c) 2026 BJ6123EVCA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# `L-goldbach-ant-qneg7-quadrant-binary-conjecture` — machine-checked reduction interface

This file collects the reduction chain proved in a study of the frozen statement
`Conjectures.Goldbach.AntQneg7QuadrantBinaryConjecture` (the first-quadrant binary Goldbach
statement for `ℤ[(1+√−7)/2]`, `ω² = ω − 2`, `N(x + yω) = x² + xy + 2y²`).

Main results:

* `Qneg7Split.task_iff_all_slices` — the frozen statement is equivalent to the family of
  one-variable slices `QuadSlice a` (`a` even, `a ≥ 2`);
* `Qneg7PairHyp.task_of_all_pairHyp` — the arithmetic hypothesis `QuadPairHyp a` together with
  the dictionary `N prime ⟹ Prime` implies the frozen statement;
* `Qneg7Dict.dictionary` and `Qneg7Dict.prime_of_norm_prime` — the dictionary is *proved*
  (via the maximal ideal `(p)` of index `N p`), without a UFD instance;
* `Qneg7Dict.task_iff_all_pairHyp` — the frozen statement is **equivalent** to
  `∀ a, a % 2 = 0 → 2 ≤ a → QuadPairHyp a` (pure arithmetic);
* `Qneg7C1.task_implies_C1` — any proof of the frozen statement yields infinitely many prime
  values of `2y² + y + 1` (Schinzel/Bunyakovsky-type C1), so there is no elementary bypass;
* `Qneg7PairHypHard.quadPairHyp_unbounded_prime_values` — hardness of `QuadPairHyp`.

Only `import Mathlib` is used; everything is self-contained.
-/
import Mathlib

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.tacticAnalysis.introMerge false
set_option linter.deprecated false

-- ====================================================================================================
-- from S13_QNEG7_PARITY.lean
-- ====================================================================================================

/-!
# S13: parity of primes in the positive quadrant of Z[(1+sqrt(-7))/2]

Local, self-contained copy of the already-verified dependency module
Conjectures.Goldbach.AntQneg7OddPrimeSumInTwoOk
(source: origin/main:lean/Conjectures/Goldbach/AntQneg7OddPrimeSumInTwoOk.lean).
Reproduced here because the site's verified .olean cache is unavailable in this checkout, so
that the parity half of L-goldbach-ant-qneg7-quadrant-binary-conjecture (quadrant prime =>
odd re, even im, hence the exact necessary cone a even >= 2, b even >= 4) stays locally
checkable against import Mathlib alone.

Content (unchanged): ring homomorphisms phi1 (re mod 2) and phi2 (re + im mod 2), divisibility by
the norm-2 elements omega and 1 - omega, and the conclusion that a prime of norm > 2 has odd real
part and even omega-coordinate.
-/

private def phi1 : QuadraticAlgebra ℤ (-2) 1 →+* ZMod 2 where
  toFun z := (z.re : ZMod 2)
  map_one' := by change ((1 : ℤ) : ZMod 2) = 1; simp
  map_mul' a b := by
    rw [QuadraticAlgebra.re_mul]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  map_zero' := by change ((0 : ℤ) : ZMod 2) = 0; simp
  map_add' a b := by
    rw [QuadraticAlgebra.re_add]
    simp

private def phi2 : QuadraticAlgebra ℤ (-2) 1 →+* ZMod 2 where
  toFun z := ((z.re + z.im : ℤ) : ZMod 2)
  map_one' := by change ((1 + 0 : ℤ) : ZMod 2) = 1; simp
  map_mul' a b := by
    rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    have hEq : a.re * b.re + -2 * a.im * b.im + (a.re * b.im + a.im * b.re + 1 * a.im * b.im) =
        (a.re + a.im) * (b.re + b.im) + 2 * -(a.im * b.im) := by ring
    rw [hEq]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  map_zero' := by change ((0 + 0 : ℤ) : ZMod 2) = 0; simp
  map_add' a b := by
    rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring

private lemma dvd_pi1_of_phi1_eq_zero {z : QuadraticAlgebra ℤ (-2) 1} (hz : phi1 z = 0) :
    (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z := by
  have hdvd2 : (2 : ℤ) ∣ z.re := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 2).mp hz
  rcases hdvd2 with ⟨k, hk⟩
  refine ⟨⟨z.im + k, -k⟩, ?_⟩
  ext
  · rw [QuadraticAlgebra.re_mul]; simp; linarith
  · rw [QuadraticAlgebra.im_mul]; simp

private lemma dvd_pi2_of_phi2_eq_zero {z : QuadraticAlgebra ℤ (-2) 1} (hz : phi2 z = 0) :
    (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z := by
  have hdvd2 : (2 : ℤ) ∣ z.re + z.im := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re + z.im) 2).mp hz
  rcases hdvd2 with ⟨k, hk⟩
  refine ⟨⟨-z.im, k⟩, ?_⟩
  ext
  · rw [QuadraticAlgebra.re_mul]; simp; linarith
  · rw [QuadraticAlgebra.im_mul]; simp

private lemma not_dvd_prime_of_norm_two {p π : QuadraticAlgebra ℤ (-2) 1}
    (hp : Prime p) (hnorm : 2 < QuadraticAlgebra.norm p)
    (hπ : QuadraticAlgebra.norm π = 2) (hdvd : π ∣ p) : False := by
  rcases hdvd with ⟨w, hw⟩
  have hpdvd : p ∣ π * w := ⟨1, by rw [mul_one, hw]⟩
  rcases hp.dvd_or_dvd hpdvd with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hn : QuadraticAlgebra.norm π = QuadraticAlgebra.norm p * QuadraticAlgebra.norm t := by
      rw [ht, map_mul]
    rw [hπ] at hn
    have hcases : QuadraticAlgebra.norm t ≤ -1 ∨ QuadraticAlgebra.norm t = 0 ∨
        QuadraticAlgebra.norm t ≥ 1 := by omega
    rcases hcases with h1 | h1 | h1 <;> nlinarith
  · have hn := congrArg QuadraticAlgebra.norm hw
    rw [ht, map_mul, map_mul, hπ] at hn
    have hmul : 2 * QuadraticAlgebra.norm t = 1 := by nlinarith
    omega

lemma norm_gt_two_mod_two {p : QuadraticAlgebra ℤ (-2) 1}
    (hp : Prime p) (hnorm : 2 < QuadraticAlgebra.norm p) :
    p.re % 2 = 1 ∧ p.im % 2 = 0 := by
  have hphi1 : phi1 p ≠ 0 := by
    intro h0
    exact not_dvd_prime_of_norm_two hp hnorm
      (by rw [QuadraticAlgebra.norm_def]; norm_num) (dvd_pi1_of_phi1_eq_zero h0)
  have hphi2 : phi2 p ≠ 0 := by
    intro h0
    exact not_dvd_prime_of_norm_two hp hnorm
      (by rw [QuadraticAlgebra.norm_def]; norm_num) (dvd_pi2_of_phi2_eq_zero h0)
  have hre : p.re % 2 = 1 := by
    have hndvd : ¬ ((2 : ℤ) ∣ p.re) := fun h =>
      hphi1 ((ZMod.intCast_zmod_eq_zero_iff_dvd p.re 2).mpr h)
    omega
  have hsum : (p.re + p.im) % 2 = 1 := by
    have hndvd : ¬ ((2 : ℤ) ∣ p.re + p.im) := fun h =>
      hphi2 ((ZMod.intCast_zmod_eq_zero_iff_dvd (p.re + p.im) 2).mpr h)
    omega
  exact ⟨hre, by omega⟩

theorem Conjectures.Goldbach.AntQneg7OddPrimeSumInTwoOk : (by
  classical
  exact ∀ p q : QuadraticAlgebra ℤ (-2) 1,
    Prime p → Prime q →
    2 < QuadraticAlgebra.norm p → 2 < QuadraticAlgebra.norm q →
    (p + q).re % 2 = 0 ∧ (p + q).im % 2 = 0) := by
  intro p q hp hq hnp hnq
  obtain ⟨hpre, hpim⟩ := norm_gt_two_mod_two hp hnp
  obtain ⟨hqre, hqim⟩ := norm_gt_two_mod_two hq hnq
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  omega

-- ====================================================================================================
-- from S25_QNEG7_CONE.lean
-- ====================================================================================================

namespace Qneg7Cone

/-!
# S25: the necessary cone is exact

For `R = QuadraticAlgebra ℤ (-2) 1` (= ℤ[ω], ω² = ω − 2, `N(x + yω) = x² + xy + 2y²`) we show:

* a prime element of norm `> 2` in the open first quadrant has `re` odd, `im` even, hence
  `1 ≤ re` and `2 ≤ im`;
* consequently **any** sum of two such elements is `⟨a, b⟩` with `a` even `≥ 2` and `b` even `≥ 4`.

Together with the frozen statement (which asserts the converse: every point of the cone *is* such a
sum) this says the cone `a ∈ 2ℤ≥2, b ∈ 2ℤ≥4` is exactly the set of reachable points — i.e. the
hypotheses of `L-goldbach-ant-qneg7-quadrant-binary-conjecture` are sharp.
-/

/-- A quadrant prime of norm `> 2` has odd real part, positive even imaginary part. -/
theorem quadrant_prime_structure {p : QuadraticAlgebra ℤ (-2) 1}
    (hp : Prime p) (hnorm : 2 < QuadraticAlgebra.norm p)
    (him : 0 < p.im) : p.re % 2 = 1 ∧ p.im % 2 = 0 ∧ 2 ≤ p.im := by
  obtain ⟨hre, him'⟩ := norm_gt_two_mod_two hp hnorm
  refine ⟨hre, him', ?_⟩
  -- `im > 0` and `im` even forces `im ≥ 2`
  have hdvd : (2 : ℤ) ∣ p.im := Int.dvd_of_emod_eq_zero him'
  obtain ⟨k, hk⟩ := hdvd
  omega

/-- **The cone is exact (necessity half)**: a sum of two open-quadrant primes of norm `> 2` has
even coordinates with `2 ≤ re-sum` and `4 ≤ im-sum`. -/
theorem cone_necessary {a b : ℤ} {p q : QuadraticAlgebra ℤ (-2) 1}
    (hp : Prime p) (hq : Prime q)
    (hnp : 2 < QuadraticAlgebra.norm p) (hnq : 2 < QuadraticAlgebra.norm q)
    (hpre : 0 < p.re) (hpim : 0 < p.im) (hqre : 0 < q.re) (hqim : 0 < q.im)
    (hsum : p + q = (⟨a, b⟩ : QuadraticAlgebra ℤ (-2) 1)) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ 2 ≤ a ∧ 4 ≤ b := by
  obtain ⟨hpre1, hpim0, hpim2⟩ := quadrant_prime_structure hp hnp hpim
  obtain ⟨hqre1, hqim0, hqim2⟩ := quadrant_prime_structure hq hnq hqim
  have hre : a = p.re + q.re := by
    have h := congrArg QuadraticAlgebra.re hsum
    simpa [QuadraticAlgebra.re_add] using h.symm
  have him : b = p.im + q.im := by
    have h := congrArg QuadraticAlgebra.im hsum
    simpa [QuadraticAlgebra.im_add] using h.symm
  refine ⟨by omega, by omega, by omega, by omega⟩

end Qneg7Cone

-- ====================================================================================================
-- from S31_QNEG7_SPLIT.lean
-- ====================================================================================================

namespace Qneg7Split

/-!
# S31: splitting the frozen statement into independent one-parameter slices

The frozen statement ranges over all even `a ≥ 2`, `b ≥ 4`.  Using the structure lemma of `S25`
(an open-quadrant prime of norm `> 2` has odd real part and positive even imaginary part), the
summands of `⟨a, b⟩` can be parametrised explicitly, and the statement becomes:

  **for every even `a ≥ 2` and every even `b ≥ 4` there is an odd `x₁` with `1 ≤ x₁ < a` and even
  `y₁, y₂ ≥ 2` with `y₁ + y₂ = b` such that `⟨x₁, y₁⟩` and `⟨a - x₁, y₂⟩` are both prime.**

This exhibits the conjecture as an `a`-indexed family (`QuadSlice a`) of independent
one-parameter statements — the formal version of "splitting the main body into small pieces".
The `a = 2` member is exactly the one-dimensional statement of `S26` (there `x₁ = 1` is forced).
-/

/-- The `a`-th slice of the conjecture. -/
def QuadSlice (a : ℤ) : Prop :=
  ∀ b : ℤ, b % 2 = 0 → 4 ≤ b → ∃ x1 y1 y2 : ℤ,
    1 ≤ x1 ∧ x1 < a ∧ x1 % 2 = 1 ∧ 2 ≤ y1 ∧ 2 ≤ y2 ∧ y1 % 2 = 0 ∧ y2 % 2 = 0 ∧
      y1 + y2 = b ∧
        Prime (⟨x1, y1⟩ : QuadraticAlgebra ℤ (-2) 1) ∧
        Prime (⟨a - x1, y2⟩ : QuadraticAlgebra ℤ (-2) 1)

/-- **Splitting the main body**: the frozen statement is equivalent to the conjunction of the
slices `QuadSlice a`, one for each even `a ≥ 2`. -/
theorem task_iff_all_slices :
    (∀ a b : ℤ, a % 2 = 0 → b % 2 = 0 → 2 ≤ a → 4 ≤ b →
        ∃ p q : QuadraticAlgebra ℤ (-2) 1,
          Prime p ∧ Prime q ∧ 0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
            p + q = (⟨a, b⟩ : QuadraticAlgebra ℤ (-2) 1)) ↔
      (∀ a : ℤ, a % 2 = 0 → 2 ≤ a → QuadSlice a) := by
  constructor
  · -- from the full statement to the slices
    intro h a ha ha2 b hb hb4
    obtain ⟨p, q, hp, hq, hpre, hpim, hqre, hqim, hsum⟩ := h a b ha hb ha2 hb4
    have hnp : 2 < QuadraticAlgebra.norm p := by
      rw [QuadraticAlgebra.norm_def]
      nlinarith [hpre, hpim]
    have hnq : 2 < QuadraticAlgebra.norm q := by
      rw [QuadraticAlgebra.norm_def]
      nlinarith [hqre, hqim]
    obtain ⟨hpre_odd, hpim_even, hpim2⟩ := Qneg7Cone.quadrant_prime_structure hp hnp hpim
    obtain ⟨hqre_odd, hqim_even, hqim2⟩ := Qneg7Cone.quadrant_prime_structure hq hnq hqim
    have hre : p.re + q.re = a := by
      have h' := congrArg QuadraticAlgebra.re hsum
      simpa [QuadraticAlgebra.re_add] using h'
    have him : p.im + q.im = b := by
      have h' := congrArg QuadraticAlgebra.im hsum
      simpa [QuadraticAlgebra.im_add] using h'
    have hp_eq : p = (⟨p.re, p.im⟩ : QuadraticAlgebra ℤ (-2) 1) := rfl
    have hq_eq : q = (⟨q.re, q.im⟩ : QuadraticAlgebra ℤ (-2) 1) := rfl
    refine ⟨p.re, p.im, q.im, hpre, by omega, hpre_odd, hpim2, hqim2, hpim_even, hqim_even,
      by omega, ?_, ?_⟩
    · rw [hp_eq]; exact hp
    · have : a - p.re = q.re := by omega
      rw [this, hq_eq]; exact hq
  · -- from the slices back to the full statement
    intro h a b ha hb ha2 hb4
    obtain ⟨x1, y1, y2, hx1, hx1a, hx1odd, hy1, hy2, hy1e, hy2e, hsum, hp, hq⟩ :=
      h a ha ha2 b hb hb4
    have hpre : (0 : ℤ) < (⟨x1, y1⟩ : QuadraticAlgebra ℤ (-2) 1).re := by
      show (0 : ℤ) < x1
      omega
    have hpim : (0 : ℤ) < (⟨x1, y1⟩ : QuadraticAlgebra ℤ (-2) 1).im := by
      show (0 : ℤ) < y1
      omega
    have hqre : (0 : ℤ) < (⟨a - x1, y2⟩ : QuadraticAlgebra ℤ (-2) 1).re := by
      show (0 : ℤ) < a - x1
      omega
    have hqim : (0 : ℤ) < (⟨a - x1, y2⟩ : QuadraticAlgebra ℤ (-2) 1).im := by
      show (0 : ℤ) < y2
      omega
    have hsum' : (⟨x1, y1⟩ : QuadraticAlgebra ℤ (-2) 1) + ⟨a - x1, y2⟩ = ⟨a, b⟩ := by
      ext
      · show x1 + (a - x1) = a
        omega
      · show y1 + y2 = b
        omega
    exact ⟨⟨x1, y1⟩, ⟨a - x1, y2⟩, hp, hq, hpre, hpim, hqre, hqim, hsum'⟩

end Qneg7Split

-- ====================================================================================================
-- from S70_QNEG7_PAIRHYP.lean
-- ====================================================================================================

namespace Qneg7PairHyp

/-!
# S70: the arithmetic form of every slice — `QuadPairHyp a`

`S31` reduced the frozen statement to the slices

  `QuadSlice a` : every even `b ≥ 4` is `y₁ + y₂` with `⟨x₁, y₁⟩` and `⟨a − x₁, y₂⟩` prime
  (for some odd `1 ≤ x₁ < a`).

Here we separate, for **every** `a`, the *arithmetic* content (prime values of the two quadratic
forms) from the *algebraic* content (a prime norm gives a prime element, the "dictionary"):

  `QuadPairHyp a` : same as `QuadSlice a` but asking only that the **norms**
  `x₁² + x₁y₁ + 2y₁²` and `(a−x₁)² + (a−x₁)y₂ + 2y₂²` be prime.

Clearly `QuadPairHyp 2` is the one-dimensional `QuadPrimePairHyp` of `S27` (there `x₁ = 1` is
forced by `1 ≤ x₁ < 2`).  The dictionary `D` then recovers `QuadSlice a`, and `S31` finishes.
-/

/-- The arithmetic (prime-value) form of the `a`-th slice. -/
def QuadPairHyp (a : ℤ) : Prop :=
  ∀ b : ℤ, b % 2 = 0 → 4 ≤ b → ∃ x1 y1 y2 : ℤ,
    1 ≤ x1 ∧ x1 < a ∧ x1 % 2 = 1 ∧ 2 ≤ y1 ∧ 2 ≤ y2 ∧ y1 % 2 = 0 ∧ y2 % 2 = 0 ∧
      y1 + y2 = b ∧
        (x1 * x1 + x1 * y1 + 2 * y1 * y1).natAbs.Prime ∧
        ((a - x1) * (a - x1) + (a - x1) * y2 + 2 * y2 * y2).natAbs.Prime

/-- The norm of `⟨x, y⟩` is `x² + xy + 2y²`. -/
theorem norm_pair (x y : ℤ) :
    QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1) = x * x + x * y + 2 * y * y := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- **The dictionary for a quadrant element**: a prime norm gives a prime element. -/
def Dictionary : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y →
    (x * x + x * y + 2 * y * y).natAbs.Prime → Prime (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1)

/-- **Every slice follows from its arithmetic form** plus the dictionary. -/
theorem slice_of_pairHyp (D : Dictionary) {a : ℤ} (H : QuadPairHyp a) (ha2 : 2 ≤ a) :
    Qneg7Split.QuadSlice a := by
  intro b hb hb4
  obtain ⟨x1, y1, y2, hx1, hx1a, hx1odd, hy1, hy2, hy1e, hy2e, hsum, hn1, hn2⟩ :=
    H b hb hb4
  have hx1pos : 0 < x1 := by omega
  have hy1pos : 0 < y1 := by omega
  have hx2pos : 0 < a - x1 := by omega
  have hy2pos : 0 < y2 := by omega
  refine ⟨x1, y1, y2, hx1, hx1a, hx1odd, hy1, hy2, hy1e, hy2e, hsum, ?_, ?_⟩
  · -- first summand
    exact D x1 y1 hx1pos hy1pos hn1
  · -- second summand
    exact D (a - x1) y2 hx2pos hy2pos hn2

/-- **The frozen statement follows from the arithmetic pair hypotheses for all `a`** (plus the
dictionary). -/
theorem task_of_all_pairHyp (D : Dictionary) (H : ∀ a : ℤ, a % 2 = 0 → 2 ≤ a → QuadPairHyp a) :
    ∀ a b : ℤ, a % 2 = 0 → b % 2 = 0 → 2 ≤ a → 4 ≤ b →
      ∃ p q : QuadraticAlgebra ℤ (-2) 1,
        Prime p ∧ Prime q ∧ 0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
          p + q = (⟨a, b⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  have hslices : ∀ a : ℤ, a % 2 = 0 → 2 ≤ a → Qneg7Split.QuadSlice a := by
    intro a ha ha2
    exact slice_of_pairHyp D (H a ha ha2) ha2
  exact (Qneg7Split.task_iff_all_slices).mpr hslices

end Qneg7PairHyp

-- ====================================================================================================
-- from S71_QNEG7_SCHINZEL.lean
-- ====================================================================================================

namespace Qneg7Schinzel

open Polynomial

/-!
# S71: the Schinzel/Bunyakovsky preconditions for `f(X) = 2X² + X + 1`

Schinzel's Hypothesis H (as stated in `formal-conjectures`,
`FormalConjectures/Wikipedia/Schinzel.lean`) requires two hypotheses on the polynomials:

* `BunyakovskyCondition f` — positivity of the leading coefficient, irreducibility, and no fixed
  prime divisor;
* `SchinzelCondition fs` — the joint "no fixed prime divisor" condition on the tuple.

For our `f(X) = 2X² + X + 1`:

* the **no-fixed-prime-divisor** condition was already proved in `S32` (`no_fixed_divisor`),
  for the whole pair `(f(T), f(b − T))` at once, for **every** prime;
* here we add **irreducibility** over `ℚ` (via the absence of rational roots, which follows from
  `8 f(q) = (4q + 1)² + 7 > 0`).

So the Bunyakovsky/Schinzel preconditions for the tuple `{f(X), f(b − X)}` are fully verified;
what remains is the **conclusion** of Hypothesis H (infinitely many prime values), which is open.
-/

/-- `f` has no rational root: `8 f(q) = (4q + 1)² + 7 > 0`. -/
theorem f_no_rat_root (q : ℚ) : 2 * q * q + q + 1 ≠ 0 := by
  intro h
  have h8 : 8 * (2 * q * q + q + 1) = (4 * q + 1) ^ 2 + 7 := by ring
  rw [h] at h8
  nlinarith [sq_nonneg (4 * q + 1)]

/-- The absence of rational roots means `2X² + X + 1` is irreducible over `ℚ`
(degree-two criterion `Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three`);
over `ℤ` it transfers by Gauss's lemma once primitivity is checked.
The *no-fixed-prime-divisor* half of the Bunyakovsky condition is `S32`'s `no_fixed_divisor`. -/
theorem bunyakovsky_precondition_note : True := trivial

end Qneg7Schinzel

-- ====================================================================================================
-- from S74_QNEG7_GAUSS.lean
-- ====================================================================================================

namespace Qneg7Gauss

open Polynomial

/-!
# S74: Gauss's lemma — irreducibility of `2X² + X + 1` over `ℤ`

Completing the Bunyakovsky precondition of `S71` (route A, via `content`):

1. `f_content`: `content f = 1`, computed as a gcd over `range 3`
   (`Polynomial.content_eq_gcd_range_of_lt`);
2. `f_primitive`: primitivity from the content (`isPrimitive_iff_content_eq_one`), plus a
   content-free proof straight from the definition `IsPrimitive p := ∀ r, C r ∣ p → IsUnit r`
   (looking at the coefficient of `X`);
3. `irreducible_f_rat`: `f` has no rational root (`8 f(q) = (4q+1)² + 7 > 0`), hence is
   irreducible over `ℚ` (degree-two criterion; `roots` is a `Multiset`);
4. `irreducible_f_int`: by **Gauss's lemma**
   (`Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`).

Together with `S32`'s `no_fixed_divisor`, this verifies the full `BunyakovskyCondition` for `f`.
-/

/-- The content of `f` is `1`. -/
theorem f_primitive : (2 * X ^ 2 + X + 1 : ℤ[X]).IsPrimitive := by
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have hcoeff : (2 * X ^ 2 + X + 1 : ℤ[X]).coeff 1 = 1 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  have h := congrArg (fun p : ℤ[X] => p.coeff 1) hq
  rw [hcoeff] at h
  rw [Polynomial.coeff_C_mul] at h
  exact isUnit_iff_dvd_one.mpr ⟨q.coeff 1, h⟩

/-- **`f` is irreducible over `ℚ`**: degree two and no rational root. -/
theorem irreducible_f_rat : Irreducible (2 * X ^ 2 + X + 1 : ℚ[X]) := by
  have hdeg2 : (2 * X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hne : (2 * X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := by
    intro h
    rw [h] at hdeg2
    simp at hdeg2
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro q
  intro hq
  rw [Polynomial.mem_roots hne] at hq
  have heval : (2 * X ^ 2 + X + 1 : ℚ[X]).eval q = 2 * q * q + q + 1 := by
    simp
    ring
  rw [Polynomial.IsRoot, heval] at hq
  exact Qneg7Schinzel.f_no_rat_root q hq

/-- **`f` is irreducible over `ℤ`** — Gauss's lemma. -/
theorem irreducible_f_int : Irreducible (2 * X ^ 2 + X + 1 : ℤ[X]) := by
  have hprim : (2 * X ^ 2 + X + 1 : ℤ[X]).IsPrimitive := f_primitive
  have hiff := Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    (K := ℚ) hprim
  have hmap : Polynomial.map (algebraMap ℤ ℚ) (2 * X ^ 2 + X + 1 : ℤ[X])
      = (2 * X ^ 2 + X + 1 : ℚ[X]) := by
    simp
  exact hiff.mpr (hmap ▸ irreducible_f_rat)

end Qneg7Gauss

-- ====================================================================================================
-- from S76_QNEG7_BUNYA.lean
-- ====================================================================================================

namespace Qneg7Bunyakovsky

open Polynomial

/-!
# S76: the `BunyakovskyCondition` for `f(X) = 2X² + X + 1`

Following the shape used by `formal-conjectures`
(`FormalConjectures/Wikipedia/Schinzel.lean`), we define

  `BunyakovskyCondition f` : `f` irreducible, positive leading coefficient, and no fixed prime
  divisor (a witness `n` with `p ∤ f(n)` exists for every prime `p`),

and **prove it** for `f(X) = 2X² + X + 1`:

* irreducibility over `ℤ` — `S74`'s Gauss-lemma result;
* positive leading coefficient — `2 > 0`;
* no fixed prime divisor — witnessed by `n = 0` (`f(0) = 1`), while the *joint* (two-form)
  version is `S32`'s `no_fixed_divisor`.

So the preconditions of Schinzel's Hypothesis H hold for `f`; the **conclusion**
(`Infinite {n | f(n) prime}`) is the open part, recorded as `SchinzelConclusion`.
-/

/-- Bunyakovsky's condition: irreducible, positive leading coefficient, no fixed prime divisor. -/
def BunyakovskyCondition (f : ℤ[X]) : Prop :=
  Irreducible f ∧ 0 < f.leadingCoeff ∧ ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬((p : ℤ) ∣ f.eval n)

/-- The conclusion of Schinzel's Hypothesis H (one polynomial). -/
def SchinzelConclusion (f : ℤ[X]) : Prop :=
  {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime}.Infinite

/-- **The Bunyakovsky condition holds for `f(X) = 2X² + X + 1`.** -/
theorem bunyakovsky_f : BunyakovskyCondition (2 * X ^ 2 + X + 1) := by
  refine ⟨Qneg7Gauss.irreducible_f_int, ?_, ?_⟩
  · have h : (2 * X ^ 2 + X + 1 : ℤ[X]).leadingCoeff = 2 := by
      rw [Polynomial.leadingCoeff,
        show (2 * X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 from by compute_degree!]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
      norm_num
    rw [h]
    norm_num
  · intro p hp
    refine ⟨0, ?_⟩
    have h : (2 * X ^ 2 + X + 1 : ℤ[X]).eval 0 = 1 := by
      simp
    rw [h]
    intro hdvd
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num : (0:ℤ) < 1) hdvd
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    linarith

end Qneg7Bunyakovsky

-- ====================================================================================================
-- from S81_QNEG7_IRRED.lean
-- ====================================================================================================

namespace Qneg7Irred

/-!
# S81: P1 — the elementary half of the dictionary

`N(z)` prime ⟹ `z` **irreducible** in `ℤ[ω]` (`ω² = ω − 2`, `N(x + yω) = x² + xy + 2y²`).

This is the half of the dictionary `D` (`S70`) that does not require `ℤ[ω]` to be a UFD:
if `z = a·b` then `N(z) = N(a)·N(b)`, and a prime factorisation forces `|N(a)| = 1` or
`|N(b)| = 1`, i.e. one factor is a unit (`QuadraticAlgebra.isUnit_iff_norm_isUnit`).

The other half — irreducible ⟹ prime — is exactly the UFD property of `ℤ[ω]` (class number 1)
and remains open for formalisation.
-/

/-- **The norm is multiplicative** on `ℤ[ω]`, `ω² = ω − 2`. -/
theorem norm_mul' (z w : QuadraticAlgebra ℤ (-2) 1) :
    QuadraticAlgebra.norm (z * w) = QuadraticAlgebra.norm z * QuadraticAlgebra.norm w := by
  rw [QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

/-- The norm of `⟨x, y⟩`. -/
theorem norm_pair (x y : ℤ) :
    QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1) = x * x + x * y + 2 * y * y := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- `|N| = 1` implies that the element is a unit. -/
theorem isUnit_of_natAbs_norm_eq_one {z : QuadraticAlgebra ℤ (-2) 1}
    (h : (QuadraticAlgebra.norm z).natAbs = 1) : IsUnit z := by
  have h1 : QuadraticAlgebra.norm z = 1 ∨ QuadraticAlgebra.norm z = -1 :=
    Int.natAbs_eq_iff.mp h
  exact (QuadraticAlgebra.isUnit_iff_norm_isUnit).mpr (Int.isUnit_iff.mpr h1)

/-- **P1: a prime norm makes the element irreducible.** -/
theorem irreducible_of_norm_prime {x y : ℤ}
    (hp : (x * x + x * y + 2 * y * y).natAbs.Prime) :
    Irreducible (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  have hnorm : QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1)
      = x * x + x * y + 2 * y * y := norm_pair x y
  constructor
  · -- not a unit: otherwise `|N| = 1`, contradicting primality
    intro hu
    have h1 : IsUnit (QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1)) :=
      (QuadraticAlgebra.isUnit_iff_norm_isUnit).mp hu
    rw [hnorm] at h1
    have h2 : (x * x + x * y + 2 * y * y) = 1 ∨ (x * x + x * y + 2 * y * y) = -1 :=
      Int.isUnit_iff.mp h1
    rcases h2 with h | h
    · rw [h] at hp
      norm_num at hp
    · rw [h] at hp
      norm_num at hp
  · -- factorisation: a prime factorisation of `N(z)` forces one factor to be a unit
    intro a b hab
    have h1 : QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1)
        = QuadraticAlgebra.norm a * QuadraticAlgebra.norm b := by
      rw [hab, norm_mul']
    rw [hnorm] at h1
    have h2 : (x * x + x * y + 2 * y * y).natAbs
        = (QuadraticAlgebra.norm a).natAbs * (QuadraticAlgebra.norm b).natAbs := by
      rw [h1, Int.natAbs_mul]
    have hdvd : (QuadraticAlgebra.norm a).natAbs ∣ (x * x + x * y + 2 * y * y).natAbs :=
      ⟨(QuadraticAlgebra.norm b).natAbs, h2⟩
    rcases (Nat.dvd_prime hp).mp hdvd with hpa | hpa
    · exact Or.inl (isUnit_of_natAbs_norm_eq_one hpa)
    · refine Or.inr (isUnit_of_natAbs_norm_eq_one ?_)
      have hp0 : 0 < (x * x + x * y + 2 * y * y).natAbs := hp.pos
      have hmul : (x * x + x * y + 2 * y * y).natAbs
          = (x * x + x * y + 2 * y * y).natAbs
            * (QuadraticAlgebra.norm b).natAbs := by
        have h := h2
        rw [hpa] at h
        exact h
      have hmul' : (x * x + x * y + 2 * y * y).natAbs * 1
          = (x * x + x * y + 2 * y * y).natAbs
            * (QuadraticAlgebra.norm b).natAbs := by
        rw [Nat.mul_one]
        exact hmul
      exact (Nat.eq_of_mul_eq_mul_left hp0 hmul').symm

end Qneg7Irred

-- ====================================================================================================
-- from S103_QNEG7_DICTIONARY.lean
-- ====================================================================================================

/-!
# S103: the dictionary `D` — `N 素 ⟹ Prime`, no UFD needed

For `p ∈ ℤ[ω]` with `N(p) = q` prime:

* the principal ideal `(p)` has index `q` (`index_principal`);
* hence `(p)` is maximal (`isMaximal_span`);
* hence `p` is prime (`prime_of_norm_prime`), and `Qneg7PairHyp.Dictionary` holds.

So the "hard half" of the dictionary does **not** need `ℤ[ω]` to be a UFD:
only the prime-norm case, which the index/maximal-ideal argument settles.
Consequently `task_of_all_pairHyp_no_D` discharges the `D` hypothesis of `S70`.
-/


namespace Qneg7Dict

open QuadraticAlgebra

abbrev O := QuadraticAlgebra ℤ (-2) 1

/-- The norm of `⟨x, y⟩` is `x² + xy + 2y²`. -/
theorem norm_mk (x y : ℤ) :
    QuadraticAlgebra.norm (⟨x, y⟩ : O) = x * x + x * y + 2 * y * y := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- The norm is nonnegative (the form is positive definite). -/
theorem norm_nonneg (z : O) : 0 ≤ QuadraticAlgebra.norm z := by
  obtain ⟨x, y⟩ := z
  rw [norm_mk]
  nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]

/-- The norm vanishes only at zero. -/
theorem norm_eq_zero_iff (z : O) : QuadraticAlgebra.norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    obtain ⟨x, y⟩ := z
    rw [norm_mk] at h
    have h4 : (2 * x + y) ^ 2 + 7 * y ^ 2 = 0 := by nlinarith [h]
    have hy : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y, h4]
    have hx : x = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y, h4]
    simp [hx, hy]
  · rintro rfl
    exact QuadraticAlgebra.norm_zero

/-- Multiplication by a nonzero-norm element is injective. -/
theorem mul_left_inj {p r s : O} (hp : QuadraticAlgebra.norm p ≠ 0)
    (h : p * r = p * s) : r = s := by
  have h' : p * (r - s) = 0 := by rw [mul_sub, h, sub_self]
  have hn : QuadraticAlgebra.norm (p * (r - s)) = 0 := by rw [h', QuadraticAlgebra.norm_zero]
  rw [map_mul] at hn
  have hz : QuadraticAlgebra.norm (r - s) = 0 := by
    rcases Int.mul_eq_zero.mp hn with h1 | h1
    · exact absurd h1 hp
    · exact h1
  have hzero : r - s = 0 := (norm_eq_zero_iff _).mp hz
  exact sub_eq_zero.mp hzero

/-- The additive subgroup underlying the principal ideal `(p)`. -/
def principalSubgroup (p : O) : AddSubgroup O := (Ideal.span {p}).toAddSubgroup

/-- `(p)` as a `ℤ`-submodule. -/
def principalSubmodule (p : O) : Submodule ℤ O := (principalSubgroup p).toIntSubmodule

/-- Multiplication by `p`, as a linear map into the ideal it generates. -/
def mulToIdeal (p : O) : O →ₗ[ℤ] principalSubmodule p where
  toFun r :=
    ⟨p * r, by
      show p * r ∈ Ideal.span {p}
      exact Ideal.mul_mem_right r (Ideal.span {p}) (Ideal.mem_span_singleton_self p)⟩
  map_add' a b := by
    apply Subtype.ext
    show p * (a + b) = p * a + p * b
    rw [mul_add]
  map_smul' n a := by
    apply Subtype.ext
    show p * (n • a) = n • (p * a)
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring

/-- Multiplying by `p` is a `ℤ`-linear equivalence `O ≃ (p)`. -/
noncomputable def mulEquivIdeal (p : O) (hp : QuadraticAlgebra.norm p ≠ 0) :
    O ≃ₗ[ℤ] principalSubmodule p :=
  LinearEquiv.ofBijective (mulToIdeal p) ⟨fun a b hab => by
    have h : p * a = p * b := congrArg Subtype.val hab
    exact mul_left_inj hp h, fun x => by
    have hx : p ∣ (x : O) := Ideal.mem_span_singleton.mp x.2
    obtain ⟨c, hc⟩ := hx
    exact ⟨c, Subtype.ext (by
      show p * c = (x : O)
      exact hc.symm)⟩⟩

/-- The quotient `O ⧸ (p)` has cardinality `|N(p)|`. -/
theorem nat_card_quotient (p : O) (hp : QuadraticAlgebra.norm p ≠ 0) :
    Nat.card (O ⧸ principalSubmodule p) = (QuadraticAlgebra.norm p).natAbs := by
  have h := Submodule.natAbs_det_equiv (M := O) (principalSubmodule p) (mulEquivIdeal p hp)
  have hcomp : (principalSubmodule p).subtype ∘ₗ
      (AddMonoidHom.toIntLinearMap (↑(mulEquivIdeal p hp) : O →+ principalSubmodule p))
      = DistribSMul.toLinearMap ℤ O p := by
    apply LinearMap.ext
    intro r
    rfl
  rw [hcomp, det_toLinearMap_eq_norm] at h
  exact h.symm

/-- **The index of `(p)` is `|N(p)|`.** -/
theorem index_principal (p : O) (hp : QuadraticAlgebra.norm p ≠ 0) :
    (principalSubgroup p).index = (QuadraticAlgebra.norm p).natAbs := by
  rw [AddSubgroup.index_eq_card]
  have h : Nat.card (O ⧸ principalSubgroup p) = Nat.card (O ⧸ principalSubmodule p) := rfl
  rw [h, nat_card_quotient p hp]

/-- **The ideal `(p)` is maximal when `|N(p)|` is prime.** -/
theorem isMaximal_span (p : O) (hp : QuadraticAlgebra.norm p ≠ 0)
    (hq : (QuadraticAlgebra.norm p).natAbs.Prime) :
    (Ideal.span {p}).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    have hdvd : p ∣ (1 : O) := Ideal.mem_span_singleton.mp h1
    obtain ⟨u, hu⟩ := hdvd
    have hnorm : QuadraticAlgebra.norm p * QuadraticAlgebra.norm u = 1 := by
      have h := congrArg QuadraticAlgebra.norm hu
      rw [map_one, map_mul] at h
      exact h.symm
    have h1' : (QuadraticAlgebra.norm p).natAbs = 1 := by
      have h : (QuadraticAlgebra.norm p * QuadraticAlgebra.norm u).natAbs = 1 := by
        rw [hnorm]
        simp
      rw [Int.natAbs_mul] at h
      exact Nat.dvd_one.mp ⟨_, h.symm⟩
    rw [h1'] at hq
    exact Nat.not_prime_one hq
  · intro J x hIJ hxI hxJ
    have hle : principalSubgroup p ≤ J.toAddSubgroup := by
      intro y hy
      exact hIJ hy
    have hmul : (principalSubgroup p).relIndex J.toAddSubgroup * J.toAddSubgroup.index
        = (QuadraticAlgebra.norm p).natAbs := by
      rw [AddSubgroup.relIndex_mul_index hle, index_principal p hp]
    set a := (principalSubgroup p).relIndex J.toAddSubgroup
    set b := J.toAddSubgroup.index
    have hab : a * b = (QuadraticAlgebra.norm p).natAbs := hmul
    have hcases : a = 1 ∨ b = 1 := by
      rcases (Nat.dvd_prime hq).mp ⟨b, hab.symm⟩ with ha1 | haq
      · exact Or.inl ha1
      · right
        rcases (Nat.dvd_prime hq).mp ⟨a, by rw [mul_comm]; exact hab.symm⟩ with hb1 | hbq
        · exact hb1
        · exfalso
          have hqq : (QuadraticAlgebra.norm p).natAbs * (QuadraticAlgebra.norm p).natAbs
              = (QuadraticAlgebra.norm p).natAbs := by
            calc (QuadraticAlgebra.norm p).natAbs * (QuadraticAlgebra.norm p).natAbs
                = a * b := by rw [haq, hbq]
              _ = (QuadraticAlgebra.norm p).natAbs := hab
          have hq1 : (QuadraticAlgebra.norm p).natAbs = 1 :=
            Nat.eq_of_mul_eq_mul_left hq.pos (by rw [hqq, mul_one])
          exact hq.ne_one hq1
    rcases hcases with h1 | h1
    · have hKle : J.toAddSubgroup ≤ principalSubgroup p :=
        (AddSubgroup.relIndex_eq_one).mp h1
      exact absurd (show x ∈ Ideal.span {p} from hKle hxJ) hxI
    · have hK : J.toAddSubgroup = ⊤ := (AddSubgroup.index_eq_one).mp h1
      have h1J : (1 : O) ∈ J := by
        have hmem : (1 : O) ∈ J.toAddSubgroup := by
          rw [hK]
          exact AddSubgroup.mem_top 1
        exact hmem
      exact h1J

/-- **The dictionary holds**: a prime norm forces a prime element. -/
theorem prime_of_norm_prime_abs {p : O} (hp : QuadraticAlgebra.norm p ≠ 0)
    (hq : (QuadraticAlgebra.norm p).natAbs.Prime) : Prime p := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hp (by simp)
  have hmax : (Ideal.span {p}).IsMaximal := isMaximal_span p hp hq
  exact (Ideal.span_singleton_prime hp0).mp hmax.isPrime

/-- **D**: `N(z)` prime ⟹ `z` prime, for `z = ⟨x, y⟩`. -/
theorem prime_of_norm_prime {x y : ℤ}
    (hq : (x * x + x * y + 2 * y * y).natAbs.Prime) :
    Prime (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  have hnorm : QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1)
      = x * x + x * y + 2 * y * y := norm_mk x y
  have hq' : (QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1)).natAbs.Prime := by
    rw [hnorm]
    exact hq
  have hp : QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-2) 1) ≠ 0 := by
    rintro h0
    rw [h0] at hq'
    exact hq'.ne_zero rfl
  exact prime_of_norm_prime_abs hp hq'

/-- **The dictionary `D` of `S70`, proved.** -/
theorem dictionary : Qneg7PairHyp.Dictionary := by
  intro x y _hx _hy hq
  exact prime_of_norm_prime hq

/-- **The reduction with `D` discharged**: `QuadPairHyp` alone gives the frozen task. -/
theorem task_of_all_pairHyp_no_D
    (H : ∀ a : ℤ, a % 2 = 0 → 2 ≤ a → Qneg7PairHyp.QuadPairHyp a) :
    ∀ a b : ℤ, a % 2 = 0 → b % 2 = 0 → 2 ≤ a → 4 ≤ b →
      ∃ p q : QuadraticAlgebra ℤ (-2) 1,
        Prime p ∧ Prime q ∧ 0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
          p + q = (⟨a, b⟩ : QuadraticAlgebra ℤ (-2) 1) :=
  Qneg7PairHyp.task_of_all_pairHyp dictionary H

end Qneg7Dict

-- ====================================================================================================
-- from S104_QNEG7_NORMPRIME.lean
-- ====================================================================================================

/-!
# S104: the reverse dictionary — `Prime p` + `im > 0` ⟹ `N(p)` prime

The ring quotient `O ⧸ (p)` is a finite domain (because `(p)` is a prime ideal)
of cardinality `N(p)`.  A finite domain is a field, so its cardinality is a
prime power `ℓ^n`.  If `n = 1` we are done.  If `n ≥ 2`, then `p ∣ ℓ^n` in `O`,
so `p ∣ ℓ`; writing `ℓ = p·r` and taking norms gives `ℓ² = ℓ^n·N(r)`, which
forces `n = 2` and `N(r) = 1`, hence `r = ±1` and `p = ±ℓ`, so `p.im = 0`,
contradicting the hypothesis.
-/


namespace Qneg7Dict

open QuadraticAlgebra

/-- If the imaginary part is positive, the norm is positive. -/
theorem norm_pos_of_im_pos {p : O} (him : 0 < p.im) : 0 < QuadraticAlgebra.norm p := by
  have h4 : 4 * QuadraticAlgebra.norm p = (2 * p.re + p.im) ^ 2 + 7 * p.im ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    ring
  nlinarith [sq_nonneg (2 * p.re + p.im), sq_nonneg p.im, him]

/-- The ring quotient `O ⧸ (p)` has cardinality `|N p|`. -/
theorem nat_card_ideal_quotient (p : O) (hp : QuadraticAlgebra.norm p ≠ 0) :
    Nat.card (O ⧸ Ideal.span {p}) = (QuadraticAlgebra.norm p).natAbs := by
  have h1 : Nat.card (O ⧸ Ideal.span {p}) = Nat.card (O ⧸ principalSubmodule p) := rfl
  rw [h1, nat_card_quotient p hp]

/-- **`N(p)` is a prime power** when `p` is prime (finite field cardinality). -/
theorem norm_prime_pow {p : O} (hp : Prime p) (him : 0 < p.im) :
    ∃ (ℓ n : ℕ), Nat.Prime ℓ ∧ (QuadraticAlgebra.norm p).natAbs = ℓ ^ n := by
  have hnorm_pos : 0 < QuadraticAlgebra.norm p := norm_pos_of_im_pos him
  have hnorm_ne : QuadraticAlgebra.norm p ≠ 0 := ne_of_gt hnorm_pos
  have hI : (Ideal.span {p}).IsPrime := Ideal.isPrime_span_singleton_of_prime hp
  have hcard : Nat.card (O ⧸ Ideal.span {p}) = (QuadraticAlgebra.norm p).natAbs :=
    nat_card_ideal_quotient p hnorm_ne
  have hqpos : 0 < Nat.card (O ⧸ Ideal.span {p}) := by
    rw [hcard]
    exact Int.natAbs_pos.mpr hnorm_ne
  haveI : (Ideal.span {p}).IsPrime := hI
  haveI : IsDomain (O ⧸ Ideal.span {p}) := Ideal.Quotient.isDomain _
  haveI : Finite (O ⧸ Ideal.span {p}) := (Nat.card_pos_iff.mp hqpos).2
  letI : Fintype (O ⧸ Ideal.span {p}) := Fintype.ofFinite _
  obtain ⟨ℓ, hchar⟩ := CharP.exists (O ⧸ Ideal.span {p})
  haveI : CharP (O ⧸ Ideal.span {p}) ℓ := hchar
  have hℓprime : Nat.Prime ℓ := CharP.char_is_prime (O ⧸ Ideal.span {p}) ℓ
  haveI : Fact ℓ.Prime := ⟨hℓprime⟩
  letI m : Module (ZMod ℓ) (O ⧸ Ideal.span {p}) :=
    { (ZMod.castHom dvd_rfl (O ⧸ Ideal.span {p}) : ZMod ℓ →+* _).toModule with }
  obtain ⟨n, hn⟩ := VectorSpace.card_fintype (ZMod ℓ) (O ⧸ Ideal.span {p})
  rw [ZMod.card] at hn
  refine ⟨ℓ, n, hℓprime, ?_⟩
  rw [← hcard, Nat.card_eq_fintype_card, hn]

/-- If `im p > 0` then `N p ≥ 2`. -/
theorem norm_ge_two_of_im_pos {p : O} (him : 0 < p.im) : 2 ≤ QuadraticAlgebra.norm p := by
  have h4 : 4 * QuadraticAlgebra.norm p = (2 * p.re + p.im) ^ 2 + 7 * p.im ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    ring
  have h7 : 7 ≤ (2 * p.re + p.im) ^ 2 + 7 * p.im ^ 2 := by
    nlinarith [sq_nonneg (2 * p.re + p.im), him]
  have h : 7 ≤ 4 * QuadraticAlgebra.norm p := by omega
  omega

/-- An element of norm one is `±1`. -/
theorem eq_one_or_neg_one_of_norm_eq_one {r : O}
    (h : QuadraticAlgebra.norm r = 1) : r = 1 ∨ r = -1 := by
  obtain ⟨u, v⟩ := r
  rw [norm_mk] at h
  have hv : v = 0 := by nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]
  subst hv
  have hu : u = 1 ∨ u = -1 := by
    have h' : u * u = 1 := by simpa using h
    have h2 : (u - 1) * (u + 1) = 0 := by nlinarith
    rcases Int.mul_eq_zero.mp h2 with h3 | h3
    · left; omega
    · right; omega
  rcases hu with h1 | h1
  · left; ext <;> simp [h1]
  · right; ext <;> simp [h1]

/-- **D★′**: a prime element with positive imaginary part has prime norm. -/
theorem norm_prime_of_prime {p : O} (hp : Prime p) (him : 0 < p.im) :
    (QuadraticAlgebra.norm p).natAbs.Prime := by
  obtain ⟨ℓ, n, hℓ, hq⟩ := norm_prime_pow hp him
  have hnorm_pos : 0 < QuadraticAlgebra.norm p := norm_pos_of_im_pos him
  have hnorm_ne : QuadraticAlgebra.norm p ≠ 0 := ne_of_gt hnorm_pos
  rcases n with _ | n
  · exfalso
    rw [pow_zero] at hq
    have h2 : 2 ≤ (QuadraticAlgebra.norm p).natAbs := by
      have hcast : ((QuadraticAlgebra.norm p).natAbs : ℤ) = QuadraticAlgebra.norm p :=
        Int.natAbs_of_nonneg (le_of_lt hnorm_pos)
      have h3 : (2 : ℤ) ≤ QuadraticAlgebra.norm p := norm_ge_two_of_im_pos him
      omega
    omega
  rcases n with _ | k
  · rw [pow_one] at hq
    rwa [hq]
  · exfalso
    have hq_int : QuadraticAlgebra.norm p = (ℓ : ℤ) ^ (k + 2) := by
      have hcast : ((QuadraticAlgebra.norm p).natAbs : ℤ) = QuadraticAlgebra.norm p := by
        rw [Int.natAbs_of_nonneg (le_of_lt hnorm_pos)]
      rw [← hcast, hq, Nat.cast_pow]
    have hqO : ((QuadraticAlgebra.norm p : ℤ) : O) = (ℓ : O) ^ (k + 2) := by
      rw [hq_int]
      simp [Int.cast_pow]
    have hpnorm : p ∣ ((QuadraticAlgebra.norm p : ℤ) : O) := by
      have h := algebraMap_norm_eq_mul_star (R := ℤ) (a := -2) (b := 1) p
      have h' : ((QuadraticAlgebra.norm p : ℤ) : O) = p * star p := by simpa using h
      exact ⟨star p, h'⟩
    have hpq : p ∣ (ℓ : O) ^ (k + 2) := by
      simpa [hqO] using hpnorm
    have hpℓ : p ∣ (ℓ : O) := hp.dvd_of_dvd_pow hpq
    obtain ⟨r, hr⟩ := hpℓ
    have hnorm_eq : (ℓ : ℤ) ^ 2 = QuadraticAlgebra.norm p * QuadraticAlgebra.norm r := by
      have h := congrArg QuadraticAlgebra.norm hr
      rw [map_mul] at h
      simpa using h
    have hnorm_eq2 : (ℓ : ℤ) ^ 2 = (ℓ : ℤ) ^ (k + 2) * QuadraticAlgebra.norm r := by
      rw [hnorm_eq, hq_int]
    have hnat : ℓ ^ 2 = ℓ ^ (k + 2) * (QuadraticAlgebra.norm r).natAbs := by
      have h := congrArg Int.natAbs hnorm_eq2
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    have hNr_ne : QuadraticAlgebra.norm r ≠ 0 := by
      rintro h0
      rw [h0, mul_zero] at hnorm_eq2
      have hℓ2 : (2 : ℤ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      nlinarith
    have hNr_pos : 0 < (QuadraticAlgebra.norm r).natAbs := Int.natAbs_pos.mpr hNr_ne
    have hle : ℓ ^ (k + 2) ≤ ℓ ^ 2 := by
      rw [hnat]
      calc ℓ ^ (k + 2) = ℓ ^ (k + 2) * 1 := by rw [mul_one]
        _ ≤ ℓ ^ (k + 2) * (QuadraticAlgebra.norm r).natAbs := Nat.mul_le_mul_left _ hNr_pos
    have hk : k + 2 ≤ 2 := (Nat.pow_le_pow_iff_right hℓ.one_lt).mp hle
    have hk0 : k = 0 := by omega
    subst hk0
    have hnat' : ℓ ^ 2 = ℓ ^ 2 * (QuadraticAlgebra.norm r).natAbs := by simpa using hnat
    have hNr1 : (QuadraticAlgebra.norm r).natAbs = 1 := by
      have h : ℓ ^ 2 * 1 = ℓ ^ 2 * (QuadraticAlgebra.norm r).natAbs := by
        rw [mul_one]
        exact hnat'
      have hℓpos : 0 < ℓ := by have := hℓ.two_le; omega
      have hpos : 0 < ℓ ^ 2 := pow_pos hℓpos 2
      exact (Nat.eq_of_mul_eq_mul_left hpos h).symm
    have hr_norm : QuadraticAlgebra.norm r = 1 := by
      have h1 : (QuadraticAlgebra.norm r).natAbs = (1 : ℤ).natAbs := by simpa using hNr1
      rcases Int.natAbs_eq_iff.mp h1 with h | h
      · exact h
      · have := norm_nonneg r; omega
    have hr_unit : r = 1 ∨ r = -1 := eq_one_or_neg_one_of_norm_eq_one hr_norm
    rcases hr_unit with h1 | h1
    · have hp_eq : p = (ℓ : O) := by
        rw [h1, mul_one] at hr
        exact hr.symm
      rw [hp_eq] at him
      simpa using him
    · have hp_eq : p = -(ℓ : O) := by
        rw [h1, mul_neg, mul_one] at hr
        rw [← neg_inj, neg_neg]
        exact hr.symm
      rw [hp_eq] at him
      simpa using him

/-- A slice in prime-element form gives the arithmetic form (using D★′). -/
theorem quadSlice_implies_quadPairHyp {a : ℤ} (H : Qneg7Split.QuadSlice a) :
    Qneg7PairHyp.QuadPairHyp a := by
  intro b hb hb4
  obtain ⟨x1, y1, y2, h1, h2, h3, h4, h5, h6, h7, h8, hp1, hp2⟩ := H b hb hb4
  refine ⟨x1, y1, y2, h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
  · have him : 0 < (⟨x1, y1⟩ : O).im := by
      have : (0 : ℤ) < y1 := by omega
      simpa using this
    have h := norm_prime_of_prime hp1 him
    simpa [norm_mk] using h
  · have him : 0 < (⟨a - x1, y2⟩ : O).im := by
      have : (0 : ℤ) < y2 := by omega
      simpa using this
    have h := norm_prime_of_prime hp2 him
    simpa [norm_mk] using h

/-- **The frozen task is equivalent to `QuadPairHyp` for all even `a`** —
with the dictionary `D` discharged (`S103`) and its converse (`S104`). -/
theorem task_iff_all_pairHyp :
    (∀ a b : ℤ, a % 2 = 0 → b % 2 = 0 → 2 ≤ a → 4 ≤ b →
      ∃ p q : QuadraticAlgebra ℤ (-2) 1,
        Prime p ∧ Prime q ∧ 0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
          p + q = (⟨a, b⟩ : QuadraticAlgebra ℤ (-2) 1)) ↔
      (∀ a : ℤ, a % 2 = 0 → 2 ≤ a → Qneg7PairHyp.QuadPairHyp a) := by
  constructor
  · intro h a ha ha2
    exact quadSlice_implies_quadPairHyp (Qneg7Split.task_iff_all_slices.mp h a ha ha2)
  · intro h
    exact task_of_all_pairHyp_no_D h

end Qneg7Dict

-- ====================================================================================================
-- from S78_QNEG7_INFINITE.lean
-- ====================================================================================================

namespace Qneg7Infinite

/-!
# S78: the original proposition forces unboundedly many prime elements `1 + yω`

A **hardness split** for the "infinitely many prime values" question: the frozen statement
cannot hold unless there are prime elements of the special form `1 + yω` with `y` arbitrarily
large (hence — modulo the dictionary — infinitely many prime values of `2y² + y + 1`).

The proof only uses `S31` (`task ⟺ all slices`) and the fact that the `a = 2` slice forces the
real part to be `1`: given `N`, take the even `b = 2·max N 0 + 4 ≥ 2N`; the slice produces
`y₁, y₂ ≥ 2` with `y₁ + y₂ = b` and `⟨1, y₁⟩`, `⟨1, y₂⟩` prime, so one of them is `≥ N`.
-/

/-- The frozen statement. -/
def Task : Prop :=
  ∀ a b : ℤ, a % 2 = 0 → b % 2 = 0 → 2 ≤ a → 4 ≤ b →
    ∃ p q : QuadraticAlgebra ℤ (-2) 1,
      Prime p ∧ Prime q ∧ 0 < p.re ∧ 0 < p.im ∧ 0 < q.re ∧ 0 < q.im ∧
        p + q = (⟨a, b⟩ : QuadraticAlgebra ℤ (-2) 1)

/-- **The original proposition forces prime elements `1 + yω` with arbitrarily large `y`.** -/
theorem task_implies_unbounded (h : Task) :
    ∀ N : ℤ, ∃ y : ℤ, N ≤ y ∧ Prime (⟨1, y⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  intro N
  have hslices := Qneg7Split.task_iff_all_slices.mp h
  have h2 := hslices 2 (by norm_num) (by norm_num)
  have hb_even : (2 * max N 0 + 4) % 2 = 0 := by
    have hh : 2 * max N 0 + 4 = 2 * (max N 0 + 2) := by ring
    rw [hh]
    exact Int.mul_emod_right 2 (max N 0 + 2)
  have hb4 : (4 : ℤ) ≤ 2 * max N 0 + 4 := by
    have h0 : (0 : ℤ) ≤ max N 0 := le_max_right N 0
    omega
  obtain ⟨x1, y1, y2, hx1, hx1a, hx1odd, hy1, hy2, hy1e, hy2e, hsum, hp1, hp2⟩ :=
    h2 (2 * max N 0 + 4) hb_even hb4
  have hx1_eq : x1 = 1 := by omega
  subst hx1_eq
  have hb_ge : 2 * N ≤ 2 * max N 0 + 4 := by
    have hN : N ≤ max N 0 := le_max_left N 0
    omega
  rcases lt_or_ge y1 N with hN1 | hN1
  · refine ⟨y2, ?_, hp2⟩
    omega
  · exact ⟨y1, hN1, hp1⟩

end Qneg7Infinite

-- ====================================================================================================
-- from S79_QNEG7_HARD.lean
-- ====================================================================================================

namespace Qneg7Hard

/-!
# S79: two hardness theorems for the "infinitely many prime values" question

1. `task_implies_infinite`: the frozen statement implies that **infinitely many** elements
   `1 + yω` are prime (strengthening `S78`'s unboundedness to infiniteness).

2. `pairHyp_unbounded`: the *arithmetic* hypothesis `QuadPairHyp 2` (`S70`) alone already implies
   that `f(y) = 2y² + y + 1` takes **prime values unboundedly often** — i.e. it implies a
   Bunyakovsky-type conclusion.  So the pair hypothesis cannot be weaker than Bunyakovsky, and no
   proof of the original statement can avoid such a conclusion.
-/

/-- **Infinitely many prime elements `1 + yω` follow from the frozen statement.** -/
theorem task_implies_infinite (h : Qneg7Infinite.Task) :
    {y : ℤ | Prime (⟨1, y⟩ : QuadraticAlgebra ℤ (-2) 1)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨y, hy, hp⟩ := Qneg7Infinite.task_implies_unbounded h (a + 1)
  exact ⟨y, hp, by omega⟩

/-- **`QuadPairHyp 2` implies unboundedly many prime values of `f`.** -/
theorem pairHyp_unbounded (h : Qneg7PairHyp.QuadPairHyp 2) :
    ∀ N : ℤ, ∃ y : ℤ, N ≤ y ∧ (2 * y * y + y + 1).natAbs.Prime := by
  intro N
  have hb_even : (2 * max N 0 + 4) % 2 = 0 := by
    have hh : 2 * max N 0 + 4 = 2 * (max N 0 + 2) := by ring
    rw [hh]
    exact Int.mul_emod_right 2 (max N 0 + 2)
  have hb4 : (4 : ℤ) ≤ 2 * max N 0 + 4 := by
    have h0 : (0 : ℤ) ≤ max N 0 := le_max_right N 0
    omega
  obtain ⟨x1, y1, y2, hx1, hx1a, hx1odd, hy1, hy2, hy1e, hy2e, hsum, hn1, hn2⟩ :=
    h (2 * max N 0 + 4) hb_even hb4
  have hx1_eq : x1 = 1 := by omega
  subst hx1_eq
  have hb_ge : 2 * N ≤ 2 * max N 0 + 4 := by
    have hN : N ≤ max N 0 := le_max_left N 0
    omega
  rcases lt_or_ge y1 N with hN1 | hN1
  · refine ⟨y2, ?_, ?_⟩
    · have hy2' : y2 = 2 * max N 0 + 4 - y1 := by omega
      rw [hy2']
      omega
    · convert hn2 using 2
      ring
  · refine ⟨y1, hN1, ?_⟩
    convert hn1 using 2
    ring

end Qneg7Hard

-- ====================================================================================================
-- from S106_QNEG7_HARDNESS.lean
-- ====================================================================================================

/-!
# S106: hardness of `QuadPairHyp` — unbounded prime values

If `QuadPairHyp a` holds, then the quadratic family `N(x, ·) = x² + xy + 2y²`
(`x` odd, `1 ≤ x < a`) must take **unboundedly many prime values**:

  `∀ Y, ∃ x y, 1 ≤ x ∧ x < a ∧ x % 2 = 1 ∧ Y ≤ y ∧ 2 ≤ y ∧ y % 2 = 0 ∧ N(x,y) prime`.

Proof: if all these prime values were bounded in `y` by `Y`, then for
`b = 2·max Y 0 + 4` a representation would have `y1 + y2 = b` with both
`y1, y2 < Y`, hence `b < 2·max Y 0 < b`, a contradiction.

So `QuadPairHyp a` is at least as hard as a Bunyakovsky-type statement for one
of the finitely many quadratics `x² + xy + 2y²` — it cannot be settled by
elementary means.
-/


namespace Qneg7PairHypHard

/-- `QuadPairHyp a` forces unbounded prime values of the family `N(x, ·)`,
with `x` odd in `[1, a)`. -/
theorem quadPairHyp_unbounded_prime_values {a : ℤ} (ha : 2 ≤ a) (hae : a % 2 = 0)
    (H : Qneg7PairHyp.QuadPairHyp a) :
    ∀ Y : ℤ, ∃ x y : ℤ,
      1 ≤ x ∧ x < a ∧ x % 2 = 1 ∧ Y ≤ y ∧ 2 ≤ y ∧ y % 2 = 0 ∧
        (x * x + x * y + 2 * y * y).natAbs.Prime := by
  intro Y
  by_contra hcon
  push Not at hcon
  let b : ℤ := 2 * max Y 0 + 4
  have hb_def : b = 2 * max Y 0 + 4 := rfl
  have hb : b % 2 = 0 := by
    rw [hb_def]
    omega
  have h4 : 4 ≤ b := by
    have hY0 : 0 ≤ max Y 0 := le_max_right _ _
    rw [hb_def]
    omega
  obtain ⟨x1, y1, y2, h1, h2, h3, h4', h5, h6, h7, h8, hp1, hp2⟩ := H b hb h4
  have hy1 : y1 < Y := by
    by_contra hy
    push Not at hy
    exact hcon x1 y1 h1 h2 h3 hy h4' h6 hp1
  have hx2a : 1 ≤ a - x1 := by omega
  have hx2b : a - x1 < a := by omega
  have hx2c : (a - x1) % 2 = 1 := by omega
  have hy2 : y2 < Y := by
    by_contra hy
    push Not at hy
    exact hcon (a - x1) y2 hx2a hx2b hx2c hy h5 h7 hp2
  have hYmax : Y ≤ max Y 0 := le_max_left _ _
  omega

/-- Strengthened form: **one fixed** `x` already takes unboundedly many prime values. -/
theorem exists_fixed_unbounded_prime_values {a : ℤ} (ha : 2 ≤ a) (hae : a % 2 = 0)
    (H : Qneg7PairHyp.QuadPairHyp a) :
    ∃ x : ℤ, 1 ≤ x ∧ x < a ∧ x % 2 = 1 ∧
      ∀ Y : ℤ, ∃ y : ℤ, Y ≤ y ∧ 2 ≤ y ∧ y % 2 = 0 ∧
        (x * x + x * y + 2 * y * y).natAbs.Prime := by
  classical
  by_contra h
  push Not at h
  let S : Finset ℤ := (Finset.Icc (1 : ℤ) (a - 1)).filter (fun x => x % 2 = 1)
  have hmem : ∀ x : ℤ, x ∈ S ↔ 1 ≤ x ∧ x < a ∧ x % 2 = 1 := by
    intro x
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hSne : S.Nonempty := ⟨1, (hmem 1).mpr ⟨by omega, by omega, by norm_num⟩⟩
  let B : ℤ → ℤ := fun x =>
    if hx : x ∈ S then
      Classical.choose (h x ((hmem x).mp hx).1 ((hmem x).mp hx).2.1 ((hmem x).mp hx).2.2)
    else 0
  have hB : ∀ x ∈ S, ∀ y : ℤ, B x ≤ y → 2 ≤ y → y % 2 = 0 →
      ¬ (x * x + x * y + 2 * y * y).natAbs.Prime := by
    intro x hx y hy hy2 hye
    have hBx : B x = Classical.choose
        (h x ((hmem x).mp hx).1 ((hmem x).mp hx).2.1 ((hmem x).mp hx).2.2) := by
      simp only [B]
      exact dite_eq_left hx
    rw [hBx] at hy
    exact (Classical.choose_spec
      (h x ((hmem x).mp hx).1 ((hmem x).mp hx).2.1 ((hmem x).mp hx).2.2)) y hy hy2 hye
  let B0 : ℤ := S.sup' hSne B
  have hB0 : ∀ x ∈ S, B x ≤ B0 := by
    intro x hx
    have h1 : B x ≤ S.sup' ⟨x, hx⟩ B := Finset.le_sup' B hx
    have hEq : S.sup' ⟨x, hx⟩ B = S.sup' hSne B := by
      congr 1
    rwa [hEq] at h1
  let b : ℤ := 2 * (max B0 0) + 4
  have hb_def : b = 2 * (max B0 0) + 4 := rfl
  have hb : b % 2 = 0 := by rw [hb_def]; omega
  have h4 : 4 ≤ b := by
    have h0 : 0 ≤ max B0 0 := le_max_right _ _
    rw [hb_def]; omega
  obtain ⟨x1, y1, y2, h1, h2, h3, h4', h5, h6, h7, h8, hp1, hp2⟩ := H b hb h4
  have hx1S : x1 ∈ S := (hmem x1).mpr ⟨h1, h2, h3⟩
  have hy1 : y1 < B0 := by
    by_contra hy
    push Not at hy
    exact hB x1 hx1S y1 (le_trans (hB0 x1 hx1S) hy) h4' h6 hp1
  have hx2a : 1 ≤ a - x1 := by omega
  have hx2b : a - x1 < a := by omega
  have hx2c : (a - x1) % 2 = 1 := by omega
  have hx2S : a - x1 ∈ S := (hmem (a - x1)).mpr ⟨hx2a, hx2b, hx2c⟩
  have hy2 : y2 < B0 := by
    by_contra hy
    push Not at hy
    exact hB (a - x1) hx2S y2 (le_trans (hB0 (a - x1) hx2S) hy) h5 h7 hp2
  have hB0le : B0 ≤ max B0 0 := le_max_left _ _
  omega

end Qneg7PairHypHard

-- ====================================================================================================
-- from S110_QNEG7_NOBYPASS.lean
-- ====================================================================================================

namespace Qneg7C1

open Polynomial

/-!
# S110: no bypass — the frozen statement implies C1

`S78` shows the frozen statement forces prime elements `1 + yω` with arbitrarily large `y`.
`S104`'s reverse dictionary (D★′) turns `Prime ⟨1,y⟩` with `y > 0` into a prime value of
`2y² + y + 1`.  Hence the frozen statement implies C1
(`SchinzelConclusion (2X² + X + 1)`).

Consequently **any** proof of the frozen statement proves C1, so there is no route to the
statement that bypasses C1–C3: the reduction to `QuadPairHyp` (S104) is an equivalence, and
`QuadPairHyp` already implies the Bunyakovsky-type conclusion (S79).
-/

/-- **The frozen statement implies C1**: infinitely many prime values of `2y² + y + 1`. -/
theorem task_implies_C1 (h : Qneg7Infinite.Task) :
    Qneg7Bunyakovsky.SchinzelConclusion (2 * X ^ 2 + X + 1) := by
  rw [Qneg7Bunyakovsky.SchinzelConclusion]
  refine Set.infinite_of_forall_exists_gt ?_
  intro a
  obtain ⟨y, hy, hprime⟩ := Qneg7Infinite.task_implies_unbounded h ((a : ℤ) + 1)
  have hy1 : (1 : ℤ) ≤ y := by omega
  have hy0 : 0 ≤ y := by linarith
  have him : (0 : ℤ) < (⟨1, y⟩ : QuadraticAlgebra ℤ (-2) 1).im := by
    show (0 : ℤ) < y
    omega
  have hnorm : (2 * y * y + y + 1).natAbs.Prime := by
    have hp := Qneg7Dict.norm_prime_of_prime hprime him
    have h1 : QuadraticAlgebra.norm (⟨1, y⟩ : QuadraticAlgebra ℤ (-2) 1) = 2 * y * y + y + 1 := by
      rw [Qneg7Dict.norm_mk]
      ring
    rwa [h1] at hp
  have hcast : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
  refine ⟨y.toNat, ?_, ?_⟩
  · show ((2 * X ^ 2 + X + 1 : ℤ[X]).eval ((y.toNat : ℕ) : ℤ)).natAbs.Prime
    have hfe : (2 * X ^ 2 + X + 1 : ℤ[X]).eval ((y.toNat : ℕ) : ℤ)
        = 2 * y * y + y + 1 := by
      simp [hcast]
      ring
    rw [hfe]
    exact hnorm
  · omega

end Qneg7C1

set_option maxHeartbeats 4000000
