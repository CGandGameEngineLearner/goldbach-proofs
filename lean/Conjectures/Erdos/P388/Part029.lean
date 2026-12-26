import Mathlib
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- OAI.NumberTheory.EgyptianFractions.VaughanIdentity
section FileVaughanIdentity
section
namespace OAI

noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
  ArithmeticFunction.zeta

namespace Problem337.Vaughan

def shortPart {R : Type*} [Zero R] (U : ℕ) (f : ArithmeticFunction R) :
    ArithmeticFunction R :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

def longPart {R : Type*} [Zero R] (U : ℕ) (f : ArithmeticFunction R) :
    ArithmeticFunction R :=
  ⟨fun n => if U < n then f n else 0, by simp⟩

@[simp] lemma shortPart_apply {R : Type*} [Zero R]
    (U : ℕ) (f : ArithmeticFunction R) (n : ℕ) :
    shortPart U f n = if n ≤ U then f n else 0 := rfl

@[simp] lemma longPart_apply {R : Type*} [Zero R]
    (U : ℕ) (f : ArithmeticFunction R) (n : ℕ) :
    longPart U f n = if U < n then f n else 0 := rfl

lemma shortPart_add_longPart {R : Type*} [AddMonoid R]
    (U : ℕ) (f : ArithmeticFunction R) : shortPart U f + longPart U f = f := by
  ext n
  by_cases hn : n ≤ U <;> simp [hn, Nat.not_lt.mpr, Nat.lt_of_not_ge]

lemma longPart_eq_sub_shortPart {R : Type*} [AddCommGroup R]
    (U : ℕ) (f : ArithmeticFunction R) : longPart U f = f - shortPart U f := by
  have h := shortPart_add_longPart U f
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using h)

theorem vonMangoldt_identity (U V : ℕ) :
    ArithmeticFunction.vonMangoldt =
      shortPart V ArithmeticFunction.vonMangoldt +
      shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log -
      (shortPart U (μ : ArithmeticFunction ℝ) *
        shortPart V ArithmeticFunction.vonMangoldt) * (ζ : ArithmeticFunction ℝ) +
      (longPart U (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
        longPart V ArithmeticFunction.vonMangoldt := by
  rw [longPart_eq_sub_shortPart, longPart_eq_sub_shortPart]
  have hμ : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hΛ : (ζ : ArithmeticFunction ℝ) * ArithmeticFunction.vonMangoldt =
      ArithmeticFunction.log := ArithmeticFunction.zeta_mul_vonMangoldt
  calc
    ArithmeticFunction.vonMangoldt =
        ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
          ArithmeticFunction.vonMangoldt := by rw [hμ, one_mul]
    _ = _ := by
      rw [← hΛ]
      have hshort : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
          shortPart V ArithmeticFunction.vonMangoldt =
          shortPart V ArithmeticFunction.vonMangoldt := by rw [hμ, one_mul]
      linear_combination hshort

lemma shortPart_mul_eq_zero_of_lt {R : Type*} [Semiring R]
    (U V n : ℕ) (f g : ArithmeticFunction R) (hn : U * V < n) :
    (shortPart U f * shortPart V g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  have habn := (Nat.mem_divisorsAntidiagonal.mp hab).1
  by_cases ha : ab.1 ≤ U
  · have hb : ¬ ab.2 ≤ V := by
      intro hb
      have hm := Nat.mul_le_mul ha hb
      rw [habn] at hm
      omega
    simp [ha, hb]
  · simp [ha]

lemma longPart_mul_eq_zero_of_le {R : Type*} [Semiring R]
    (U n : ℕ) (f g : ArithmeticFunction R) (hn : n ≤ U) :
    (longPart U f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro ab hab
  obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  have ha : ab.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨ab.2, hprod.symm⟩
  have hnot : ¬ U < ab.1 := by omega
  simp [hnot]

lemma abs_shortPart_le (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    |shortPart U f n| ≤ |f n| := by
  by_cases hn : n ≤ U <;> simp [hn, abs_nonneg]

lemma abs_longPart_le (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    |longPart U f n| ≤ |f n| := by
  by_cases hn : U < n <;> simp [hn, abs_nonneg]

lemma abs_real_moebius_le_one (n : ℕ) :
    |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  change |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

def typeICoefficient (U V : ℕ) : ArithmeticFunction ℝ :=
  shortPart U (μ : ArithmeticFunction ℝ) * shortPart V ArithmeticFunction.vonMangoldt

def typeIICoefficient (U : ℕ) : ArithmeticFunction ℝ :=
  longPart U (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)

lemma typeICoefficient_eq_zero (U V n : ℕ) (hn : U * V < n) :
    typeICoefficient U V n = 0 := shortPart_mul_eq_zero_of_lt U V n _ _ hn

lemma typeIICoefficient_eq_zero (U n : ℕ) (hn : n ≤ U) :
    typeIICoefficient U n = 0 := longPart_mul_eq_zero_of_le U n _ _ hn

lemma abs_typeICoefficient_le_log (U V n : ℕ) :
    |typeICoefficient U V n| ≤ Real.log n := by
  unfold typeICoefficient
  rw [ArithmeticFunction.mul_apply]
  calc
    _ ≤ ∑ ab ∈ n.divisorsAntidiagonal,
        |shortPart U (μ : ArithmeticFunction ℝ) ab.1 *
          shortPart V ArithmeticFunction.vonMangoldt ab.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ab ∈ n.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt ab.2 := by
      apply Finset.sum_le_sum
      intro ab hab
      rw [abs_mul]
      have hμ := (abs_shortPart_le U (μ : ArithmeticFunction ℝ) ab.1).trans
        (abs_real_moebius_le_one ab.1)
      have hΛ := abs_shortPart_le V ArithmeticFunction.vonMangoldt ab.2
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] at hΛ
      calc
        _ ≤ 1 * ArithmeticFunction.vonMangoldt ab.2 :=
          mul_le_mul hμ hΛ (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    _ = Real.log n := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ b => ArithmeticFunction.vonMangoldt b)]
      exact ArithmeticFunction.vonMangoldt_sum

lemma typeIICoefficient_apply (U n : ℕ) :
    typeIICoefficient U n =
      ∑ d ∈ n.divisors.filter (U < ·), (μ : ArithmeticFunction ℝ) d := by
  rw [typeIICoefficient, ArithmeticFunction.coe_mul_zeta_apply]
  simp only [longPart_apply, Finset.sum_filter]

lemma abs_typeIICoefficient_le_divisors_card (U n : ℕ) :
    |typeIICoefficient U n| ≤ (n.divisors.card : ℝ) := by
  rw [typeIICoefficient, ArithmeticFunction.coe_mul_zeta_apply]
  calc
    _ ≤ ∑ d ∈ n.divisors, |longPart U (μ : ArithmeticFunction ℝ) d| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact (abs_longPart_le U (μ : ArithmeticFunction ℝ) d).trans
        (abs_real_moebius_le_one d)
    _ = _ := by simp

end Problem337.Vaughan

end

end OAI
end
end FileVaughanIdentity

-- Runs.CRTInverses
section FileCRTInverses
section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Polynomial Finset

variable {K ι : Type*} [Field K] [DecidableEq ι]
variable {I : Finset ι} {u : ι → K} {n : ℕ}

def cofactor (I : Finset ι) (u : ι → K) (i : ι) : K[X] :=
  ∏ j ∈ I.erase i, (X + C (u j))

theorem cofactor_mul {i : ι} (hi : i ∈ I) :
    cofactor I u i * (X + C (u i)) = ∏ j ∈ I, (X + C (u j)) :=
  prod_erase_mul I (fun j => X + C (u j)) hi

omit [DecidableEq ι] in
private theorem shifts_coprime {i j : ι} (hu : Set.InjOn u ↑I)
    (hi : i ∈ I) (hj : j ∈ I) (h : i ≠ j) :
    IsCoprime (X + C (u i)) (X + C (u j)) := by
  have hne : -u i ≠ -u j := fun e => h (hu hi hj (neg_injective e))
  simpa only [map_neg, sub_neg_eq_add] using
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit

private theorem inverse_at (hu : Set.InjOn u ↑I) (hn : 0 < n)
    (i : ι) (hi : i ∈ I) :
    ∃ e : K[X], e.natDegree < n ∧ (X + C (u i)) ^ n ∣ e * cofactor I u i ^ n - 1 := by
  have hc : IsCoprime (cofactor I u i ^ n) ((X + C (u i)) ^ n) := by
    refine IsCoprime.pow (IsCoprime.prod_left fun j hj => ?_)
    exact shifts_coprime hu (mem_erase.mp hj).2 hi (mem_erase.mp hj).1
  obtain ⟨a, b, hab⟩ := hc
  let q := (X + C (u i)) ^ n
  have hq : q.natDegree = n := by simp [q, natDegree_pow]
  have hq1 : q ≠ 1 := fun h => hn.ne' (by simp [← hq, h])
  refine ⟨a %ₘ q, ?_, ?_⟩
  · exact (natDegree_modByMonic_lt a ((monic_X_add_C _).pow _) hq1).trans_eq hq
  · refine ⟨-(a /ₘ q * cofactor I u i ^ n + b), ?_⟩
    change a %ₘ q * cofactor I u i ^ n - 1 = q * _
    change a * cofactor I u i ^ n + b * q = 1 at hab
    rw [← hab, modByMonic_eq_sub_mul_div]
    ring

private theorem cofactor_degree (i : ι) (hi : i ∈ I) :
    (cofactor I u i).natDegree = I.card - 1 := by
  rw [cofactor, natDegree_prod_of_monic _ _ (fun j _ => monic_X_add_C _)]
  simp [card_erase_of_mem hi]

theorem bounded_inverses (hI : I.Nonempty) (hu : Set.InjOn u ↑I) (hn : 0 < n) :
    ∃ E : ι → K[X], (∀ i ∈ I, (E i).natDegree < n) ∧
      ∑ i ∈ I, E i * cofactor I u i ^ n = 1 := by
  classical
  choose! E hdeg hdvd using inverse_at hu hn
  let A := fun i => E i * cofactor I u i ^ n
  let L := fun i => (X + C (u i)) ^ n
  have hd : (∏ i ∈ I, L i) ∣ (∑ i ∈ I, A i) - 1 := by
    refine prod_dvd_of_coprime (fun i hi j hj hij =>
      (shifts_coprime hu hi hj hij).pow) ?_
    intro i hi
    rw [← sum_erase_add _ _ hi, add_sub_assoc]
    refine dvd_add (dvd_sum fun j hj => ?_) (hdvd i hi)
    apply dvd_mul_of_dvd_right
    exact pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun q => X + C (u q))
      (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, hi⟩)) _
  have hprod : (∏ i ∈ I, L i).natDegree = I.card * n := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_add_C _).pow _)]
    simp [natDegree_pow]
  have hpos : 0 < I.card * n := Nat.mul_pos (card_pos.mpr hI) hn
  refine ⟨E, hdeg, sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hd ?_)⟩
  rw [hprod]
  refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ (by rwa [natDegree_one]))
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := I.card * n - 1) ?_)
    (Nat.sub_lt hpos Nat.one_pos)
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow, cofactor_degree i hi, mul_comm n, Nat.sub_mul, one_mul]
  have := hdeg i hi
  have he : n ≤ I.card * n := Nat.le_mul_of_pos_left _ (card_pos.mpr hI)
  omega

end Consecutive.WittGrid.CRT
end
end
end FileCRTInverses

-- OAI.NumberTheory.EgyptianFractions.VaughanHyperbola
section FileVaughanHyperbola
section
namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem337.Vaughan

def hyperbola (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter (fun ab => ab.1 * ab.2 ≤ N)

@[simp] lemma mem_hyperbola {N a b : ℕ} :
    (a, b) ∈ hyperbola N ↔ 1 ≤ a ∧ 1 ≤ b ∧ a * b ≤ N := by
  change ((a, b) ∈ ((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter
    (fun ab => ab.1 * ab.2 ≤ N)) ↔ _
  rw [Finset.mem_filter]
  have hm : (a, b) ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N) ↔
      a ∈ Finset.Icc 1 N ∧ b ∈ Finset.Icc 1 N := Finset.mem_product
  rw [hm]
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hp⟩
    exact ⟨ha, hb, hp⟩
  · rintro ⟨ha, hb, hp⟩
    have haN : a ≤ N := (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hp
    have hbN : b ≤ N := (Nat.le_mul_of_pos_left b (by omega : 0 < a)).trans hp
    exact ⟨⟨⟨ha, haN⟩, ⟨hb, hbN⟩⟩, hp⟩

theorem sum_divisor_fibers {A : Type*} [AddCommMonoid A]
    (N : ℕ) (F : ℕ → ℕ → ℕ → A) :
    (∑ n ∈ Finset.Icc 1 N, ∑ ab ∈ n.divisorsAntidiagonal, F n ab.1 ab.2) =
      ∑ ab ∈ hyperbola N, F (ab.1 * ab.2) ab.1 ab.2 := by
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun x : Sigma (fun _n : ℕ => ℕ × ℕ) => x.2)
    (fun ab : ℕ × ℕ => (⟨ab.1 * ab.2, ab⟩ : Sigma (fun _n : ℕ => ℕ × ℕ)))
  · rintro ⟨n, a, b⟩ hx
    obtain ⟨hn, hab⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    apply mem_hyperbola.mpr
    change a * b = n at hprod
    change n ≠ 0 at hn0
    have hab0 : a * b ≠ 0 := by rw [hprod]; exact hn0
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hab0),
      Nat.pos_of_ne_zero (right_ne_zero_of_mul hab0), by rw [hprod]; exact hnN⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hp⟩ := mem_hyperbola.mp hab
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha hb, hp⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (Nat.mul_pos ha hb)⟩
  · rintro ⟨n, a, b⟩ hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    change (⟨a * b, (a, b)⟩ : Sigma (fun _n : ℕ => ℕ × ℕ)) = ⟨n, (a, b)⟩
    rw [hprod]
  · intro ab hab
    rfl
  · rintro ⟨n, a, b⟩ hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    change F n a b = F (a * b) a b
    rw [hprod]

theorem sum_hyperbola_eq_nested {A : Type*} [AddCommMonoid A]
    (N : ℕ) (F : ℕ → ℕ → A) :
    (∑ ab ∈ hyperbola N, F ab.1 ab.2) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), F a b := by
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun ab : ℕ × ℕ => (⟨ab.1, ab.2⟩ : Sigma (fun _a : ℕ => ℕ)))
    (fun x : Sigma (fun _a : ℕ => ℕ) => (x.1, x.2))
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hp⟩ := mem_hyperbola.mp hab
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨ha,
        (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hp⟩
    · apply Finset.mem_Icc.mpr
      exact ⟨hb, (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by simpa [mul_comm] using hp)⟩
  · rintro ⟨a, b⟩ hx
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hx
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.mp hb
    change 1 ≤ a at ha1
    change 1 ≤ b at hb1
    change b ≤ N / a at hbN
    apply mem_hyperbola.mpr
    refine ⟨ha1, hb1, ?_⟩
    have hp := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hbN
    simpa [mul_comm] using hp
  · intro ab hab
    rfl
  · intro x hx
    rfl
  · intro ab hab
    rfl

theorem sum_convolution_hyperbola {R : Type*} [Semiring R]
    (N : ℕ) (f g : ArithmeticFunction R) (w : ℕ → R) :
    (∑ n ∈ Finset.Icc 1 N, (f * g) n * w n) =
      ∑ ab ∈ hyperbola N, (f ab.1 * g ab.2) * w (ab.1 * ab.2) := by
  simp_rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
  exact sum_divisor_fibers N (fun n a b => (f a * g b) * w n)

theorem sum_real_convolution_hyperbola
    (N : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, ((f * g) n : ℂ) * w n) =
      ∑ ab ∈ hyperbola N, ((f ab.1 * g ab.2 : ℝ) : ℂ) * w (ab.1 * ab.2) := by
  simp_rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
  exact sum_divisor_fibers N (fun n a b => ((f a * g b : ℝ) : ℂ) * w n)

theorem sum_real_convolution_eq_nested
    (N : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, ((f * g) n : ℂ) * w n) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((f a * g b : ℝ) : ℂ) * w (a * b) := by
  rw [sum_real_convolution_hyperbola]
  exact sum_hyperbola_eq_nested (A := ℂ) N
    (fun a b => ((f a * g b : ℝ) : ℂ) * w (a * b))

end Problem337.Vaughan

end

end OAI
end
end FileVaughanHyperbola

-- OAI.NumberTheory.EgyptianFractions.FirstDerivativeSum
section FileFirstDerivativeSum
section
namespace OAI
open scoped BigOperators

namespace Problem337

theorem weighted_difference_sum (a b : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), b j * (a (j + 1) - a j)) =
      b n * a (n + 1) - b 0 * a 0 -
        ∑ j ∈ Finset.range n, (b (j + 1) - b j) * a (j + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem real_finite_variation_le (f : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hB : ∀ j ≤ n, |f j| ≤ B)
    (hmono : (∀ j < n, f j ≤ f (j + 1)) ∨
      (∀ j < n, f (j + 1) ≤ f j)) :
    (∑ j ∈ Finset.range n, |f (j + 1) - f j|) ≤ 2 * B := by
  have hn := abs_le.mp (hB n le_rfl)
  have hzero := abs_le.mp (hB 0 (Nat.zero_le _))
  rcases hmono with hmono | hanti
  · have heq : (∑ j ∈ Finset.range n, |f (j + 1) - f j|) = f n - f 0 := by
      calc
        _ = ∑ j ∈ Finset.range n, (f (j + 1) - f j) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact abs_of_nonneg (sub_nonneg.mpr (hmono j (Finset.mem_range.mp hj)))
        _ = _ := Finset.sum_range_sub f n
    rw [heq]
    linarith
  · have heq : (∑ j ∈ Finset.range n, |f (j + 1) - f j|) = f 0 - f n := by
      calc
        _ = ∑ j ∈ Finset.range n, -(f (j + 1) - f j) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact abs_of_nonpos (sub_nonpos.mpr (hanti j (Finset.mem_range.mp hj)))
        _ = _ := by rw [Finset.sum_neg_distrib, Finset.sum_range_sub]; ring
    rw [heq]
    linarith

theorem first_derivative_sum_bound (a b : ℕ → ℂ) (n : ℕ) (B : ℝ)
    (ha : ∀ j ≤ n + 1, ‖a j‖ ≤ 1)
    (hb : ∀ j ≤ n, ‖b j‖ ≤ B)
    (hreal : ∀ j ≤ n, (b j).re = (b 0).re)
    (hmono : (∀ j < n, (b j).im ≤ (b (j + 1)).im) ∨
      (∀ j < n, (b (j + 1)).im ≤ (b j).im))
    (hrel : ∀ j ≤ n, b j * (a (j + 1) - a j) = a j) :
    ‖∑ j ∈ Finset.range (n + 1), a j‖ ≤ 4 * B := by
  have hB : 0 ≤ B := (norm_nonneg (b 0)).trans (hb 0 (Nat.zero_le _))
  have hvar : (∑ j ∈ Finset.range n, ‖b (j + 1) - b j‖) ≤ 2 * B := by
    have heq : (∑ j ∈ Finset.range n, ‖b (j + 1) - b j‖) =
        ∑ j ∈ Finset.range n, |(b (j + 1)).im - (b j).im| := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hre : (b (j + 1) - b j).re = 0 := by
        simp only [Complex.sub_re, hreal (j + 1) (by omega), hreal j (by omega), sub_self]
      simpa only [Complex.sub_im] using (Complex.abs_im_eq_norm.mpr hre).symm
    rw [heq]
    apply real_finite_variation_le (fun j => (b j).im) n B
    · intro j hj
      exact (Complex.abs_im_le_norm _).trans (hb j hj)
    · exact hmono
  have hend (j : ℕ) (hj : j ≤ n) (l : ℕ) (hl : l ≤ n + 1) : ‖b j * a l‖ ≤ B := by
    rw [norm_mul]
    calc
      ‖b j‖ * ‖a l‖ ≤ ‖b j‖ * 1 := mul_le_mul_of_nonneg_left (ha l hl) (norm_nonneg _)
      _ ≤ B := by simpa using hb j hj
  have hsum : (∑ j ∈ Finset.range (n + 1), a j) =
      b n * a (n + 1) - b 0 * a 0 -
        ∑ j ∈ Finset.range n, (b (j + 1) - b j) * a (j + 1) := by
    rw [← weighted_difference_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact (hrel j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)).symm
  rw [hsum]
  calc
    ‖b n * a (n + 1) - b 0 * a 0 - ∑ j ∈ Finset.range n, (b (j + 1) - b j) * a (j + 1)‖ ≤
        ‖b n * a (n + 1) - b 0 * a 0‖ + ‖∑ j ∈ Finset.range n, (b (j + 1) - b j) * a (j + 1)‖ := norm_sub_le _ _
    _ ≤ (‖b n * a (n + 1)‖ + ‖b 0 * a 0‖) +
        ∑ j ∈ Finset.range n, ‖(b (j + 1) - b j) * a (j + 1)‖ := add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
    _ ≤ (B + B) + ∑ j ∈ Finset.range n, ‖b (j + 1) - b j‖ := by
      apply add_le_add
      · exact add_le_add (hend n le_rfl (n + 1) le_rfl) (hend 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      · apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        have haj := ha (j + 1) (by have := Finset.mem_range.mp hj; omega)
        simpa using mul_le_mul_of_nonneg_left haj (norm_nonneg (b (j + 1) - b j))
    _ ≤ 4 * B := by linarith

end Problem337

end OAI
end
end FileFirstDerivativeSum
