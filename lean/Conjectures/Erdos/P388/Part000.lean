import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Primorial
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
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

-- Runs.Ratio
section FileRatio
section
namespace Consecutive.Ratio

open Finset UniqueFactorizationMonoid

def P (x k : ℕ) : ℕ := ∏ i ∈ Icc 1 k, (x + i)

theorem P_eq_ascFactorial (x k : ℕ) : P x k = (x + 1).ascFactorial k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P, prod_Icc_succ_top (by omega), ← P, ih, Nat.ascFactorial_succ, mul_comm]
    congr 1
    omega

theorem pow_le_P (x k : ℕ) : (x + 1) ^ k ≤ P x k := by
  rw [P_eq_ascFactorial]
  exact Nat.pow_succ_le_ascFactorial _ _

theorem P_le_pow (x k : ℕ) : P x k ≤ (x + k) ^ k := by
  rw [P_eq_ascFactorial]
  exact Nat.ascFactorial_le_pow_add _ _

theorem P_pos (x k : ℕ) : 0 < P x k :=
  lt_of_lt_of_le (by positivity) (pow_le_P x k)

theorem factorial_dvd_P (x k : ℕ) : k.factorial ∣ P x k := by
  rw [P_eq_ascFactorial]
  exact Nat.factorial_dvd_ascFactorial _ _

variable {a b x k y l : ℕ}

theorem P_mul_pow_lt (hk : 0 < k) (hxy : x + k ≤ y) (hkl : k ≤ l) :
    P x k * (y + 1) ^ (l - k) < P y l := by
  have hx : P x k < (y + 1) ^ k :=
    (P_le_pow x k).trans_lt (Nat.pow_lt_pow_left (by omega) hk.ne')
  calc
    _ < (y + 1) ^ k * (y + 1) ^ (l - k) :=
      Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ = (y + 1) ^ l := by rw [← pow_add, Nat.add_sub_of_le hkl]
    _ ≤ _ := pow_le_P y l

theorem length_ratio_lt (hb : 0 < b) (hk : 0 < k) (hxy : x + k ≤ y)
    (hkl : k ≤ l) (eq : a * P x k = b * P y l) : b * (y + 1) ^ (l - k) < a := by
  apply Nat.lt_of_mul_lt_mul_right (a := P x k)
  rw [eq, mul_assoc, mul_comm _ (P x k)]
  exact Nat.mul_lt_mul_of_pos_left (P_mul_pow_lt hk hxy hkl) hb

theorem length_lt_of_multiplier_le (hab : a ≤ b) (hb : 0 < b) (hk : 0 < k)
    (hxy : x + k ≤ y) (eq : a * P x k = b * P y l) : l < k := by
  by_contra! hkl
  have h := length_ratio_lt hb hk hxy hkl eq
  have : b ≤ b * (y + 1) ^ (l - k) := Nat.le_mul_of_pos_right b (by positivity)
  omega

theorem finite_k_lt_l (a b : ℕ) (hb : 0 < b) :
    {(x,k,y,l) : ℕ × ℕ × ℕ × ℕ | 0 < k ∧ x + k ≤ y ∧ k < l ∧
      a * P x k = b * P y l}.Finite := by
  refine (Set.finite_Iic (a, a, a, 2 * a)).subset ?_
  rintro ⟨x, k, y, l⟩ ⟨hk, hxy, hkl, eq⟩
  have h := length_ratio_lt hb hk hxy hkl.le eq
  have hw : (y + 1) ^ (l - k) < a := (Nat.le_mul_of_pos_left _ hb).trans_lt h
  have hy : y + 1 ≤ (y + 1) ^ (l - k) := Nat.le_self_pow (by omega) _
  have hl : l - k < (y + 1) ^ (l - k) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)
  exact ⟨show x ≤ a by omega, show k ≤ a by omega, show y ≤ a by omega,
    show l ≤ 2 * a by omega⟩

theorem P_dvd_mul_gcd (eq : a * P x k = b * P y l) :
    P x k ∣ b * Nat.gcd (P x k) (P y l) ∧
    P y l ∣ a * Nat.gcd (P x k) (P y l) := by
  rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
  exact ⟨Nat.dvd_gcd (dvd_mul_left _ _) (eq ▸ dvd_mul_left _ _),
    Nat.dvd_gcd (eq.symm ▸ dvd_mul_left _ _) (dvd_mul_left _ _)⟩

theorem P_le_mul_gcd (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    P x k ≤ b * Nat.gcd (P x k) (P y l) ∧
    P y l ≤ a * Nat.gcd (P x k) (P y l) := by
  have hg := Nat.gcd_pos_of_pos_left (P y l) (P_pos x k)
  exact ⟨Nat.le_of_dvd (Nat.mul_pos hb hg) (P_dvd_mul_gcd eq).1,
    Nat.le_of_dvd (Nat.mul_pos ha hg) (P_dvd_mul_gcd eq).2⟩

theorem prime_dvd_multiplier {p : ℕ} (hp : p.Prime) (eq : a * P x k = b * P y l)
    (hm : (P x k * P y l).factorization p = 1) : p ∣ a * b := by
  have hn := (Nat.mul_pos (P_pos x k) (P_pos y l)).ne'
  have hd := (hp.dvd_iff_one_le_factorization hn).mpr hm.ge
  have hn₂ : ¬ p ^ 2 ∣ P x k * P y l := by
    rw [hp.pow_dvd_iff_le_factorization hn, hm]
    decide
  rw [sq] at hn₂
  rcases hp.dvd_mul.mp hd with h | h
  · have h' : p ∣ b * P y l := eq ▸ dvd_mul_of_dvd_right h _
    exact hp.dvd_mul.mpr (Or.inr ((hp.dvd_mul.mp h').resolve_right
      fun hy => hn₂ (mul_dvd_mul h hy)))
  · have h' : p ∣ a * P x k := eq.symm ▸ dvd_mul_of_dvd_right h _
    exact hp.dvd_mul.mpr (Or.inl ((hp.dvd_mul.mp h').resolve_right
      fun hx => hn₂ (mul_dvd_mul hx h)))

def simplePrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => n.factorization p = 1

theorem simplePrimes_subset (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    simplePrimes (P x k * P y l) ⊆ (a * b).primeFactors := by
  intro p hp
  obtain ⟨hd, hm⟩ := mem_filter.mp hp
  have hp' := Nat.prime_of_mem_primeFactors hd
  exact Nat.mem_primeFactors.mpr ⟨hp', prime_dvd_multiplier hp' eq hm, (Nat.mul_pos ha hb).ne'⟩

theorem radical_factorial (k : ℕ) : radical k.factorial = primorial k := by
  rw [Nat.radical_eq_prod_primeFactors, primorial_eq_prod_primesLE]
  refine prod_congr ?_ fun _ _ => rfl
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primesLE]
  constructor
  · exact fun ⟨hp, hd, _⟩ => ⟨hp.dvd_factorial.mp hd, hp⟩
  · exact fun ⟨hle, hp⟩ => ⟨hp, hp.dvd_factorial.mpr hle, Nat.factorial_ne_zero _⟩

theorem radical_P_dvd (ha : 0 < a) (eq : a * P x k = b * P y l) :
    radical (P y l) ∣ a * primorial k * (P x k / k.factorial) := by
  have hd : P y l ∣ a * P x k := eq.symm ▸ dvd_mul_left _ _
  have h := radical_dvd_radical hd (Nat.mul_pos ha (P_pos x k)).ne'
  have he : a * P x k = (a * k.factorial) * (P x k / k.factorial) := by
    rw [mul_assoc, Nat.mul_div_cancel' (factorial_dvd_P x k)]
  rw [he] at h
  refine h.trans (radical_mul_dvd.trans (mul_dvd_mul ?_ radical_dvd_self))
  rw [← radical_factorial]
  exact radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self dvd_rfl)

theorem factorial_mul_radical_le (ha : 0 < a) (hb : 0 < b)
    (eq : a * P x k = b * P y l) :
    k.factorial * radical (P y l) ≤ b * P y l * 4 ^ k := by
  have hd := mul_dvd_mul_left k.factorial (radical_P_dvd ha eq)
  rw [mul_left_comm, Nat.mul_div_cancel' (factorial_dvd_P x k), mul_right_comm, eq] at hd
  have hn := Nat.mul_pos (Nat.mul_pos hb (P_pos y l)) (primorial_pos k)
  exact (Nat.le_of_dvd hn hd).trans (Nat.mul_le_mul_left _ (primorial_le_four_pow k))

end Consecutive.Ratio
end
end FileRatio

-- Runs.RatioLog
section FileRatioLog
section
namespace Consecutive.Ratio

open Finset Real UniqueFactorizationMonoid

variable {a b x k y l m n : ℕ}

theorem log_nat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact log_nonneg (Nat.one_le_cast.mpr hn)

theorem log_mono_nat (h : m ≤ n) : log m ≤ log n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using log_nat_nonneg n
  · exact log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

theorem log_nat_mul (hm : 0 < m) (hn : 0 < n) :
    log ↑(m * n) = log m + log n := by
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]

theorem log_nat_pow (m n : ℕ) : log ↑(m ^ n) = n * log m := by
  rw [Nat.cast_pow, log_pow]

theorem log_factorial_lower (n : ℕ) : n * log n - n ≤ log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, log_nat_mul (Nat.succ_pos _) (Nat.factorial_pos n)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    have h₁ : (0 : ℝ) < n := by positivity
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < n.succ / (n : ℝ) by positivity)
    rw [log_div (by positivity) h₁.ne'] at h
    have h' := mul_le_mul_of_nonneg_right h h₁.le
    rw [sub_mul _ 1, div_mul_cancel₀ _ h₁.ne', one_mul, Nat.cast_succ] at h'
    rw [Nat.cast_succ]
    nlinarith

theorem factorial_mul_pow_le (x k : ℕ) :
    k.factorial * (x + k) ^ k ≤ P x k * k ^ k := by
  have hc : #(Icc 1 k) = k := by simp
  have hf : k.factorial = ∏ i ∈ Icc 1 k, i := by
    simpa [P] using (P_eq_ascFactorial 0 k).symm
  have hp (n : ℕ) : n ^ k = ∏ _i ∈ Icc 1 k, n := by rw [prod_const, hc]
  rw [hf, hp (x+k), P, hp k, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod
  intro i hi
  have h := (mem_Icc.mp hi).2
  nlinarith

theorem log_P_le (x k : ℕ) : log (P x k) ≤ k * log ↑(x + k) := by
  simpa only [log_nat_pow] using log_mono_nat (P_le_pow x k)

theorem le_log_P (x k : ℕ) : k * log ↑(x + 1) ≤ log (P x k) := by
  simpa only [log_nat_pow] using log_mono_nat (pow_le_P x k)

theorem log_P_error (x k : ℕ) :
    0 ≤ k * log ↑(x + k) - log (P x k) ∧
    k * log ↑(x + k) - log (P x k) ≤ k * log k - log k.factorial ∧
    k * log k - log k.factorial ≤ k := by
  refine ⟨sub_nonneg.mpr (log_P_le x k), ?_, by linarith [log_factorial_lower k]⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [P]
  have h := log_mono_nat (factorial_mul_pow_le x k)
  rw [log_nat_mul (Nat.factorial_pos k) (by positivity), log_nat_mul (P_pos x k) (by positivity),
      log_nat_pow, log_nat_pow] at h
  linarith

theorem log_P_ge (x k : ℕ) : k * log ↑(x + k) - k ≤ log (P x k) := by
  linarith [(log_P_error x k).2.1, (log_P_error x k).2.2]

theorem log_P_gap (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    log a + log (P x k) = log b + log (P y l) := by
  rw [← log_nat_mul ha (P_pos x k), eq, log_nat_mul hb (P_pos y l)]

theorem log_P_compare (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    k * log ↑(x + k) - (l * log ↑(y + l)) ≤ k + log b ∧
    l * log ↑(y + l) - (k * log ↑(x + k)) ≤ l + log a := by
  have h := log_P_gap ha hb eq
  exact ⟨by linarith [log_nat_nonneg a, log_P_ge x k, log_P_le y l],
    by linarith [log_nat_nonneg b, log_P_ge y l, log_P_le x k]⟩

theorem log_gcd_lower (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    log (P x k) - log b ≤ log (Nat.gcd (P x k) (P y l)) ∧
    log (P y l) - log a ≤ log (Nat.gcd (P x k) (P y l)) := by
  have hg := Nat.gcd_pos_of_pos_left (P y l) (P_pos x k)
  have h₁ := log_mono_nat (P_le_mul_gcd ha hb eq).1
  have h₂ := log_mono_nat (P_le_mul_gcd ha hb eq).2
  rw [log_nat_mul hb hg] at h₁
  rw [log_nat_mul ha hg] at h₂
  constructor <;> linarith

theorem log_radical_eq (n : ℕ) :
    log ↑(radical n : ℕ) = ∑ p ∈ n.primeFactors, log p := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, log_prod]
  exact fun _ hp => Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'

theorem log_radical_le (n : ℕ) : log ↑(radical n : ℕ) ≤ log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact log_mono_nat (Nat.radical_le_self_iff.mpr hn.ne')

theorem log_simplePrimes_le (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    (∑ p ∈ simplePrimes (P x k * P y l), log p) ≤ log ↑(a * b) := by
  refine le_trans ?_ (log_radical_le _)
  rw [log_radical_eq]
  exact sum_le_sum_of_subset_of_nonneg (simplePrimes_subset ha hb eq)
    (fun _ _ _ => log_nat_nonneg _)

theorem log_radical_budget (ha : 0 < a) (hb : 0 < b) (eq : a * P x k = b * P y l) :
    log ↑(radical (P y l) : ℕ) + k * log k ≤
      log (P y l) + k * (1 + log 4) + log b := by
  have h := log_mono_nat (factorial_mul_radical_le ha hb eq)
  rw [log_nat_mul (Nat.factorial_pos _) (Nat.radical_pos _),
    log_nat_mul (Nat.mul_pos hb (P_pos y l)) (by positivity),
    log_nat_mul hb (P_pos y l), log_nat_pow, Nat.cast_ofNat] at h
  linarith [log_factorial_lower k]

noncomputable def smallWeight (k n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE k, (n.factorization p : ℝ) * log p

theorem smallWeight_mul (k : ℕ) (hm : 0 < m) (hn : 0 < n) :
    smallWeight k (m * n) = smallWeight k m + smallWeight k n := by
  simp only [smallWeight, Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply, Nat.cast_add, add_mul, sum_add_distrib]

theorem smallWeight_mono (k : ℕ) (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    smallWeight k m ≤ smallWeight k n :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.factorization_le_iff_dvd hm.ne' hn.ne').mpr h p))
    (log_nat_nonneg p)

theorem smallWeight_le (k n : ℕ) : smallWeight k n ≤ log n := by
  have h : log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p :=
    log_nat_eq_sum_factorization n
  rw [h, smallWeight]
  let s := Nat.primesLE k ∩ n.primeFactors
  have he : (∑ p ∈ s, (n.factorization p : ℝ) * log p) =
      ∑ p ∈ Nat.primesLE k, (n.factorization p : ℝ) * log p := by
    refine sum_subset inter_subset_left ?_
    intro p hp hn
    have hm : p ∉ n.primeFactors := fun h' => hn (mem_inter.mpr ⟨hp, h'⟩)
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hm
    simp [hz]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg p))

theorem smallWeight_factorial (k : ℕ) : smallWeight k k.factorial = log k.factorial := by
  have he : k.factorial.primeFactors = Nat.primesLE k := by
    rw [← Nat.primeFactors_radical, radical_factorial, primeFactors_primorial]
  rw [smallWeight, ← he]
  exact (log_nat_eq_sum_factorization _).symm

theorem smallWeight_P_lower (hb : 0 < b) (eq : a * P x k = b * P y l) :
    log k.factorial - log b ≤ smallWeight k (P y l) := by
  have hd : k.factorial ∣ b * P y l := eq ▸ dvd_mul_of_dvd_right (factorial_dvd_P x k) _
  have h := smallWeight_mono k (Nat.factorial_pos _) (Nat.mul_pos hb (P_pos y l)) hd
  rw [smallWeight_factorial, smallWeight_mul k hb (P_pos y l)] at h
  linarith [smallWeight_le k b]

end Consecutive.Ratio
end
end FileRatioLog

-- Runs.RatioPolynomial
section FileRatioPolynomial
section
namespace Consecutive.Ratio

open Polynomial Finset

namespace Cover

variable {S T : Finset ℕ} {m t M a b n : ℕ}

noncomputable def rootsPoly (S : Finset ℕ) : ℤ[X] :=
  ∏ i ∈ S, (X - C (i : ℤ))

theorem rootsPoly_erase (hm : m ∈ S) :
    rootsPoly S = (X - C (m : ℤ)) * rootsPoly (S.erase m) :=
  (mul_prod_erase _ _ hm).symm

theorem eval_rootsPoly (hm : m ∈ S) : (rootsPoly S).eval (m : ℤ) = 0 := by
  rw [rootsPoly_erase hm]
  simp

private theorem rootsPoly_dvd {Q : ℤ[X]} (h : ∀ i ∈ S, Q.eval (i : ℤ) = 0) : rootsPoly S ∣ Q := by
  induction S using Finset.induction_on generalizing Q with
  | empty => simp [rootsPoly]
  | @insert i S hi ih =>
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot (i : ℤ) from h i (mem_insert_self _ _))
    have hr : rootsPoly S ∣ R := by
      apply ih
      intro j hj
      have hj' := h j (mem_insert_of_mem hj)
      rw [hR, eval_mul, eval_sub, eval_X, eval_C] at hj'
      exact (mul_eq_zero.mp hj').resolve_left (by
        have : j ≠ i := ne_of_mem_of_not_mem hj hi
        omega)
    rw [hR, rootsPoly_erase (mem_insert_self _ _), erase_insert hi]
    exact mul_dvd_mul_left _ hr

private theorem repeated_dvd {Q : ℤ[X]} (ht : t ∈ S)
    (h : ∀ i ∈ S, Q.eval (i : ℤ) = 0) (h' : Q.derivative.eval (t : ℤ) = 0) :
    (X - C (t : ℤ)) * rootsPoly S ∣ Q := by
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot (t : ℤ) from h t ht)
  rw [hR]
  apply mul_dvd_mul_left
  refine rootsPoly_dvd ?_
  intro j hj
  by_cases he : j = t
  · subst j
    rw [hR, derivative_mul, derivative_X_sub_C] at h'
    simpa using h'
  · have hj' := h j hj
    rw [hR, eval_mul, eval_sub, eval_X, eval_C] at hj'
    exact (mul_eq_zero.mp hj').resolve_left (by omega)

noncomputable def branch (m M a b : ℕ) : ℤ[X] :=
  (X - C (m : ℤ)) ^ a * (X - C (M : ℤ)) ^ b

noncomputable def imagePoint (m M a b i : ℕ) : ℕ :=
  ((branch m M a b).eval (i : ℤ)).toNat

theorem cast_imagePoint (ha : Even a) (hb : Even b) (i : ℕ) :
    (imagePoint m M a b i : ℤ) = (branch m M a b).eval (i : ℤ) := by
  apply Int.toNat_of_nonneg
  simp only [branch, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  exact mul_nonneg (ha.pow_nonneg _) (hb.pow_nonneg _)

theorem imagePoint_eq (hm : m ≤ n) (hM : M ≤ n) :
    imagePoint m M a b n = (n-m)^a * (n-M)^b := by
  unfold imagePoint
  simp only [branch, eval_mul, eval_pow, eval_sub, eval_X, eval_C, ← Int.natCast_sub hm,
    ← Int.natCast_sub hM, ← Int.natCast_pow, ← Int.natCast_mul, Int.toNat_natCast]

theorem imagePoint_left (ha : 0 < a) : imagePoint m M a b m = 0 := by
  simp [imagePoint, branch, zero_pow ha.ne']

theorem imagePoint_right (hb : 0 < b) : imagePoint m M a b M = 0 := by
  simp [imagePoint, branch, zero_pow hb.ne']

theorem card_image_lt (hm : m ∈ S) (hM : M ∈ S) (h : m < M)
    (ha : 0 < a) (hb : 0 < b) : #(S.image (imagePoint m M a b)) < #S := by
  apply lt_of_le_of_ne Finset.card_image_le
  intro he
  exact h.ne (injOn_of_card_image_eq he hm hM
    ((imagePoint_left ha).trans (imagePoint_right hb).symm))

theorem imagePoint_bounds (h : m < M) (ha : 0 < a) (hn : M < n) :
    n - M ≤ imagePoint m M a b n ∧ imagePoint m M a b n ≤ n ^ (a+b) := by
  rw [imagePoint_eq (by omega) hn.le, pow_add]
  exact ⟨(show n-M ≤ n-m by omega).trans ((Nat.le_self_pow ha.ne' _).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))),
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le _ _) _) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)⟩

theorem critical (h₁ : m < t) (h₂ : t < M) (ha : a = 2*(t-m)) (hb : b = 2*(M-t)) :
    (branch m M a b).derivative.eval (t : ℤ) = 0 := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have he : (a : ℤ) * (t-M : ℤ) + (b : ℤ) * (t-m : ℤ) = 0 := by
    rw [ha, hb]
    push_cast [Int.natCast_sub h₁.le, Int.natCast_sub h₂.le]
    ring
  simp only [branch, derivative_mul, derivative_pow, derivative_X_sub_C, mul_one,
    eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  rw [← pow_sub_one_mul ha'.ne' (t-m : ℤ), ← pow_sub_one_mul hb'.ne' (t-M : ℤ)]
  linear_combination ((t-m : ℤ)^(a-1) * (t-M : ℤ)^(b-1)) * he

noncomputable def extraPoly (m t M a b : ℕ) : ℤ[X] :=
  (X - C (m : ℤ)) ^ (a-1) * (X - C (M : ℤ)) ^ (b-1) * (X - C (t : ℤ))

theorem poly_dvd (hm : m ∈ S) (ht : t ∈ S) (hM : M ∈ S) (h₁ : m < t) (h₂ : t < M)
    (ha : a = 2*(t-m)) (hb : b = 2*(M-t)) (hT : T = S.image (imagePoint m M a b)) :
    rootsPoly S * extraPoly m t M a b ∣ (rootsPoly T).comp (branch m M a b) := by
  have ha' : 0 < a := by omega
  have hb' : 0 < b := by omega
  have hv (i : ℕ) := cast_imagePoint (m := m) (M := M)
    (show Even a from ⟨t-m, by omega⟩) (show Even b from ⟨M-t, by omega⟩) i
  let R := (S.erase m).erase M
  have ht' : t ∈ R := mem_erase.mpr ⟨h₂.ne, mem_erase.mpr ⟨h₁.ne', ht⟩⟩
  have hz : 0 ∈ T := by
    rw [hT]
    exact mem_image.mpr ⟨m, hm, imagePoint_left ha'⟩
  have hr : (X - C (t : ℤ)) * rootsPoly R ∣
      (rootsPoly (T.erase 0)).comp (branch m M a b) := by
    apply repeated_dvd ht'
    · intro j hj
      obtain ⟨hjM, hj'⟩ := mem_erase.mp hj
      obtain ⟨hjm, hjs⟩ := mem_erase.mp hj'
      rw [eval_comp, ← hv]
      apply eval_rootsPoly
      refine mem_erase.mpr ⟨?_, hT.symm ▸ mem_image_of_mem _ hjs⟩
      intro hz'
      have hn := hv j
      rw [hz'] at hn
      have h₃ : (j : ℤ) - m ≠ 0 := by omega
      have h₄ : (j : ℤ) - M ≠ 0 := by omega
      simp only [branch, eval_mul, eval_pow, eval_sub, eval_X, eval_C, Nat.cast_zero] at hn
      exact mul_ne_zero (pow_ne_zero _ h₃) (pow_ne_zero _ h₄) hn.symm
    · rw [derivative_comp, eval_mul, critical h₁ h₂ ha hb, zero_mul]
  have hM' : M ∈ S.erase m := mem_erase.mpr ⟨by omega, hM⟩
  rw [rootsPoly_erase hz, mul_comp, sub_comp, X_comp, C_comp, Nat.cast_zero, C_0, sub_zero]
  have he : rootsPoly S * extraPoly m t M a b =
      branch m M a b * ((X - C (t : ℤ)) * rootsPoly R) := by
    rw [rootsPoly_erase hm, rootsPoly_erase hM', extraPoly, branch,
      ← pow_sub_one_mul ha'.ne', ← pow_sub_one_mul hb'.ne']
    dsimp only [R]
    ring
  rw [he]
  exact mul_dvd_mul_left _ hr

end Cover

end Consecutive.Ratio
end
end FileRatioPolynomial
