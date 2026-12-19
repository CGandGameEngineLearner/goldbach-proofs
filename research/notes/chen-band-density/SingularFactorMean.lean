import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Sixth moment of the finite singular factors in the Chen density argument. -/

namespace Conjectures.Cuts.ChenSingularFactor

open Finset

/-- Truncation to a finite set of primes. Use primes greater than three for the Chen factors. -/
noncomputable def factor (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ p ∈ P.filter (· ∣ k), (1 + 10 / (p : ℝ))

/-- Expand a nonnegative Euler weight and count the positive multiples of each
squarefree product, with its exact floor before taking the Euler-product majorant. -/
theorem divisor_weight_mean (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (X : ℕ) :
    ∑ k ∈ Ioc 0 X, ∏ p ∈ P, (1 + if p ∣ k then w p else 0) ≤
      X * ∏ p ∈ P, (1 + w p / p) := by
  classical
  simp_rw [prod_one_add]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun S hS => ?_
  have hsub : S ⊆ P := mem_powerset.mp hS
  have hdiv (k : ℕ) : (∀ p ∈ S, p ∣ k) ↔ (∏ p ∈ S, p) ∣ k :=
    ⟨prod_primes_dvd _ (fun p hp => (hP _ (hsub hp)).prime),
      fun h p hp => (dvd_prod_of_mem id hp).trans h⟩
  simp_rw [prod_ite_zero, hdiv]
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div,
    prod_div_distrib, ← Nat.cast_prod]
  calc
    _ ≤ ((X : ℝ) / (∏ p ∈ S, p : ℕ)) * (∏ p ∈ S, w p) :=
      mul_le_mul_of_nonneg_right Nat.cast_div_le (prod_nonneg fun p hp => hw p (hsub hp))
    _ = _ := by ring

noncomputable def excess (p : ℕ) : ℝ := (1 + 10 / (p : ℝ)) ^ 6 - 1

theorem excess_nonneg (p : ℕ) : 0 ≤ excess p := by
  have h : (1 : ℝ) ≤ 1 + 10 / p := le_add_of_nonneg_right (by positivity)
  exact sub_nonneg.mpr (one_le_pow₀ h)

/-- The finite Euler product majorizing the sixth moment on the positive integers up to X. -/
theorem sixth_moment_euler (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (X : ℕ) :
    ∑ k ∈ Ioc 0 X, (factor P k) ^ 6 ≤
      X * ∏ p ∈ P, (1 + ((1 + 10 / (p : ℝ)) ^ 6 - 1) / p) := by
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_))
    (divisor_weight_mean P hP excess (fun p _ => excess_nonneg p) X)
  rw [factor, ← prod_pow, prod_filter]
  apply prod_congr rfl
  intro p _
  by_cases h : p ∣ k <;> simp [h, excess]

theorem excess_div_le (p : ℕ) (hp : 3 < p) :
    excess p / p ≤ 13650 * (1 / (p : ℝ) ^ 2) := by
  have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  let a : ℝ := 1 + 10 / p
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha4 : a ≤ 4 := by
    dsimp [a]
    have : (10 : ℝ) / p ≤ 3 := (div_le_iff₀ hp0).2 (by linarith)
    linarith
  have hgeom : a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1 ≤ 1365 := by
    calc
      _ ≤ (4 : ℝ) ^ 5 + 4 ^ 4 + 4 ^ 3 + 4 ^ 2 + 4 + 1 := by gcongr
      _ = _ := by norm_num
  have hfac : excess p = (10 / (p : ℝ)) * (a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1) := by
    change a ^ 6 - 1 = _
    have heq : (10 : ℝ) / p = a - 1 := by dsimp [a]; ring
    rw [heq]
    ring
  rw [hfac]
  calc
    _ ≤ ((10 / (p : ℝ)) * 1365) / p := by gcongr
    _ = _ := by ring

/-- A single constant works for all prime cutoffs and all lengths, including zero. -/
theorem sixth_moment_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ 3 < p) →
      ∀ X : ℕ, ∑ k ∈ Ioc 0 X, (factor P k) ^ 6 ≤ C * X := by
  let B : ℝ := ∑' n : ℕ, 13650 * (1 / (n : ℝ) ^ 2)
  refine ⟨Real.exp B, Real.exp_pos _, ?_⟩
  intro P hP X
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (13650 : ℝ)
  have hsum : ∑ p ∈ P, excess p / p ≤ B := by
    refine (sum_le_sum fun p hp => excess_div_le p (hP _ hp).2).trans ?_
    exact hs.sum_le_tsum _ (fun _ _ => by positivity)
  calc
    _ ≤ X * ∏ p ∈ P, (1 + excess p / p) := sixth_moment_euler P (fun p hp => (hP _ hp).1) X
    _ ≤ X * Real.exp B := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (Real.prod_one_add_le_exp_sum P (fun p => div_nonneg (excess_nonneg p) (Nat.cast_nonneg p))).trans
        (Real.exp_le_exp.mpr hsum)
    _ = _ := mul_comm _ _

/-- The full Chen singular factor, over all prime divisors greater than three. -/
noncomputable def fullFactor (k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors.filter (3 < ·), (1 + 10 / (p : ℝ))

/-- No external prime cutoff is needed for the original arithmetic function. -/
theorem full_sixth_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, ∑ k ∈ Ioc 0 X, fullFactor k ^ 6 ≤ C * X := by
  obtain ⟨C, hC, h⟩ := sixth_moment_uniform
  refine ⟨C, hC, fun X => ?_⟩
  let P := (range (X + 1)).filter (fun p => Nat.Prime p ∧ 3 < p)
  have hP : ∀ p ∈ P, Nat.Prime p ∧ 3 < p := fun p hp => (mem_filter.mp hp).2
  refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_)) (h P hP X)
  obtain ⟨hk0, hkX⟩ := mem_Ioc.mp hk
  have heq : k.primeFactors.filter (3 < ·) = P.filter (· ∣ k) := by
    ext p
    simp only [P, mem_filter, mem_range, Nat.mem_primeFactors]
    have hd (h : p ∣ k) : p < X + 1 :=
      Nat.lt_succ_of_le ((Nat.le_of_dvd hk0 h).trans hkX)
    grind
  rw [fullFactor, factor, heq]

theorem three_factor_amgm (a b c : ℝ) :
    3 * (a * b * c) ^ 2 ≤ a ^ 6 + b ^ 6 + c ^ 6 := by
  have h := mul_nonneg (show 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 by positivity)
    (add_nonneg (add_nonneg (sq_nonneg (a ^ 2 - b ^ 2)) (sq_nonneg (b ^ 2 - c ^ 2)))
      (sq_nonneg (c ^ 2 - a ^ 2)))
  nlinarith only [show 0 ≤ (a ^ 2 + b ^ 2 + c ^ 2) *
      ((a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2) from h]

/-- The three shifted factors in the four-form upper bound have bounded second
moment. The implicit constant is independent of X. -/
theorem shifted_product_second_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      ∑ n ∈ Ioc 0 X, (fullFactor n * fullFactor (n + 2) * fullFactor (n + 4)) ^ 2 ≤ C * X := by
  obtain ⟨C, hC, h⟩ := full_sixth_moment
  refine ⟨3 * C, by positivity, fun X => ?_⟩
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  have hshift (d : ℕ) : ∑ n ∈ Ioc 0 X, fullFactor (n + d) ^ 6 ≤ C * (X + d : ℕ) := by
    refine le_trans ?_ (h (X + d))
    apply sum_le_sum_of_injOn (· + d) (fun _ _ _ _ => Nat.add_right_cancel)
    · intro m hm
      rcases mem_image.mp hm with ⟨n, hn, rfl⟩
      obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro n _
      exact le_rfl
    · intro m _ _
      positivity
  have hthree := sum_le_sum (s := Ioc 0 X) fun n _ =>
    three_factor_amgm (fullFactor n) (fullFactor (n + 2)) (fullFactor (n + 4))
  simp only [← mul_sum, sum_add_distrib] at hthree
  have htwo := hshift 2
  have hfour := hshift 4
  push_cast at htwo hfour
  have hCX : C ≤ C * X := by
    exact le_mul_of_one_le_right hC.le (by exact_mod_cast hX)
  linarith only [hthree, h X, htwo, hfour, hCX]

end Conjectures.Cuts.ChenSingularFactor
