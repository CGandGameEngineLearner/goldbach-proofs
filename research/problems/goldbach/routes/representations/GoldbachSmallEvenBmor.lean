import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace GoldbachSmallEvenBmor

open scoped BigOperators

/-- Even moduli in the platform's range. -/
def CoveredModulus (q : ℕ) : Prop :=
  q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 10

/-- Thresholds from the psi column of BMOR, Table 1. -/
def threshold : ℕ → ℕ
  | 4 => 952930663
  | 6 => 576470831
  | 8 => 603874695
  | 10 => 1333804249
  | _ => 0

/-- The psi coefficients from Table 1, multiplied by ten million. -/
def coefficientNumerator : ℕ → ℕ
  | 4 => 4770
  | 6 => 3964
  | 8 => 5742
  | 10 => 3665
  | _ => 0

noncomputable def psi (q a n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = a % q),
    ArithmeticFunction.vonMangoldt k

/-- The analytic input is Theorem 1.1 and Table 1 of Bennett, Martin,
O'Bryant and Rechnitzer, Illinois J. Math. 62 (2018), pp. 431–432.
For real x the upper endpoint in the integer sum is its natural floor. -/
def Table1Input : Prop :=
  ∀ (q a : ℕ) (x : ℝ), CoveredModulus q → a.Coprime q →
    (threshold q : ℝ) ≤ x →
      |psi q a ⌊x⌋₊ - x / (q.totient : ℝ)| <
        ((coefficientNumerator q : ℝ) / 10000000) * (x / Real.log x)

/-- The restriction of BMOR Theorem 1.9 to the overlap with Table 1. -/
def FiniteSqrtInput : Prop :=
  ∀ (q a n : ℕ), CoveredModulus q → a.Coprime q →
    1 ≤ n → n ≤ 1333804249 →
      |psi q a n - (n : ℝ) / (q.totient : ℝ)| ≤
        (349 / 200 : ℝ) * Real.sqrt (n : ℝ)

private theorem covered_of_bounds {q : ℕ}
    (hqLower : 3 ≤ q) (hqUpper : q ≤ 10) (hqEven : Even q) :
    CoveredModulus q := by
  obtain ⟨r, hr⟩ := hqEven
  unfold CoveredModulus
  omega

private theorem table_bounds {q : ℕ} (hq : CoveredModulus q) :
    threshold q ≤ 1333804249 ∧ coefficientNumerator q ≤ 5742 := by
  rcases hq with rfl | rfl | rfl | rfl <;> decide

/-- One uniform consequence of the four published rows. -/
theorem uniform_of_table (table : Table1Input) {q a n : ℕ}
    (hq : CoveredModulus q) (ha : a.Coprime q) (hn : 1333804249 ≤ n) :
    |psi q a n - (n : ℝ) / (q.totient : ℝ)| <
      (5742 / 10000000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
  obtain ⟨hthreshold, hcoefficient⟩ := table_bounds hq
  have hcutoffNat : threshold q ≤ n := hthreshold.trans hn
  have hcutoff : (threshold q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcutoffNat
  have hnNat : 1 < n := (by decide : 1 < 1333804249).trans_le hn
  have hnReal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hnNat
  have hratio : 0 ≤ (n : ℝ) / Real.log (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_pos hnReal).le
  have hcoefReal : (coefficientNumerator q : ℝ) ≤ 5742 := by
    exact_mod_cast hcoefficient
  have hcoef :
      ((coefficientNumerator q : ℝ) / 10000000) ≤ (5742 / 10000000 : ℝ) :=
    div_le_div_of_nonneg_right hcoefReal (by norm_num)
  have hrow := table q a (n : ℝ) hq ha hcutoff
  rw [Nat.floor_natCast] at hrow
  exact hrow.trans_le (mul_le_mul_of_nonneg_right hcoef hratio)

private theorem original_constant_of_table (table : Table1Input) {q a n : ℕ}
    (hq : CoveredModulus q) (ha : a.Coprime q) (hn : 1333804249 ≤ n) :
    |psi q a n - (n : ℝ) / (q.totient : ℝ)| ≤
      (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  have hnNat : 1 < n := (by decide : 1 < 1333804249).trans_le hn
  have hnReal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hnNat
  have hratio : 0 ≤ (n : ℝ) / Real.log (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_pos hnReal).le
  calc
    _ ≤ (5742 / 10000000 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) :=
      (uniform_of_table table hq ha hn).le
    _ ≤ (1 / 840 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) hratio
    _ = _ := by simp only [div_mul_div_comm, one_mul]

private theorem sqrt_to_log_bound {x : ℝ}
    (hxLower : 1000000000 ≤ x) (hxUpper : x ≤ 1333804249) :
    (349 / 200 : ℝ) * Real.sqrt x ≤ x / (840 * Real.log x) := by
  have hx : 1 < x := by linarith
  have hlogPos := Real.log_pos hx
  have hbase : (27 / 10 : ℝ) ≤ Real.exp 1 :=
    (show (27 / 10 : ℝ) ≤ 2.7182818283 by norm_num).trans Real.exp_one_gt_d9.le
  have hpow : (27 / 10 : ℝ) ^ 21 ≤ Real.exp 21 := by
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (27 / 10 : ℝ)) hbase 21
    simpa only [← Real.exp_nat_mul, mul_one, Nat.cast_ofNat] using hp
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp : x ≤ Real.exp (43 / 2) := calc
    x ≤ 1333804249 := hxUpper
    _ ≤ (3 / 2 : ℝ) * (27 / 10 : ℝ) ^ 21 := by norm_num
    _ ≤ Real.exp (1 / 2) * Real.exp 21 :=
      mul_le_mul hhalf hpow (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (43 / 2) := by rw [← Real.exp_add]; norm_num
  have hlog : Real.log x ≤ 43 / 2 := by
    simpa only [Real.log_exp] using Real.log_le_log (by linarith : 0 < x) hexp
  have hsqrt : (31622 : ℝ) ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    exact (by norm_num : (31622 : ℝ) ^ 2 ≤ 1000000000).trans hxLower
  have hcoef : (349 / 200 : ℝ) * (840 * Real.log x) ≤ Real.sqrt x := by
    linarith
  apply (le_div_iff₀ (mul_pos (by norm_num) hlogPos)).2
  calc
    (349 / 200 : ℝ) * Real.sqrt x * (840 * Real.log x) =
        Real.sqrt x * ((349 / 200 : ℝ) * (840 * Real.log x)) := by ring
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hcoef (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt (by linarith)

/-- The original coefficient holds from one billion by overlapping two published estimates. -/
theorem threshold_improvement (table : Table1Input) (finite : FiniteSqrtInput)
    {q a n : ℕ} (hq : CoveredModulus q) (ha : a.Coprime q) (hn : 1000000000 ≤ n) :
    |psi q a n - (n : ℝ) / (q.totient : ℝ)| ≤
      (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  by_cases hcutoff : 1333804249 ≤ n
  · exact original_constant_of_table table hq ha hcutoff
  · have hnUpper : n ≤ 1333804249 := by omega
    exact (finite q a n hq ha (by omega) hnUpper).trans
      (sqrt_to_log_bound (by exact_mod_cast hn) (by exact_mod_cast hnUpper))

/-- The frozen conclusion of L-goldbach-cut-53fc5fe67fa7bf4961ca015c,
with the external analytic input stated explicitly. -/
theorem platform_task_of_table (table : Table1Input) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) →
      x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x2 < x1 →
      x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 →
      |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro q a n hqLower _ _ hqEven hqUpper _ ha hn
  have hn' : 1333804249 ≤ n := (by decide : 1333804249 ≤ 8000000000).trans hn
  exact original_constant_of_table table (covered_of_bounds hqLower hqUpper hqEven) ha hn'

end GoldbachSmallEvenBmor

#print axioms GoldbachSmallEvenBmor.uniform_of_table
#print axioms GoldbachSmallEvenBmor.threshold_improvement
#print axioms GoldbachSmallEvenBmor.platform_task_of_table
