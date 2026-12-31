import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.Ring

/-!
A prime-by-prime unitary angle gives a finite product of rank-one Euler products
on Re(s)>1.  The rank-one factors here are purely an absolute-convergence device,
not assertions that these factors extend individually across Re(s)=1.
-/
set_option autoImplicit false
noncomputable section

namespace GoldbachGL.DeltaEuler

open Finset Polynomial.Chebyshev
open scoped ArithmeticFunction.vonMangoldt

/-- The completely multiplicative extension of any prescribed prime values. -/
def extend (z : ℕ → ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else (n.primeFactorsList.map z).prod
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb,
        ((Nat.perm_primeFactorsList_mul ha hb).map z).prod_eq,
        List.map_append, List.prod_append]

theorem extend_prime (z : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : extend z p = z p := by
  simp [extend, hp.ne_zero, Nat.primeFactorsList_prime hp]

theorem extend_bound (z : ℕ → ℂ) (hz : ∀ p, p.Prime → ‖z p‖ ≤ 1) (n : ℕ) :
    ‖extend z n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  change ‖if n = 0 then (0 : ℂ) else (n.primeFactorsList.map z).prod‖ ≤ 1
  rw [ite_eq_right hn]
  suffices H : ∀ l : List ℕ, (∀ i ∈ l, Nat.Prime i) → ‖(l.map z).prod‖ ≤ 1 from
    H n.primeFactorsList (fun _ h => Nat.prime_of_mem_primeFactorsList h)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro hl
    rw [List.map_cons, List.prod_cons, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hz i (hl i (by simp)))).trans
      (ih (fun j h => hl j (List.mem_cons_of_mem _ h)))

/-- Eigenvalues of a symmetric power of diag(exp(i*t),exp(-i*t)). -/
def phase (m j : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((((m : ℝ) - 2 * (j : ℝ)) * t : ℝ) : ℂ) * Complex.I)

theorem phase_norm (m j : ℕ) (t : ℝ) : ‖phase m j t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_shift (m j : ℕ) (t : ℝ) : phase (m+2) (j+1) t = phase m j t := by
  unfold phase
  rw [show ((m+2 : ℕ) : ℝ) - 2 * ((j+1 : ℕ) : ℝ) = (m:ℝ) - 2 * (j:ℝ) by
    push_cast; ring]

theorem phase_ends (m : ℕ) (t : ℝ) :
    phase m 0 t + phase m m t = 2 * (Real.cos ((m:ℝ) * t) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  unfold phase
  rw [show (m:ℝ) - 2*(m:ℝ) = -(m:ℝ) by ring, neg_mul, Complex.ofReal_neg,
       Nat.cast_zero, mul_zero, sub_zero]
  ring

/-- No division by sin(t), so the two degenerate angle endpoints are included. -/
theorem phase_trace (m : ℕ) (t : ℝ) :
    (∑ j ∈ range (m+1), phase m j t) =
      (((U ℝ (m:ℤ)).eval (Real.cos t) : ℝ) : ℂ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [phase]
  | one =>
    rw [sum_range_succ, sum_range_one, phase_ends]
    simp
  | more m ih _ =>
    rw [sum_range_succ, sum_range_succ', add_assoc, phase_ends]
    simp_rw [phase_shift]
    simp only [ih, Nat.cast_add, Nat.cast_ofNat]
    rw [U_eq_two_mul_T_add_U, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, T_real_cos]
    push_cast
    ring

variable (θ : ℕ → ℝ) (m : ℕ) {h : ℕ} (χ : DirichletCharacter ℂ h)

def rankOne (j : ℕ) : ℕ →*₀ ℂ :=
  extend (fun p => χ p * phase m j (θ p))

theorem rankOne_prime (j : ℕ) {p : ℕ} (hp : p.Prime) :
    rankOne θ m χ j p = χ p * phase m j (θ p) :=
  extend_prime _ hp

theorem rankOne_norm (j n : ℕ) : ‖rankOne θ m χ j n‖ ≤ 1 := by
  apply extend_bound
  intro p _
  rw [norm_mul, phase_norm, mul_one]
  exact χ.norm_le_one _

/-- Coefficients of the negative logarithmic derivative. -/
def coeff (n : ℕ) : ℂ := ∑ j ∈ range (m+1), rankOne θ m χ j n * (Λ n : ℂ)

theorem coeff_support {n : ℕ} (hn : ¬ IsPrimePow n) : coeff θ m χ n = 0 := by
  simp [coeff, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]

theorem coeff_norm (n : ℕ) :
    ‖coeff θ m χ n‖ ≤ ((m:ℝ)+1) * Λ n := by
  unfold coeff
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (m+1), Λ n := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
        (rankOne_norm θ m χ j n)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem coeff_norm_log (n : ℕ) :
    ‖coeff θ m χ n‖ ≤ ((m:ℝ)+1) * Real.log n :=
  (coeff_norm θ m χ n).trans (mul_le_mul_of_nonneg_left
    ArithmeticFunction.vonMangoldt_le_log (by positivity))

theorem coeff_prime {p : ℕ} (hp : p.Prime) :
    coeff θ m χ p = χ p * (((U ℝ (m:ℤ)).eval (Real.cos (θ p)) : ℝ) : ℂ) *
      (Real.log p : ℂ) := by
  unfold coeff
  simp_rw [rankOne_prime θ m χ _ hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [← sum_mul, ← mul_sum, phase_trace]

end GoldbachGL.DeltaEuler
