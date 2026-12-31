import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Analysis.Calculus.LogDeriv

/-!
A bounded completely multiplicative function has an absolutely convergent Euler
product whose negative logarithmic derivative is the twist by von Mangoldt.
The approach generalizes the Dirichlet-character convolution in Mathlib
(NumberTheory/LSeries/Dirichlet.lean, Michael Stoll, Apache 2.0).
-/
set_option autoImplicit false
noncomputable section

namespace GoldbachGL.DeltaEuler

open LSeries
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

variable (f : ℕ →*₀ ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ}

/-- The summands form a completely multiplicative function. -/
def weighted (hs : s ≠ 0) : ℕ →*₀ ℂ where
  toFun n := f n * riemannZetaSummandHom hs n
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by rw [map_mul, map_mul, mul_mul_mul_comm]

theorem weighted_eq (hs : s ≠ 0) : ⇑(weighted f hs) = term f s := by
  funext n
  change f n * ((n:ℂ) ^ (-s)) = _
  rw [term_of_ne_zero' hs, Complex.cpow_neg, div_eq_mul_inv]

include hf in
theorem weighted_summable (hs : 1 < s.re) :
    Summable (fun n => ‖weighted f (Complex.ne_zero_of_one_lt_re hs) n‖) := by
  rw [weighted_eq]
  exact (LSeriesSummable_of_bounded_of_one_lt_re (f := f) (fun n _ => hf n) hs).norm

include hf in
theorem one_hasProd (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - f p * (p : ℂ) ^ (-s))⁻¹) (LSeries f s) := by
  unfold LSeries
  rw [← weighted_eq f (Complex.ne_zero_of_one_lt_re hs)]
  refine (EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (weighted_summable f hf hs)).congr_fun fun p => ?_
  simp only [weighted, riemannZetaSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]

include hf in
theorem one_ne_zero (hs : 1 < s.re) : LSeries f s ≠ 0 := by
  unfold LSeries
  rw [← weighted_eq f (Complex.ne_zero_of_one_lt_re hs),
    ← EulerProduct.exp_tsum_primes_log_eq_tsum (weighted_summable f hf hs)]
  exact Complex.exp_ne_zero _

include hf in
theorem one_abscissa (hs : 1 < s.re) : abscissaOfAbsConv f < s.re := by
  refine (abscissaOfAbsConv_le_of_le_const (f:=f) ⟨1,fun n _ => hf n⟩).trans_lt ?_
  exact_mod_cast hs

/-- The same multiplicativity identity works without periodicity. -/
theorem one_convolution :
    (fun n => f n * (Λ n : ℂ)) ⍟ (⇑f) = logMul f := by
  funext n
  have hl := congrFun ArithmeticFunction.convolution_vonMangoldt_const_one n
  simp only [convolution_def, Pi.one_apply, mul_one] at hl
  rw [logMul, ← hl, Finset.sum_mul, convolution_def]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, map_mul]
  ring

include hf in
theorem one_coeff_summable (hs : 1 < s.re) :
    LSeriesSummable (fun n => f n * (Λ n : ℂ)) s := by
  refine .of_norm <| (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => norm_term_le s ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf n)

include hf in
theorem one_hasSum (hs : 1 < s.re) :
    LSeriesHasSum (fun n => f n * (Λ n : ℂ)) s (-logDeriv (LSeries f) s) := by
  have ha := one_coeff_summable f hf hs
  have hb := LSeriesSummable_of_bounded_of_one_lt_re (f := f) (fun n _ => hf n) hs
  have hd : LSeries (fun n => f n * (Λ n : ℂ)) s = -logDeriv (LSeries f) s := by
    rw [logDeriv_apply, ← neg_div, eq_div_iff (one_ne_zero f hf hs),
      ← LSeries_convolution' ha hb, one_convolution, LSeries_deriv (one_abscissa f hf hs), neg_neg]
  exact hd ▸ ha.LSeriesHasSum

end GoldbachGL.DeltaEuler
