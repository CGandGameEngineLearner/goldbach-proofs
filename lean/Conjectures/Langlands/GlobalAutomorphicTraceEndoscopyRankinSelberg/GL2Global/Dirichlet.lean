
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.LocalCauchy
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.EulerLog

/-! Positivity for the Dirichlet coefficients themselves, in addition to
the prime-power coefficients of the logarithm. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global.Local
open scoped ComplexConjugate
open PowerSeries

def selfSeries (a b : ℂ) := (den a b (conj a) (conj b))⁻¹

theorem self_correction (a b : ℂ) :
    selfSeries a b - selfSeries a b * C ((‖a*b‖^2 : ℝ) : ℂ) * X * X =
      series a b (conj a) (conj b) := by
  have he : ((‖a*b‖^2 : ℝ) : ℂ) = a*b*conj a*conj b := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_mul]
    ring
  rw [he, cauchy_fraction]
  change _ = (1 - C _ * X^2) * selfSeries a b
  ring

theorem self_chi (a b : ℂ) (n : ℕ) :
    coeff n (series a b (conj a) (conj b)) = ((‖chi a b n‖^2 : ℝ) : ℂ) := by
  rw [series, coeff_mk, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [chi, map_sum, map_mul, map_pow]

theorem self_step (a b : ℂ) (n : ℕ) :
    coeff (n+2) (selfSeries a b) = ((‖chi a b (n+2)‖^2 : ℝ) : ℂ) +
      coeff n (selfSeries a b) * ((‖a*b‖^2 : ℝ) : ℂ) := by
  have h := congrArg (coeff (n+2)) (self_correction a b)
  rw [map_sub, coeff_succ_mul_X, coeff_succ_mul_X, coeff_mul_C, self_chi] at h
  exact sub_eq_iff_eq_add.mp h

theorem dirichlet_nonneg (a b : ℂ) (n : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ coeff n (selfSeries a b) = (x : ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      have h := congrArg (coeff 0) (self_correction a b)
      rw [map_sub, coeff_zero_mul_X, sub_zero, self_chi] at h
      exact ⟨_, sq_nonneg _, h⟩
    | 1 =>
      have h := congrArg (coeff (0+1)) (self_correction a b)
      rw [map_sub, coeff_succ_mul_X, coeff_zero_mul_X, sub_zero, self_chi] at h
      exact ⟨_, sq_nonneg _, h⟩
    | n+2 =>
      obtain ⟨x, hx, he⟩ := ih n (by omega)
      exact ⟨‖chi a b (n+2)‖^2 + x * ‖a*b‖^2, by positivity, by
        rw [self_step, he, Complex.ofReal_add, Complex.ofReal_mul]⟩

theorem global_coefficient {V : Type*} (a : V → Roots) (n : V → ℕ) (s : Finset V) :
    ∃ x : ℝ, 0 ≤ x ∧ (∏ v ∈ s, coeff (n v) (selfSeries (a v 0) (a v 1))) = (x : ℂ) := by
  choose x hx he using fun v => dirichlet_nonneg (a v 0) (a v 1) (n v)
  refine ⟨∏ v ∈ s, x v, Finset.prod_nonneg fun v _ => hx v, ?_⟩
  simp only [he, Complex.ofReal_prod]

theorem log_derivative_nonneg (a : Roots) (m : ℕ) {q : ℝ} (hq : 1 < q) :
    0 ≤ Real.log q * (∑ i, ∑ j, (a i * conj (a j)) ^ m).re :=
  mul_nonneg (Real.log_pos hq).le (coefficient_nonneg a m)

end LanglandsAutomorphic.GL2Global.Local
