import Conjectures.EdgePublic.FerroPressureDifferentiability.StableCenter

noncomputable section
namespace FTOD.Press.Disc
open Finset Equiv Matrix NormedSpace Lee
open scoped Classical

variable {l : ℕ} {J : Type} [Fintype J] {β t m : ℝ}

lemma generating_zero (e : Pairs l J) (hb : 0 < β) (t m : ℝ) (c : J → ℝ) :
    generating e β t m c 0 = 1 := by
  simp only [generating,zero_mul,Complex.exp_zero,mul_one,← Complex.ofReal_sum,
    mass_one l hb,Complex.ofReal_one]

lemma generating_real (e : Pairs l J) (β t m : ℝ) (c : J → ℝ) (d : ℝ) :
    generating e β t m c d =
      ((∑ u, diagLaw l β t u * Real.exp (d * projection e m c u) : ℝ) : ℂ) := by
  simp only [generating,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_exp]

lemma generating_analytic (e : Pairs l J) (β t m : ℝ) (c : J → ℝ) (z : ℂ) :
    AnalyticAt ℂ (generating e β t m c) z := by
  exact Finset.analyticAt_fun_sum _ fun u _ => analyticAt_const.fun_mul
    (analyticAt_id.fun_mul analyticAt_const).cexp'

lemma generating_bound (e : Pairs l J) (hb : 0 < β) (t : ℝ)
    (hm : |m| ≤ 1/2) (c : J → ℝ) (hc : ∀ j, |c j| ≤ 1) (z : ℂ) :
    ‖generating e β t m c z‖ ≤ Real.exp (‖z‖ * (2 * Fintype.card J)) := by
  unfold generating
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ u : Col l, diagLaw l β t u * Real.exp (‖z‖ * (2 * Fintype.card J)) := by
      refine sum_le_sum fun u _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg hb t u),
        Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mass_nonneg hb t u)
      apply (Complex.re_le_norm _).trans
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (projection_abs e hm c hc u) (norm_nonneg _)
    _ = _ := by rw [← sum_mul, mass_one l hb, one_mul]

lemma generating_lb (e : Pairs l J) (hb : 0 < β) (t : ℝ) (c : J → ℝ) (d : ℝ) :
    1 ≤ ‖generating e β t (Axis.mean l β t (spinZ (0 : X l))) c d‖ := by
  let m := Axis.mean l β t (spinZ (0 : X l))
  rw [generating_real,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  calc
    1 = ∑ u : Col l, diagLaw l β t u * (d * projection e m c u + 1) := by
      simp only [mul_add,mul_one,mul_left_comm (diagLaw l β t _) d,sum_add_distrib,
        ← Finset.mul_sum,m, sum_projection e hb,mass_one l hb,mul_zero,zero_add]
    _ ≤ _ := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (mass_nonneg hb t u)

end FTOD.Press.Disc
